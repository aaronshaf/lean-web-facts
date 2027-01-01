import Facts.Comes
import Facts.Step

/-!
# The activations below

A piece of a run, such as the call of a function, goes on in the same way whatever called it (spec 020 FR5). Nearly all steps read nothing of the activations below their own.
A few do: ResolveBinding looks for the Parse Node that is being evaluated, and a text that is parsed can be that of a direct `eval`. `Asked` lists what they ask, and
`instrAsks` finds in the code who asks it. Where the activations of the piece don't tell, `quietAbout` looks for those below it that could make a difference.

`step_over` says that a step of the piece alone is its step with others below it, when it isn't a stop. Of a stop it says nothing: the piece may look for something that is below it,
such as an activation that can throw the error for a limit.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

/-! ## What a step asks of the activations below its own -/

/-- A question that a step has about the activations below its own. -/
inductive Asked where
  /-- Which Parse Node is being evaluated? -/
  | node
  /-- Is this BigInt wanted by an operator of the script? For these an engine knows before it computes that it has no room. -/
  | operator
  /-- Is this text that of a direct `eval` in strict mode code? -/
  | strictEval
  /-- Is it that of a direct `eval`? -/
  | directEval
  /-- Is JSON.parse evaluating this? -/
  | json
  /-- Is this array being joined? -/
  | joined
  /-- Is a TypedArray being sorted? -/
  | sorted
  /-- Is `toSorted` making its copy? -/
  | copied
  /-- Is this the environment of a catch clause? -/
  | caught
  /-- What is garbage? Nothing that an activation has is. -/
  | garbage
deriving DecidableEq, Repr

/-- What a primitive asks. -/
def primAsks : Notation.Prim → Asked → Bool
  | .evaluatedNode, .node | .garbage, .garbage => true
  | .add, .operator | .sub, .operator | .mul, .operator | .pow, .operator => true
  | _, _ => false

/-- What a predicate asks. -/
def predAsks : Notation.Pred → Asked → Bool
  | .isDirectEval, .directEval | .isForParseJSON, .json | .isBeingJoined, .joined | .isSortingTypedArray, .sorted | .isSortingCopy, .copied | .isForCatchClause, .caught => true
  | _, _ => false

mutual
/-- What an expression asks. -/
def expAsks (q : Asked) : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => false
  | .list es | .record _ _ es | .childNodes es => allAsk q es
  | .field e _ | .elements e | .asCompletion e | .earlyErrors e => expAsks q e
  | .index a b | .same _ a b => expAsks q a || expAsks q b
  | .parse a b => q == .strictEval || (expAsks q a || expAsks q b)
  | .prim p es | .byValue p es => primAsks p q || allAsk q es
/-- What one of some expressions asks. -/
def allAsk (q : Asked) : List Exp → Bool
  | [] => false
  | e :: es => expAsks q e || allAsk q es
end

mutual
/-- What a condition asks. -/
def testAsks (q : Asked) : Test → Bool
  | .is a b | .compare _ a b | .contains a b | .compareByValue _ a b | .containsByValue a b => allAsk q [a, b]
  | .isOneOf a bs | .isByValue a bs => allAsk q (a :: bs)
  | .isA a _ | .hasField a _ | .hasSlot a _ | .hasInternalMethod a _ | .isInstanceOf a _ | .isAByValue a _ => expAsks q a
  | .isPresent a => allAsk q [a]
  | .not c => testAsks q c
  | .and cs | .or cs => testsAsk q cs
  | .implies c d => testAsks q c || testAsks q d
  | .pred p es => predAsks p q || allAsk q es
/-- What one of some conditions asks. -/
def testsAsk (q : Asked) : List Test → Bool
  | [] => false
  | c :: cs => testAsks q c || testsAsk q cs
end

/-- What an instruction asks. -/
def instrAsks (q : Asked) : Instr → Bool
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => expAsks q e
  | .setField a _ b | .resume _ a b => allAsk q [a, b]
  | .setElem a b c | .suspend _ a b c => allAsk q [a, b, c]
  | .act .takeGarbage es => q == .garbage || allAsk q es
  | .act _ es | .call _ _ es => allAsk q es
  | .branch c _ | .assert c | .nextSuch _ _ c _ => testAsks q c
  | .first _ _ xs c _ | .search _ _ _ xs c => expAsks q xs || testAsks q c
  | .jump _ | .loop _ | .next _ _ _ | .unsupported _ => false

section
variable {M : Model}

/-- What the next step asks. -/
def nextAsks (P : Machine.Program) {H : HostOps M} (c : Config M H) (q : Asked) : Bool :=
  match c.frames with
  | .alg a pc _ _ :: _ => match fetch P a pc with
    | some l => instrAsks q l.instr
    | none => false
  | _ => false

/-- What an algorithm asks in one of its steps. -/
def algAsks (P : Machine.Program) (a : AlgId) (q : Asked) : Bool :=
  match P.def? a with
  | some (.proc p) => p.code.any fun l => instrAsks q l.instr
  | _ => false

/-- The next step asks only what its algorithm does. -/
theorem nextAsks_alg {P : Machine.Program} {H : HostOps M} {c : Config M H} {q : Asked} (h : nextAsks P c q = true) :
    ∃ a pc L d fs, c.frames = .alg a pc L d :: fs ∧ algAsks P a q = true := by
  unfold nextAsks at h
  split at h
  · next a pc L d fs hf =>
    refine ⟨a, pc, L, d, fs, hf, ?_⟩
    split at h
    · next l hl =>
      unfold fetch at hl
      unfold algAsks
      split at hl
      · next p hp =>
        simp only [hp]
        rw [item?_eq] at hl
        exact Array.any_eq_true'.2 ⟨l, Array.mem_of_getElem? hl, h⟩
      · cases hl
    · cases h
  · cases h

/-- Whether no activation is one of these algorithms. -/
def noneOf (as : List AlgId) (fs : List (Frame M.toSorts)) : Bool :=
  fs.all fun
    | .alg a .. => !as.any (Nat.beq a)
    | .resumed .. => true

/-- Whether these activations make no difference to a question of a step above them. What a piece of a run finds among its own activations isn't asked here: the closest Parse Node that is
being evaluated. And of garbage nobody can say so. -/
def quietAbout (P : Machine.Program) (below : List (Frame M.toSorts)) : Asked → Bool
  | .node => true
  | .operator => noneOf [n%"ApplyStringOrNumericBinaryOperator"] (below.take 1)
  | .strictEval | .directEval => noneOf [n%"PerformEval"] below
  | .json => noneOf [n%"ParseJSON"] below
  | .joined => noneOf [n%"%Array.prototype.join%", n%"%Array.prototype.toLocaleString%"] below
  | .sorted => noneOf [n%"%TypedArray.prototype.sort%", n%"%TypedArray.prototype.toSorted%"] below
  | .copied => noneOf [n%"%Array.prototype.toSorted%"] below
  | .caught => below.all fun f => match aliasOf P n%"catchEnv" f with | .record _ => false | _ => true
  | .garbage => false

/-- Whether they make no difference to any step above them but one that looks for garbage: nobody there is in a direct `eval`, in JSON.parse, in `join`, in the sort of a TypedArray, in
`toSorted` or in a catch clause, and the closest one isn't an operator that wants a BigInt. -/
def quiet (P : Machine.Program) (below : List (Frame M.toSorts)) : Bool :=
  [Asked.operator, .strictEval, .directEval, .json, .joined, .sorted, .copied, .caught].all (quietAbout P below)

theorem quiet_about {P : Machine.Program} {below : List (Frame M.toSorts)} (h : quiet P below = true) (q : Asked) (hq : q ≠ .garbage) : quietAbout P below q = true := by
  have h := List.all_eq_true.1 h
  cases q with
  | node => rfl
  | garbage => exact absurd rfl hq
  | _ => exact h _ (by decide)

/-! ## The answers are the same -/

theorem noneOf_cons {as : List AlgId} {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} (h : noneOf as (f :: fs) = true) :
    (∀ a pc L d, f = .alg a pc L d → ∀ b ∈ as, Nat.beq a b = false) ∧ noneOf as fs = true := by
  simp only [noneOf, List.all_cons, Bool.and_eq_true] at h
  refine ⟨fun a pc L d e b hb => ?_, h.2⟩
  subst e
  have h := Bool.not_eq_true' _ |>.mp h.1
  exact Bool.not_eq_true _ ▸ List.any_eq_false.1 h b hb

variable {P : Machine.Program} {below : List (Frame M.toSorts)}

theorem node_over : ∀ {fs : List (Frame M.toSorts)} {v : Value M}, Prim.nodeOfFrames P fs = some v → Prim.nodeOfFrames P (fs ++ below) = some v
  | [], _, h => by cases h
  | .resumed .. :: fs, _, h => node_over (fs := fs) h
  | .alg a pc L d :: fs, v, h => by
    rw [List.cons_append]
    unfold Prim.nodeOfFrames at h ⊢
    split at h
    · split at h
      · exact h
      · exact node_over h
    · exact node_over h

theorem operator_over (h : quietAbout P below .operator = true) (cx : List Ref) (ag : Ref) : ∀ fs : List (Frame M.toSorts),
    Prim.isOperator ⟨P, fs ++ below, cx, ag⟩ = Prim.isOperator ⟨P, fs, cx, ag⟩
  | f :: _ => by cases f <;> rfl
  | [] => by
    rw [List.nil_append]
    rcases below with _ | ⟨f, below⟩
    · rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d =>
        have := (noneOf_cons (as := [n%"ApplyStringOrNumericBinaryOperator"]) h).1 a pc L d rfl _ (.head _)
        unfold Prim.isOperator
        simp only [this]

/-- Nobody below is in PerformEval, so none of them says anything of it. -/
theorem says_none {x : Name} {name : Option Name} {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} (h : noneOf [n%"PerformEval"] (f :: fs) = true) :
    says P n%"PerformEval" x name f = false := by
  cases f with
  | resumed => rfl
  | alg a pc L d => unfold says; simp only [(noneOf_cons h).1 a pc L d rfl _ (.head _)]

theorem strictEval_over (h : quietAbout P below .strictEval = true) : ∀ fs : List (Frame M.toSorts), isStrictEval P (fs ++ below) = isStrictEval P fs
  | _ :: _ => rfl
  | [] => by
    rw [List.nil_append]
    cases below with
    | nil => rfl
    | cons f below => exact says_none h

theorem directEval_over (h : quietAbout P below .directEval = true) : ∀ fs : List (Frame M.toSorts), isDirectEval P (fs ++ below) = isDirectEval P fs
  | f :: g :: fs => by cases f <;> rfl
  | [f] => by
    rw [List.cons_append, List.nil_append]
    cases f with
    | resumed => rfl
    | alg a pc L d => cases below with
      | nil => rfl
      | cons g below =>
        unfold isDirectEval
        simp only [says_none (x := n%"direct") (name := some n%"direct-eval") h]
        cases Nat.beq a n%"ParseText" <;> rfl
  | [] => by
    rw [List.nil_append]
    rcases below with _ | ⟨f, _ | ⟨g, below⟩⟩
    · rfl
    · cases f <;> rfl
    · cases f with
      | resumed => rfl
      | alg a pc L d =>
        unfold isDirectEval
        simp only [says_none (x := n%"direct") (name := some n%"direct-eval") (noneOf_cons h).2]
        cases Nat.beq a n%"ParseText" <;> rfl

theorem running_over {alg : AlgId} (h : noneOf [alg] below = true) : ∀ fs : List (Frame M.toSorts), isRunning alg (fs ++ below) = isRunning alg fs
  | .resumed .. :: fs => running_over h fs
  | .alg a pc L d :: fs => by
    rw [List.cons_append]
    unfold isRunning
    rw [running_over h fs]
  | [] => by
    rw [List.nil_append]
    induction below with
    | nil => rfl
    | cons f below ih =>
      obtain ⟨hf, hb⟩ := noneOf_cons h
      cases f with
      | resumed => exact ih hb
      | alg a pc L d =>
        unfold isRunning
        simp only [hf a pc L d rfl _ (.head _)]
        exact ih hb

theorem any_over {p : Frame M.toSorts → Bool} (h : below.any p = false) (fs : List (Frame M.toSorts)) : (fs ++ below).any p = fs.any p := by
  rw [List.any_append, h, Bool.or_false]

theorem joined_over (h : quietAbout P below .joined = true) (o : Ref) (fs : List (Frame M.toSorts)) : isBeingJoined P o (fs ++ below) = isBeingJoined P o fs := by
  refine any_over (List.any_eq_false.2 fun f hf => ?_) fs
  have h := List.all_eq_true.1 (show noneOf _ below = true from h) f hf
  cases f with
  | resumed => exact Bool.false_ne_true
  | alg a pc L d =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [h.1, h.2]
    exact Bool.false_ne_true

theorem caught_over (h : quietAbout P below .caught = true) (env : Ref) (fs : List (Frame M.toSorts)) :
    ((fs ++ below).any fun f => match aliasOf P n%"catchEnv" f with | .record r => Nat.beq r env | _ => false) =
      fs.any fun f => match aliasOf P n%"catchEnv" f with | .record r => Nat.beq r env | _ => false := by
  refine any_over (List.any_eq_false.2 fun f hf => ?_) fs
  have h := List.all_eq_true.1 (show below.all _ = true from h) f hf
  revert h
  cases aliasOf P n%"catchEnv" f with
  | record r => exact fun h => by cases h
  | _ => exact fun _ => Bool.false_ne_true

/-- Who calls SortIndexedProperties is no one below, when these are none of them. -/
theorem sorting_over {callers : List AlgId} {of : Name → Bool} (ho : ∀ b, (∀ a ∈ callers, Nat.beq b a = false) → of b = false) (h : noneOf callers below = true) :
    ∀ fs : List (Frame M.toSorts), isSortingFor of (fs ++ below) = isSortingFor of fs
  | f :: g :: fs => by
    have ih := sorting_over ho h (g :: fs)
    simp only [List.cons_append] at ih ⊢
    unfold isSortingFor
    rw [ih]
    cases f <;> cases g <;> rfl
  | [f] => by
    rw [List.cons_append, List.nil_append]
    have ih := sorting_over ho h []
    rw [List.nil_append] at ih
    unfold isSortingFor
    rw [ih]
    cases below with
    | nil => cases f <;> rfl
    | cons g below => cases f <;> cases g <;> first
      | rfl
      | (next a pc L d b pc' L' d' =>
          simp only [ho b ((noneOf_cons h).1 b pc' L' d' rfl)]
          cases Nat.beq a n%"SortIndexedProperties" <;> rfl)
  | [] => by
    rw [List.nil_append]
    induction below with
    | nil => rfl
    | cons f below ih =>
      have hb := (noneOf_cons h).2
      unfold isSortingFor
      rw [ih hb]
      cases below with
      | nil => cases f <;> rfl
      | cons g below => cases f <;> cases g <;> first
        | rfl
        | (next a pc L d b pc' L' d' =>
            simp only [ho b ((noneOf_cons hb).1 b pc' L' d' rfl)]
            cases Nat.beq a n%"SortIndexedProperties" <;> rfl)

theorem sorted_over (h : quietAbout P below .sorted = true) (fs : List (Frame M.toSorts)) : isSortingTypedArray (fs ++ below) = isSortingTypedArray fs :=
  sorting_over (callers := [n%"%TypedArray.prototype.sort%", n%"%TypedArray.prototype.toSorted%"])
    (fun b hb => by simp only [hb _ (.head _), hb _ (.tail _ (.head _)), Bool.or_self]) h fs

theorem copied_over (h : quietAbout P below .copied = true) (fs : List (Frame M.toSorts)) :
    isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") (fs ++ below) = isSortingFor (Nat.beq n%"%Array.prototype.toSorted%") fs :=
  sorting_over (callers := [n%"%Array.prototype.toSorted%"]) (fun b hb => by
    have := hb _ (.head _)
    cases he : Nat.beq n%"%Array.prototype.toSorted%" b with
    | false => rfl
    | true => rw [← Nat.eq_of_beq_eq_true he, Nat.beq_refl] at this; cases this) h fs

/-! ## What is evaluated -/

/-- `y` is the same as `x`, unless `x` fails, and not for a limit: then it may have looked for something that is below. -/
inductive Gives {α : Type} (x y : Res M α) : Prop where
  | of_eq (h : y = x)
  | fails {why : Fault} {σ : M.Store} (h : x = .fail why σ) (is : isLimit why = false)

theorem Gives.refl {α : Type} (x : Res M α) : Gives x x := .of_eq rfl

/-- What goes on with a result goes on alike, when it does nothing with a failure. -/
theorem Gives.with {α β : Type} {x y : Res M α} {f g : Res M α → Res M β} (h : Gives x y) (hf : ∀ a σ, Gives (f (.ok a σ)) (g (.ok a σ)))
    (fails : ∀ why σ, f (.fail why σ) = .fail why σ ∧ g (.fail why σ) = .fail why σ := by exact fun _ _ => ⟨rfl, rfl⟩) : Gives (f x) (g y) := by
  cases h with
  | of_eq h =>
    rw [h]
    cases x with
    | ok a σ => exact hf a σ
    | fail why σ => exact .of_eq ((fails why σ).2.trans (fails why σ).1.symm)
  | fails h is => rw [h]; exact .fails (fails _ _).1 is

theorem Gives.prependTo {v : Value M} {x y : Res M (List (Value M))} (h : Gives x y) : Gives (Machine.prependTo v x) (Machine.prependTo v y) := h.with fun _ _ => .refl _

theorem Gives.andThen {x y : Res M (Value M)} {f g : M.Store → Res M (List (Value M))} (h : Gives x y) (hf : ∀ σ, Gives (f σ) (g σ)) :
    Gives (Machine.andThen f x) (Machine.andThen g y) := h.with fun _ σ => (hf σ).prependTo

variable {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref}

theorem lookUp_over (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit), Prim.lookUp ⟨P, fs ++ below, cx, ag⟩ is σ rows = Prim.lookUp ⟨P, fs, cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.lookUp
    rw [show Prim.literal ⟨P, fs ++ below, cx, ag⟩ σ k = Prim.literal ⟨P, fs, cx, ag⟩ σ k from rfl,
      show Prim.literal ⟨P, fs ++ below, cx, ag⟩ σ v = Prim.literal ⟨P, fs, cx, ag⟩ σ v from rfl, lookUp_over σ is rows]

theorem isInRows_over (σ : M.Store) (is : Value M → Bool) : ∀ rows : List (Lit × Lit), Prim.isInRows ⟨P, fs ++ below, cx, ag⟩ is σ rows = Prim.isInRows ⟨P, fs, cx, ag⟩ is σ rows
  | [] => rfl
  | (k, v) :: rows => by
    unfold Prim.isInRows
    rw [show Prim.literal ⟨P, fs ++ below, cx, ag⟩ σ k = Prim.literal ⟨P, fs, cx, ag⟩ σ k from rfl, isInRows_over σ is rows]

/-- A primitive reads nothing of the activations below but what it asks. -/
theorem prim_over (p : Notation.Prim) (quiet : ∀ q, primAsks p q = true → quietAbout P below q = true) (vs : List (Value M)) (σ : M.Store) :
    Gives (Prim.run p ⟨P, fs, cx, ag⟩ vs σ) (Prim.run p ⟨P, fs ++ below, cx, ag⟩ vs σ) := by
  have room (h : quietAbout P below .operator = true) (op : BigIntOperator) (x y : Int) (f : M.Store → Res M (Value M)) :
      Prim.withRoom ⟨P, fs ++ below, cx, ag⟩ op x y f σ = Prim.withRoom ⟨P, fs, cx, ag⟩ op x y f σ := by unfold Prim.withRoom; rw [operator_over h]
  cases p
  case add => refine .of_eq (?_ : Machine.Prim.add _ vs σ = Machine.Prim.add _ vs σ); unfold Machine.Prim.add; simp only [room (quiet .operator rfl)]
  case sub => refine .of_eq (?_ : Machine.Prim.sub _ vs σ = Machine.Prim.sub _ vs σ); unfold Machine.Prim.sub; simp only [room (quiet .operator rfl)]
  case mul => refine .of_eq (?_ : Machine.Prim.mul _ vs σ = Machine.Prim.mul _ vs σ); unfold Machine.Prim.mul; simp only [room (quiet .operator rfl)]
  case pow => refine .of_eq (?_ : Machine.Prim.pow _ vs σ = Machine.Prim.pow _ vs σ); unfold Machine.Prim.pow; simp only [room (quiet .operator rfl)]
  case tableValue =>
    refine .of_eq (?_ : Machine.Prim.tableValue _ vs σ = Machine.Prim.tableValue _ vs σ)
    unfold Machine.Prim.tableValue
    split
    · simp only
      split
      · exact lookUp_over σ _ _
      · rfl
    · rfl
  case evaluatedNode =>
    show Gives (Machine.Prim.evaluatedNode _ vs σ) (Machine.Prim.evaluatedNode _ vs σ)
    unfold Machine.Prim.evaluatedNode
    split
    · simp only
      split
      · next hv => rw [node_over hv]; exact .refl _
      · exact .fails rfl rfl
    · exact .refl _
  case garbage => exact Bool.noConfusion (quiet .garbage rfl)
  all_goals exact .of_eq rfl

mutual
theorem isAIn_over (σ : M.Store) (byValue : Bool) : ∀ (t : Ty) (v : Value M), isAIn byValue ⟨P, fs ++ below, cx, ag⟩ σ t v = isAIn byValue ⟨P, fs, cx, ag⟩ σ t v
  | .any, _ | .undefined, _ | .null, _ | .boolean, _ | .string, _ | .symbol, _ | .number, _ | .bigint, _ | .object, _ | .node _, _ | .errorObject _, _ | .withSlot _, _ => by
    simp only [isAIn]
  | .record _, _ | .kind _, _ | .lit _, _ => by simp only [isAIn]; rfl
  | .recordWith ns ts, v => by simp only [isAIn, fieldsAreIn_over σ byValue]
  | .listOf t, v | .nonEmptyListOf t, v | .completion _ t, v => by simp only [isAIn, isAIn_over σ byValue t]
  | .either ts, v => by simp only [isAIn, isAnyOfIn_over σ byValue ts]
  | .butNot t u, v => by simp only [isAIn, isAIn_over σ byValue t, isAIn_over σ byValue u]
  | .interval t lo hi, v => by simp only [isAIn, isAIn_over σ byValue t]; rfl
theorem isAnyOfIn_over (σ : M.Store) (byValue : Bool) : ∀ (ts : List Ty) (v : Value M), isAnyOfIn byValue ⟨P, fs ++ below, cx, ag⟩ σ ts v = isAnyOfIn byValue ⟨P, fs, cx, ag⟩ σ ts v
  | [], _ => by simp only [isAnyOfIn]
  | t :: ts, v => by simp only [isAnyOfIn, isAIn_over σ byValue t, isAnyOfIn_over σ byValue ts]
theorem fieldsAreIn_over (σ : M.Store) (byValue : Bool) (r : Ref) : ∀ (ns : List Name) (ts : List Ty),
    fieldsAreIn byValue ⟨P, fs ++ below, cx, ag⟩ σ r ns ts = fieldsAreIn byValue ⟨P, fs, cx, ag⟩ σ r ns ts
  | n :: ns, t :: ts => by simp only [fieldsAreIn, isAIn_over σ byValue t, fieldsAreIn_over σ byValue r ns ts]
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [fieldsAreIn]
end

/-- And so does a predicate. -/
theorem predicate_over (p : Notation.Pred) (quiet : ∀ q, predAsks p q = true → quietAbout P below q = true) (vs : List (Value M)) (σ : M.Store) :
    predicate ⟨P, fs ++ below, cx, ag⟩ σ p vs = predicate ⟨P, fs, cx, ag⟩ σ p vs := by
  unfold predicate
  split
  all_goals first
    | rfl
    | (simp only; split <;> first | exact isInRows_over σ _ _ | rfl)
    | exact congrArg Except.ok (running_over (quiet .json rfl) fs)
    | exact congrArg Except.ok (joined_over (quiet .joined rfl) _ fs)
    | exact congrArg Except.ok (sorted_over (quiet .sorted rfl) fs)
    | exact congrArg Except.ok (copied_over (quiet .copied rfl) fs)
    | exact congrArg Except.ok (directEval_over (quiet .directEval rfl) fs)
    | exact congrArg Except.ok (caught_over (quiet .caught rfl) _ fs)

/-- What is asked of one of two parts has to have the same answer. -/
theorem quiet_or {a b : Asked → Bool} (quiet : ∀ q, (a q || b q) = true → quietAbout P below q = true) :
    (∀ q, a q = true → quietAbout P below q = true) ∧ ∀ q, b q = true → quietAbout P below q = true :=
  ⟨fun q h => quiet q (by rw [h]; rfl), fun q h => quiet q (by rw [h, Bool.or_true])⟩

mutual
/-- spec 020 FR5: when an expression has a value, it has the same one with other activations below. -/
theorem eval_over (L : Locals M) : ∀ (e : Exp) (σ : M.Store), (∀ q, expAsks q e = true → quietAbout P below q = true) →
    Gives (eval ⟨P, fs, cx, ag⟩ L e σ) (eval ⟨P, fs ++ below, cx, ag⟩ L e σ)
  | .var i, σ, _ | .lit _, σ, _ | .closure _ _, σ, _ => by simp only [eval]; exact .of_eq rfl
  | .list es, σ, quiet | .record _ _ es, σ, quiet => by simp only [eval]; exact (evalAll_over L es σ quiet).with fun _ _ => .refl _
  | .field e f, σ, quiet => by simp only [eval]; exact (eval_over L e σ quiet).with fun _ _ => .of_eq rfl
  | .index e i, σ, quiet => by
    have ⟨he, hi⟩ := quiet_or quiet
    simp only [eval]
    refine (eval_over L e σ he).with fun v σ => ?_
    simp only [getElement]
    split
    · exact (eval_over L i σ hi).with fun _ _ => .refl _
    · exact .refl _
  | .prim p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [eval]
    exact (evalArgs_over L es σ he).with fun vs σ => prim_over p hp vs σ
  | .byValue p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [eval]
    exact (evalArgs_over L es σ he).with fun vs σ => prim_over p hp _ σ
  | .elements e, σ, quiet | .asCompletion e, σ, quiet | .earlyErrors e, σ, quiet => by simp only [eval]; exact (eval_over L e σ quiet).with fun _ _ => .refl _
  | .childNodes es, σ, quiet => by simp only [eval]; exact (evalArgs_over L es σ quiet).with fun _ _ => .refl _
  | .parse a b, σ, quiet => by
    have ⟨hq, h⟩ := quiet_or quiet
    have ⟨ha, hb⟩ := quiet_or h
    simp only [eval]
    refine ((eval_over L a σ ha).andThen fun σ => (eval_over L b σ hb).andThen fun σ => .refl _).with fun vs σ => .of_eq ?_
    have text (s : M.Str) (goal : Name) (σ : M.Store) : parseText ⟨P, fs ++ below, cx, ag⟩ s goal σ = parseText ⟨P, fs, cx, ag⟩ s goal σ := by
      unfold parseText; rw [strictEval_over (hq .strictEval rfl)]
    unfold parseValues
    split <;> simp only [text]
  | .same how a b, σ, quiet => by
    have ⟨ha, hb⟩ := quiet_or quiet
    simp only [eval]
    exact ((eval_over L a σ ha).andThen fun σ => (eval_over L b σ hb).andThen fun σ => .refl _).with fun _ _ => .refl _
theorem evalAll_over (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), (∀ q, allAsk q es = true → quietAbout P below q = true) →
    Gives (evalAll ⟨P, fs, cx, ag⟩ L es σ) (evalAll ⟨P, fs ++ below, cx, ag⟩ L es σ)
  | [], σ, _ => by simp only [evalAll]; exact .refl _
  | e :: es, σ, quiet => by
    have ⟨he, hs⟩ := quiet_or quiet
    simp only [evalAll]
    exact (eval_over L e σ he).andThen fun σ => evalAll_over L es σ hs
theorem evalArgs_over (L : Locals M) : ∀ (es : List Exp) (σ : M.Store), (∀ q, allAsk q es = true → quietAbout P below q = true) →
    Gives (evalArgs ⟨P, fs, cx, ag⟩ L es σ) (evalArgs ⟨P, fs ++ below, cx, ag⟩ L es σ)
  | [], σ, _ => by simp only [evalArgs]; exact .refl _
  | e :: es, σ, quiet => by
    have ⟨he, hs⟩ := quiet_or quiet
    have rest (σ : M.Store) := evalArgs_over L es σ hs
    have first := (eval_over L e σ he).andThen rest
    cases e with
    | var i => simp only [evalArgs]; exact (rest σ).prependTo
    | _ => simp only [evalArgs]; exact first
end

mutual
/-- And so does a condition. -/
theorem test_over (L : Locals M) : ∀ (c : Test) (σ : M.Store), (∀ q, testAsks q c = true → quietAbout P below q = true) →
    Gives (test ⟨P, fs, cx, ag⟩ L c σ) (test ⟨P, fs ++ below, cx, ag⟩ L c σ)
  | .is a b, σ, quiet | .compare _ a b, σ, quiet | .contains a b, σ, quiet | .compareByValue _ a b, σ, quiet | .containsByValue a b, σ, quiet => by
    simp only [test]; exact (evalAll_over L [a, b] σ quiet).with fun _ _ => .refl _
  | .isOneOf a bs, σ, quiet | .isByValue a bs, σ, quiet => by simp only [test]; exact (evalAll_over L (a :: bs) σ quiet).with fun _ _ => .refl _
  | .isA a t, σ, quiet => by
    simp only [test]
    exact (eval_over L a σ quiet).with fun v σ => .of_eq (congrArg (fun b => Res.ok b σ) (isAIn_over σ false t v))
  | .isAByValue a t, σ, quiet => by
    simp only [test]
    exact (eval_over L a σ quiet).with fun v σ => .of_eq (congrArg (fun b => Res.ok b σ) (isAIn_over σ true t v))
  | .hasField a _, σ, quiet | .hasSlot a _, σ, quiet | .isInstanceOf a _, σ, quiet => by simp only [test]; exact (eval_over L a σ quiet).with fun _ _ => .refl _
  | .hasInternalMethod a _, σ, quiet => by simp only [test]; exact (eval_over L a σ quiet).with fun _ _ => .of_eq rfl
  | .isPresent a, σ, quiet => by simp only [test]; exact (evalArgs_over L [a] σ quiet).with fun _ _ => .refl _
  | .not c, σ, quiet => by simp only [test]; exact (test_over L c σ quiet).with fun _ _ => .refl _
  | .and cs, σ, quiet => by simp only [test]; exact testAll_over L cs σ quiet
  | .or cs, σ, quiet => by simp only [test]; exact testAny_over L cs σ quiet
  | .implies c d, σ, quiet => by
    have ⟨hc, hd⟩ := quiet_or quiet
    simp only [test]
    refine Gives.with (f := ifFalse fun σ => .ok true σ) (g := ifFalse fun σ => .ok true σ) ((test_over L c σ hc).with fun b σ => ?_) fun _ _ => .refl _
    cases b with
    | true => exact test_over L d σ hd
    | false => exact .refl _
  | .pred p es, σ, quiet => by
    have ⟨hp, he⟩ := quiet_or quiet
    simp only [test]
    exact (evalAll_over L es σ he).with fun vs σ => .of_eq (congrArg (Res.ofExcept σ) (predicate_over p hp vs σ))
theorem testAll_over (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), (∀ q, testsAsk q cs = true → quietAbout P below q = true) →
    Gives (testAll ⟨P, fs, cx, ag⟩ L cs σ) (testAll ⟨P, fs ++ below, cx, ag⟩ L cs σ)
  | [], σ, _ => by simp only [testAll]; exact .refl _
  | c :: cs, σ, quiet => by
    have ⟨hc, hs⟩ := quiet_or quiet
    simp only [testAll]
    refine (test_over L c σ hc).with fun b σ => ?_
    cases b with
    | true => exact testAll_over L cs σ hs
    | false => exact .refl _
theorem testAny_over (L : Locals M) : ∀ (cs : List Test) (σ : M.Store), (∀ q, testsAsk q cs = true → quietAbout P below q = true) →
    Gives (testAny ⟨P, fs, cx, ag⟩ L cs σ) (testAny ⟨P, fs ++ below, cx, ag⟩ L cs σ)
  | [], σ, _ => by simp only [testAny]; exact .refl _
  | c :: cs, σ, quiet => by
    have ⟨hc, hs⟩ := quiet_or quiet
    simp only [testAny]
    refine (test_over L c σ hc).with fun b σ => ?_
    cases b with
    | true => exact .refl _
    | false => exact testAny_over L cs σ hs
end

/-! ## Actions -/

section
variable (fs gs : List (Frame M.toSorts)) (realm : Ref)

theorem createObjects_callers : ∀ (is : List Intrinsic) (made : List (Name × Value M)) (σ : M.Store),
    Realm.createObjects ⟨P, gs, cx, ag⟩ realm is made σ = Realm.createObjects ⟨P, fs, cx, ag⟩ realm is made σ
  | [], _, _ => rfl
  | _ :: is, _, _ => createObjects_callers is _ _

variable (objects : NameMap (Value M)) (proto : Option (Value M))

theorem tableProperties_callers : ∀ (ps : List PropertyDef) (made : List (Key M.toSorts × Property M.toSorts)),
    Realm.tableProperties ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ ps made = Realm.tableProperties ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ ps made
  | [], _ => rfl
  | p :: ps, made => by
    funext σ
    simp only [Realm.tableProperties, tableProperties_callers ps]
    split
    · next p _ => cases p <;> rfl
    · rfl

mutual
theorem slotValue_callers : ∀ v : SlotValue,
    Realm.slotValue ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ v = Realm.slotValue ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ v
  | .lit _ | .newSymbol _ => by funext σ; simp only [Realm.slotValue]; rfl
  | .implementation _ => by funext σ; simp only [Realm.slotValue]
  | .list vs | .record _ vs => by funext σ; simp only [Realm.slotValue, slotValues_callers vs]
theorem slotValues_callers : ∀ vs : List SlotValue,
    Realm.slotValues ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ vs = Realm.slotValues ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ vs
  | [] => by funext σ; simp only [Realm.slotValues]
  | v :: vs => by funext σ; simp only [Realm.slotValues, slotValue_callers v, slotValues_callers vs]
end

theorem tableSlots_callers : ∀ (vs : List (Name × SlotValue)) (made : List (Name × Value M)),
    Realm.tableSlots ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ vs made = Realm.tableSlots ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ vs made
  | [], _ => rfl
  | (_, v) :: vs, _ => by funext σ; simp only [Realm.tableSlots, slotValue_callers fs gs realm objects proto v, tableSlots_callers vs]

theorem fillAll_callers : ∀ is : List Intrinsic,
    Realm.fillAll ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ is = Realm.fillAll ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ is
  | [] => rfl
  | i :: is => by
    funext σ
    have fill (o : Ref) : Realm.fill ⟨⟨P, gs, cx, ag⟩, realm, objects, proto⟩ i o = Realm.fill ⟨⟨P, fs, cx, ag⟩, realm, objects, proto⟩ i o := by
      funext σ
      have slots := funext fun made => tableSlots_callers (P := P) (cx := cx) (ag := ag) fs gs realm objects proto i.slots made
      simp only [Realm.fill, slots, tableProperties_callers fs gs]
      rfl
    simp only [Realm.fillAll, fill, fillAll_callers is]

end

/-- An action reads nothing of the activations below but what it asks. -/
theorem action_over (a : Notation.Action) (quiet : ∀ q, instrAsks q (.act a []) = true → quietAbout P below q = true) (vs : List (Value M)) (σ : M.Store) :
    Act.run a ⟨P, fs ++ below, cx, ag⟩ vs σ cx = Act.run a ⟨P, fs, cx, ag⟩ vs σ cx := by
  cases a
  case takeGarbage => exact Bool.noConfusion (quiet .garbage rfl)
  case createIntrinsics =>
    show Act.createIntrinsics _ vs σ cx = Act.createIntrinsics _ vs σ cx
    unfold Act.createIntrinsics
    split
    · split
      · simp only [Realm.createIntrinsics, createObjects_callers fs (fs ++ below), fillAll_callers fs (fs ++ below)]
      · rfl
    · rfl
  all_goals rfl

/-! ## Searches -/

section
variable {c : Test} (quiet : ∀ q, testAsks q c = true → quietAbout P below q = true) (x : Nat)
include quiet

theorem seek_over (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seek ⟨P, fs, cx, ag⟩ c x wanted vs L σ) (seek ⟨P, fs ++ below, cx, ag⟩ c x wanted vs L σ)
  | [], _, _ => .refl _
  | v :: vs, L, σ => by
    simp only [seek]
    cases test_over (fs := fs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> cases wanted <;> first | exact .refl _ | exact seek_over _ vs _ σ

theorem seekOne_over : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seekOne ⟨P, fs, cx, ag⟩ c x vs found L σ) (seekOne ⟨P, fs ++ below, cx, ag⟩ c x vs found L σ)
  | [], _, _, _ => .refl _
  | v :: vs, found, L, σ => by
    simp only [seekOne]
    cases test_over (fs := fs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> cases found <;> first | exact .refl _ | exact seekOne_over vs _ _ σ

theorem seekFirst_over : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store),
    Gives (seekFirst ⟨P, fs, cx, ag⟩ c x vs L σ) (seekFirst ⟨P, fs ++ below, cx, ag⟩ c x vs L σ)
  | [], _, _ => .refl _
  | v :: vs, L, σ => by
    simp only [seekFirst]
    cases test_over (fs := fs) (cx := cx) (ag := ag) (setLocal L x v) c σ quiet with
    | fails h is => rw [h]; exact .fails rfl is
    | of_eq h =>
      rw [h]
      cases test ⟨P, fs, cx, ag⟩ (setLocal L x v) c σ with
      | fail => exact .refl _
      | ok b σ => cases b <;> first | exact .refl _ | exact seekFirst_over vs _ σ

theorem seekNext_over (r : Nat) : ∀ (most : Nat) (L : Locals M) (σ : M.Store),
    Gives (seekNext ⟨P, fs, cx, ag⟩ c x r most L σ) (seekNext ⟨P, fs ++ below, cx, ag⟩ c x r most L σ)
  | 0, _, _ => .refl _
  | most + 1, L, σ => by
    unfold seekNext
    split
    · next v rest _ =>
      simp only
      cases test_over (fs := fs) (cx := cx) (ag := ag) (setLocal (setLocal L r rest) x v) c σ quiet with
      | fails h is => rw [h]; exact .fails rfl is
      | of_eq h =>
        rw [h]
        cases test ⟨P, fs, cx, ag⟩ (setLocal (setLocal L r rest) x v) c σ with
        | fail => exact .refl _
        | ok b σ => cases b <;> first | exact .refl _ | exact seekNext_over r most _ σ
    · exact .refl _
    · exact .refl _

theorem lookFor_over (L : Locals M) (what : Search) {xs : Exp} (hx : ∀ q, expAsks q xs = true → quietAbout P below q = true) (σ : M.Store) :
    Gives (lookFor ⟨P, fs, cx, ag⟩ L what x xs c σ) (lookFor ⟨P, fs ++ below, cx, ag⟩ L what x xs c σ) := by
  refine Gives.with (f := find _ L what c x) (g := find _ L what c x) ((eval_over L (.elements xs) σ hx).with fun _ _ => .refl _) fun vs σ => ?_
  cases what <;> first | exact seek_over quiet x _ vs L σ | exact seekOne_over quiet x vs none L σ

theorem lookForFirst_over (L : Locals M) (r : Nat) {xs : Exp} (hx : ∀ q, expAsks q xs = true → quietAbout P below q = true) (σ : M.Store) :
    Gives (lookForFirst ⟨P, fs, cx, ag⟩ L x r xs c σ) (lookForFirst ⟨P, fs ++ below, cx, ag⟩ L x r xs c σ) := by
  refine Gives.with (f := goToFirst _ L c x r) (g := goToFirst _ L c x r) (eval_over L (.elements xs) σ hx) fun v σ => ?_
  simp only [goToFirst]
  split
  · exact (seekFirst_over quiet x _ L σ).with fun _ _ => .refl _
  · exact .refl _

end

/-! ## Steps -/

/-- The same configuration with these activations below its own. -/
def _root_.Ecma.Machine.Config.over {H : HostOps M} (c : Config M H) (below : List (Frame M.toSorts)) : Config M H := { c with frames := c.frames ++ below }

/-- The local that gets what these activations return in the end, in the one that is below them; `d` is the one where there are none. -/
def returnsTo : List (Frame M.toSorts) → (d : Nat) → Nat
  | [], d => d
  | .alg _ _ _ d :: fs, _ | .resumed _ d :: fs, _ => returnsTo fs d

theorem returnsTo_append : ∀ (gs fs : List (Frame M.toSorts)) (d : Nat), returnsTo (gs ++ fs) d = returnsTo fs (returnsTo gs d)
  | [], _, _ => rfl
  | .alg _ _ _ d :: gs, fs, _ | .resumed _ d :: gs, fs, _ => returnsTo_append gs fs d

/-- What a step gives when these activations are below: the same, with these below it. When the piece of the run is done, its value goes to what is below, into the local `d`, and that
is the same one for the whole run. Of a stop nothing is said, but when `limits` asks for it: then a stop at a limit is the same one. -/
inductive StepOver {H : HostOps M} (below : List (Frame M.toSorts)) (limits : Bool) (d : Nat) : StepResult M H → StepResult M H → Prop where
  | next {c : Config M H} (hd : returnsTo c.frames 0 = d) : StepOver below limits d (.next c) (.next (c.over below))
  | needs {c : Config M H} {f g : H.Choice → Option (Config M H)} (h : ∀ x, g x = (f x).map (·.over below)) (hd : ∀ x c', f x = some c' → returnsTo c'.frames 0 = d) :
      StepOver below limits d (.needs c f) (.needs (c.over below) g)
  | done {v : Value M} {c : Config M H} : StepOver below limits d (.done v c) (returnValue d below c.context c.agent c.host c.steps v c.store)
  | stop {why : Stop} {c : Config M H} {y : StepResult M H} (h : limits = true → stopsAtLimit why = true → y = .stop why (c.over below) ∧ returnsTo c.frames 0 = d) :
      StepOver below limits d (.stop why c) y

theorem deliver_over : ∀ (fs : List (Frame M.toSorts)) (d : Nat) (v : Value M),
    (∃ gs, deliver fs d v = some gs ∧ deliver (fs ++ below) d v = some (gs ++ below) ∧ returnsTo gs 0 = returnsTo fs d) ∨
      deliver fs d v = none ∧ deliver (fs ++ below) d v = deliver below (returnsTo fs d) v
  | [], _, _ => .inr ⟨rfl, rfl⟩
  | .alg .. :: _, _, _ => .inl ⟨_, rfl, rfl, rfl⟩
  | .resumed _ d :: fs, _, v => deliver_over fs d v

theorem split_over : ∀ {fs above a : List (Frame M.toSorts)} {c : Ref} {d : Nat} {rest : List (Frame M.toSorts)}, split fs above = some (a, c, d, rest) →
    split (fs ++ below) above = some (a, c, d, rest ++ below) ∧ ∀ d', returnsTo rest d = returnsTo fs d'
  | [], _, _, _, _, _, h => by cases h
  | .resumed .. :: _, _, _, _, _, _, h => by cases h; exact ⟨rfl, fun _ => rfl⟩
  | .alg _ _ _ d :: fs, _, _, _, _, _, h => ⟨(split_over (fs := fs) h).1, fun _ => (split_over (fs := fs) h).2 d⟩

/-- The activation that throws the error for a limit is the same one, when the piece has it. -/
theorem thrower_over : ∀ {fs rest : List (Frame M.toSorts)} {d : Nat}, thrower P fs = some (rest, d) →
    thrower P (fs ++ below) = some (rest ++ below, d) ∧ ∀ d', returnsTo rest d = returnsTo fs d'
  | [], _, _, h => by cases h
  | .resumed .. :: _, _, _, h => by cases h
  | .alg _ _ _ d :: fs, _, _, h => by
    rw [List.cons_append]
    unfold thrower at h ⊢
    split at h
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · exact ⟨(thrower_over h).1, fun _ => (thrower_over h).2 d⟩
      · cases h
    · cases h

section
variable {H : HostOps M} {limits : Bool} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

theorem returnValue_over (v : Value M) (σ : M.Store) : StepOver below limits (returnsTo fs dst) (returnValue dst fs cx ag h k v σ) (returnValue dst (fs ++ below) cx ag h k v σ) := by
  unfold returnValue
  rcases deliver_over (below := below) fs dst v with ⟨gs, h₁, h₂, hd⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  · exact .next hd
  · exact .done

/-- What goes on with a result goes on alike, and stops at a failure. -/
theorem StepOver.with {α : Type} {x y : Res M α} {f g : Res M α → StepResult M H} (hx : Gives x y) (hf : ∀ a σ, StepOver below limits (returnsTo fs dst) (f (.ok a σ)) (g (.ok a σ)))
    (fails : ∀ why σ, f (.fail why σ) = stopHere alg pc L dst fs cx ag h k p why σ ∧ g (.fail why σ) = stopHere alg pc L dst (fs ++ below) cx ag h k p why σ :=
      by exact fun _ _ => ⟨rfl, rfl⟩) : StepOver below limits (returnsTo fs dst) (f x) (g y) := by
  cases hx with
  | of_eq e =>
    rw [e]
    cases x with
    | ok a σ => exact hf a σ
    | fail why σ => rw [(fails why σ).1, (fails why σ).2]; exact .stop fun _ _ => ⟨rfl, rfl⟩
  | @fails why σ e is =>
    rw [e, (fails why σ).1]
    refine .stop fun _ l => ?_
    rw [show stopsAtLimit (why.stop alg p) = isLimit why by cases why <;> rfl, is] at l; cases l

/-- Ends a goal where both do the same, with others below. -/
macro "both_over" : tactic => `(tactic| first
  | exact .next rfl
  | exact .stop fun _ _ => ⟨rfl, rfl⟩
  | exact returnValue_over ..)

theorem call_over {H : HostOps M} (h : H.State) (d : Nat) (f : Callee) (σ₀ σ : M.Store) (vs : List (Value M)) :
    StepOver below limits (returnsTo fs dst) (callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ₀ (.ok vs σ))
      (callWith alg pc L dst (fs ++ below) cx ag k p ⟨P, fs ++ below, cx, ag⟩ H h d f σ₀ (.ok vs σ)) := by
  have start (q : Proc) (h : H.State) (x : Res M (List (Value M))) : StepOver below limits (returnsTo fs dst) (started alg pc L dst fs cx ag h k p q d x) (started alg pc L dst (fs ++ below) cx ag h k p q d x) := by
    cases x <;> both_over
  simp only [callWith]
  cases tooMuch σ cx f vs with
  | some which =>
    simp only
    rw [show callError ⟨P, fs ++ below, cx, ag⟩ which alg σ = callError ⟨P, fs, cx, ag⟩ which alg σ from rfl]
    cases callError ⟨P, fs, cx, ag⟩ which alg σ <;> both_over
  | none =>
    simp only
    rw [show resolve ⟨P, fs ++ below, cx, ag⟩ σ f vs = resolve ⟨P, fs, cx, ag⟩ σ f vs from rfl]
    cases resolve ⟨P, fs, cx, ag⟩ σ f vs with
    | error => both_over
    | ok t =>
      simp only [enter]
      cases P.def? t.alg with
      | none => both_over
      | some df => cases df with
        | proc q =>
          simp only
          cases bindArgs t.lenient q.params t.args σ with
          | fail => both_over
          | ok vs σ =>
            simp only [asked]
            split
            · exact start q h _
            · both_over
        | host =>
          simp only
          cases H.op t.alg t.args k σ h with
          | value => both_over
          | call a args σ h =>
            simp only [answered]
            split <;> first | exact start _ h _ | both_over
          | stop => both_over
          | choose answer =>
            exact .needs (fun x => by cases answer x <;> rfl) fun x c' hc => by
              cases ha : answer x with
              | none => simp only [ha] at hc; cases hc
              | some => simp only [ha] at hc; cases hc; rfl

theorem exec_over (σ : M.Store) (i : Instr) (quiet : ∀ q, instrAsks q i = true → quietAbout P below q = true) :
    StepOver below limits (returnsTo fs dst) (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i)
      (exec alg pc L dst (fs ++ below) cx ag k p H h ⟨P, fs ++ below, cx, ag⟩ σ i) := by
  cases i with
  | eval d e =>
    exact .with alg pc L dst fs cx ag h k p (f := putIn alg pc L dst fs cx ag h k p d) (g := putIn alg pc L dst (fs ++ below) cx ag h k p d) (eval_over L e σ quiet)
      fun _ _ => by both_over
  | ret e =>
    exact .with alg pc L dst fs cx ag h k p (f := returned alg pc L dst fs cx ag h k p) (g := returned alg pc L dst (fs ++ below) cx ag h k p) (eval_over L e σ quiet)
      fun _ _ => by both_over
  | returnIfAbrupt d e =>
    refine .with alg pc L dst fs cx ag h k p (f := unwrapped alg pc L dst fs cx ag h k p d) (g := unwrapped alg pc L dst (fs ++ below) cx ag h k p d) (eval_over L e σ quiet)
      fun v σ => ?_
    cases v with
    | completion t v w => simp only [unwrapped]; cases Nat.beq t n%"normal" <;> both_over
    | _ => both_over
  | mustBeNormal d e =>
    refine .with alg pc L dst fs cx ag h k p (f := normalOnly alg pc L dst fs cx ag h k p d) (g := normalOnly alg pc L dst (fs ++ below) cx ag h k p d) (eval_over L e σ quiet)
      fun v σ => ?_
    cases v with
    | completion t v w => simp only [normalOnly]; cases Nat.beq t n%"normal" <;> cases limitOf t w <;> both_over
    | _ => both_over
  | setField r f e =>
    refine .with alg pc L dst fs cx ag h k p (f := putInField alg pc L dst fs cx ag h k p f) (g := putInField alg pc L dst (fs ++ below) cx ag h k p f)
      (evalAll_over L [r, e] σ quiet) fun vs σ => ?_
    simp only [putInField]
    split <;> first | both_over | (split <;> both_over)
  | setElem l i e =>
    refine .with alg pc L dst fs cx ag h k p (f := putInList alg pc L dst fs cx ag h k p) (g := putInList alg pc L dst (fs ++ below) cx ag h k p)
      (evalAll_over L [l, i, e] σ quiet) fun vs σ => ?_
    simp only [putInList]
    split
    · split
      · split <;> both_over
      · both_over
    · both_over
    · next h => cases h
  | act a es =>
    have ⟨ha, he⟩ : (∀ q, instrAsks q (.act a []) = true → quietAbout P below q = true) ∧ ∀ q, allAsk q es = true → quietAbout P below q = true := by
      cases a with
      | takeGarbage => exact Bool.noConfusion (quiet .garbage rfl)
      | _ => exact ⟨fun _ h => (by cases h), quiet⟩
    refine .with alg pc L dst fs cx ag h k p (f := actOn alg pc L dst fs cx ag h k p a ⟨P, fs, cx, ag⟩) (g := actOn alg pc L dst (fs ++ below) cx ag h k p a ⟨P, fs ++ below, cx, ag⟩)
      (evalArgs_over L es σ he) fun vs σ => ?_
    simp only [actOn, action_over a ha vs σ]
    cases Act.run a ⟨P, fs, cx, ag⟩ vs σ cx <;> both_over
  | call d f es =>
    exact .with alg pc L dst fs cx ag h k p (f := callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ)
      (g := callWith alg pc L dst (fs ++ below) cx ag k p ⟨P, fs ++ below, cx, ag⟩ H h d f σ) (evalArgs_over L es σ quiet) fun vs σ => call_over alg pc L dst fs cx ag k p h d f _ σ vs
  | jump skip => both_over
  | loop back => both_over
  | branch c skip =>
    exact .with alg pc L dst fs cx ag h k p (f := branchOn alg pc L dst fs cx ag h k p skip) (g := branchOn alg pc L dst (fs ++ below) cx ag h k p skip) (test_over L c σ quiet)
      fun b _ => by cases b <;> both_over
  | assert c =>
    exact .with alg pc L dst fs cx ag h k p (f := assertThat alg pc L dst fs cx ag h k p) (g := assertThat alg pc L dst (fs ++ below) cx ag h k p) (test_over L c σ quiet)
      fun b _ => by cases b <;> both_over
  | next x r skip => simp only [exec, nextOf]; split <;> both_over
  | nextSuch x r c skip =>
    refine .with alg pc L dst fs cx ag h k p (f := nextFound alg pc L dst fs cx ag h k p skip) (g := nextFound alg pc L dst (fs ++ below) cx ag h k p skip)
      (seekNext_over quiet x r _ L σ) fun q _ => ?_
    obtain ⟨o, L'⟩ := q
    cases o <;> both_over
  | first x r xs c skip =>
    have ⟨hx, hc⟩ := quiet_or quiet
    refine .with alg pc L dst fs cx ag h k p (f := firstFound alg pc L dst fs cx ag h k p skip) (g := firstFound alg pc L dst (fs ++ below) cx ag h k p skip)
      (lookForFirst_over hc x L r hx σ) fun q _ => ?_
    obtain ⟨o, L'⟩ := q
    cases o <;> both_over
  | search what d x xs c =>
    have ⟨hx, hc⟩ := quiet_or quiet
    refine .with alg pc L dst fs cx ag h k p (f := searched alg pc L dst fs cx ag h k p what d x) (g := searched alg pc L dst (fs ++ below) cx ag h k p what d x)
      (lookFor_over hc x L what hx σ) fun found _ => ?_
    simp only [searched]
    cases what.answer found <;> both_over
  | resume d c v =>
    refine .with alg pc L dst fs cx ag h k p (f := resumeWith alg pc L dst fs cx ag h k p d) (g := resumeWith alg pc L dst (fs ++ below) cx ag h k p d)
      (evalAll_over L [c, v] σ quiet) fun vs σ => ?_
    have run (c : Ref) (σ : M.Store) (above : Option (List (Frame M.toSorts))) :
        StepOver below limits (returnsTo fs dst) (runContext alg pc L dst fs cx ag h k p c d σ above) (runContext alg pc L dst (fs ++ below) cx ag h k p c d σ above) := by
      cases above with
      | none => both_over
      | some above =>
        have next := StepOver.next (limits := limits) (below := below) (c := (⟨above ++ .resumed c d :: .alg alg (pc + 1) L dst :: fs, cx, ag, M.setSuspended σ c [], h, k⟩ : Config M H))
          (returnsTo_append above _ 0)
        simp only [Config.over, List.append_assoc, List.cons_append] at next
        exact next
    simp only [resumeWith]
    split
    · split <;> exact run _ _ _
    · both_over
    · next h => cases h
  | suspend d r v c =>
    refine .with alg pc L dst fs cx ag h k p (f := suspendWith alg pc L dst fs cx ag h k p d) (g := suspendWith alg pc L dst (fs ++ below) cx ag h k p d)
      (evalAll_over L [r, v, c] σ quiet) fun vs σ => ?_
    simp only [suspendWith]
    split
    · next caller v c σ _ =>
      cases isRunningContext cx caller with
      | false => both_over
      | true =>
        cases hs : split fs [] with
        | none => exact .stop fun _ l => by cases l
        | some q =>
          obtain ⟨above, c', d', rest⟩ := q
          have ⟨hs, hd⟩ := split_over (below := below) hs
          simp only [hs, ← hd dst]
          cases Nat.beq c c' with
          | true => exact returnValue_over ..
          | false => exact .stop fun _ l => by cases l
    · both_over
    · next h => cases h
  | unsupported => both_over

end

/-- The error for a limit that the piece throws is the same one. -/
theorem limitError_over {H : HostOps M} {which : Name} {c : Config M H} {e : Value M} {σ : M.Store} {rest : List (Frame M.toSorts)} {d : Nat}
    (h : limitError P which c = some (e, σ, rest, d)) : limitError P which (c.over below) = some (e, σ, rest ++ below, d) ∧ returnsTo rest d = returnsTo c.frames 0 := by
  obtain ⟨fs, cx, ag, σ', hs, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · cases h
  cases f with
  | resumed => cases h
  | alg a pc L dst =>
    unfold limitError at h ⊢
    simp only [Config.over, List.cons_append] at h ⊢
    cases hw : M.limits.error? which a with
    | none => rw [hw] at h; cases h
    | some error =>
      rw [hw] at h
      cases ht : thrower P (.alg a pc L dst :: fs) with
      | none => rw [ht] at h; cases h
      | some q =>
        obtain ⟨rest', d'⟩ := q
        have ⟨over, hd⟩ := thrower_over (below := below) ht
        rw [List.cons_append] at over
        rw [ht] at h
        rw [over]
        simp only at h ⊢
        rw [show Prim.newError ⟨P, rest' ++ below, cx, ag⟩ [.enum error] σ' = Prim.newError ⟨P, rest', cx, ag⟩ [.enum error] σ' from rfl]
        split at h
        · cases h; exact ⟨rfl, hd 0⟩
        · cases h

/-- spec 020 FR5: what a step gives depends on the activations of this piece of the run alone, and not on those below it, when they make no difference to what it asks. Where the piece alone goes
on, asks for a choice or is done, it does so alike with these below it. -/
theorem step_over {H : HostOps M} {c : Config M H} (quiet : ∀ q, nextAsks P c q = true → quietAbout P below q = true) :
    StepOver below false (returnsTo c.frames 0) (step P H c) (step P H (c.over below)) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact .stop nofun
  cases f with
  | resumed => exact .stop nofun
  | alg alg pc L dst =>
    have quiet : ∀ q, (match fetch P alg pc with | some l => instrAsks q l.instr | none => false) = true → quietAbout P below q = true := quiet
    show StepOver below false (returnsTo fs dst) (runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc)) (runLine P H alg pc L dst (fs ++ below) cx ag σ h k (fetch P alg pc))
    cases hl : fetch P alg pc with
    | none => exact .stop nofun
    | some l =>
      obtain ⟨p, i⟩ := l
      rw [hl] at quiet
      have done := exec_over (limits := true) alg pc L dst fs cx ag h (k + 1) p σ i quiet
      simp only [runLine]
      generalize exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i = x,
        exec alg pc L dst (fs ++ below) cx ag (k + 1) p H h ⟨P, fs ++ below, cx, ag⟩ σ i = y at done
      cases done with
      | next hd => exact .next hd
      | needs h hd => exact .needs h hd
      | @done v c =>
        have same : seenByProgram P (k + 1) (returnValue (returnsTo fs dst) below c.context c.agent c.host c.steps v c.store) =
            returnValue (returnsTo fs dst) below c.context c.agent c.host c.steps v c.store := by unfold returnValue; split <;> rfl
        rw [same]; exact .done
      | @stop why c y same =>
        cases why with
        | limit which =>
          obtain ⟨rfl, frames⟩ := same rfl rfl
          simp only [seenByProgram]
          cases he : limitError P which c with
          | none => exact .stop nofun
          | some q =>
            obtain ⟨e, σ', rest, d⟩ := q
            have ⟨over, hd⟩ := limitError_over (below := below) he
            rw [over, ← frames, ← hd]
            exact returnValue_over ..
        | _ => exact .stop nofun

/-! ## Runs -/

variable {H : HostOps M}

theorem Step_over {c c' : Config M H} {x : Option H.Choice} (quiet : ∀ q, nextAsks P c q = true → quietAbout P below q = true) (h : Step P H c x c') :
    Step P H (c.over below) x (c'.over below) ∧ returnsTo c'.frames 0 = returnsTo c.frames 0 := by
  have over := step_over quiet
  rcases step_spec.1 h with ⟨hs, rfl⟩ | ⟨f, y, hs, rfl, hy⟩
  · rw [hs] at over
    generalize hy : step P H (c.over below) = y at over
    cases over with
    | next hd => exact ⟨step_spec.2 (.inl ⟨hy, rfl⟩), hd⟩
  · rw [hs] at over
    generalize hg : step P H (c.over below) = y at over
    cases over with
    | needs hf hd => exact ⟨step_spec.2 (.inr ⟨_, _, hg, rfl, by rw [hf, hy]; rfl⟩), hd _ _ hy⟩

/-- Nothing in the run from `c` looks for garbage. In ES2026 only `#collectGarbage` does, which comes before WeakRefDeref, and only when the host wants to take some. -/
def LooksForNoGarbage (P : Machine.Program) (c : Config M H) : Prop := ∀ cs x, Reaches P H c cs x → nextAsks P x .garbage = false

/-- spec 020 FR5: a piece of a run comes as far with other activations below it, with the same choices, when these are quiet. What it returns in the end goes to the same local all the way. -/
theorem reaches_over (quiet : quiet P below = true) {c w : Config M H} {cs : List H.Choice} (h : Reaches P H c cs w) (no : LooksForNoGarbage P c) :
    Reaches P H (c.over below) cs (w.over below) ∧ returnsTo w.frames 0 = returnsTo c.frames 0 := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | @step c c' w x cs hs _ ih =>
    have ⟨over, hd⟩ := Step_over (fun q hq => quiet_about quiet q fun e => by subst e; rw [no [] c .refl] at hq; cases hq) hs
    have ⟨rest, hd'⟩ := ih fun cs y hy => no _ y (.step hs hy)
    exact ⟨.step over rest, hd'.trans hd⟩

/-- When it is done, its value is in that local of the activation below it, and the run goes on there. -/
theorem returns_over {a : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} (quiet : quiet P (.alg a pc L dst :: below) = true) {c w c' : Config M H} {cs : List H.Choice} {v : Value M}
    (h : Reaches P H c cs w) (done : step P H w = .done v c') (no : LooksForNoGarbage P c) :
    Reaches P H (c.over (.alg a pc L dst :: below)) cs
      ⟨.alg a pc (setLocal L (returnsTo c.frames 0) v) dst :: below, c'.context, c'.agent, c'.store, c'.host, c'.steps⟩ := by
  have ⟨over, hd⟩ := reaches_over quiet h no
  have last := step_over (c := w) (fun q hq => quiet_about quiet q fun e => by subst e; rw [no cs w h] at hq; cases hq)
  rw [done] at last
  generalize hy : step P H (w.over (.alg a pc L dst :: below)) = y at last
  cases last
  rw [hd] at hy
  have next {c w v : Config M H} {cs : List H.Choice} (h : Reaches P H c cs w) (hs : Step P H w none v) : Reaches P H c cs v := by
    induction h with
    | refl => exact .step hs .refl
    | step hs' _ ih => exact .step hs' (ih hs)
  exact next over (Step_of_next hy)

end

end Facts
