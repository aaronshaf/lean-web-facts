import Facts.Filling

/-!
# What is known of an unknown

An unknown can be known to be a Number, or one that is an integer between two others, or a String that is not longer than so many code units, or an integer that is a mathematical value.
That answers most of what the steps of the standard ask of it: whether it is an object, a Reference Record, a String. `Shape.isA` gives the answer when it is the same for every value of
the shape, and `none` when it depends on which one it is. Of two kinds of unknowns little is known: `any` is some value of the language, which can be an object, too, and `hidden` can be
anything that is there. A new shape needs a case in `Has`, in the questions here, and in their proofs (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

/-- What a value is known to be. -/
inductive Shape where
  | number
  /-- a Number that is an integer, and not *-0*. It is not less than one integer, and not more than another one, where there are such bounds -/
  | whole (least most : Option Int)
  | string (most : Nat)
  /-- an integer, which is a mathematical value, with such bounds -/
  | integer (least most : Option Int)
  /-- some value of the language -/
  | any
  /-- anything that is there, also what is no value of the language, such as a Record, a List or a Parse Node -/
  | hidden
deriving DecidableEq, Repr

/-- Whether the values of a shape can be something else than values of the language. An unknown of such a shape has a mark and no Symbol. -/
def Shape.isMarked : Shape → Bool
  | .integer _ _ | .hidden => true
  | _ => false

/-- Whether the values of a shape are Numbers. -/
def Shape.isNumber : Shape → Bool
  | .number | .whole _ _ => true
  | _ => false

/-- Whether an integer is where it has to be. -/
def liesIn (least most : Option Int) (n : Int) : Bool :=
  (match least with | some a => decide (a ≤ n) | none => true) && (match most with | some b => decide (n ≤ b) | none => true)

/-- A value has a shape. -/
inductive Shape.Has {M : Model} : Shape → Value M → Prop where
  | number (x : M.Number) : Shape.Has .number (.num x)
  | whole {least most : Option Int} (x : M.Number) (n : Int) (h : liesIn least most n = true) (hx : M.numView x = .real n) : Shape.Has (.whole least most) (.num x)
  | string {most : Nat} (s : M.Str) (h : M.strLength s ≤ most) : Shape.Has (.string most) (.str s)
  | integer {least most : Option Int} (n : Int) (h : liesIn least most n = true) : Shape.Has (.integer least most) (.math (.int n))
  | any (v : Value M) (h : v.isLanguageValue = true) : Shape.Has .any v
  | hidden (v : Value M) (h : isThing v = true) : Shape.Has .hidden v

/-- Whether an integer that is between two others is from `a` up to `b`, when that is so for all, or for none. -/
def isWithin (least most : Option Int) (a b : Int) : Option Bool :=
  match least, most with
  | some l, some m => if a ≤ l ∧ m ≤ b then some true else if m < a ∨ b < l then some false else none
  | some l, none => if b < l then some false else none
  | none, some m => if m < a then some false else none
  | none, none => none

/-- Whether an integer that is between two others is at least `a`, when that is so for all, or for none. -/
def isAtLeast (least most : Option Int) (a : Int) : Option Bool :=
  match least, most with
  | some l, some m => if a ≤ l then some true else if m < a then some false else none
  | some l, none => if a ≤ l then some true else none
  | none, some m => if m < a then some false else none
  | none, none => none

/-- Whether each value of a shape is of a kind. -/
def Shape.isKind : Shape → Kind → Option Bool
  | .integer l m, k => match k with
    | .mathematicalValue | .integer => some true
    | .nonNegativeInteger => isAtLeast l m 0
    | .positiveInteger => isAtLeast l m 1
    | .byte => isWithin l m 0 255
    | .codeUnit => isWithin l m 0 0xFFFF
    | .leadingSurrogate => isWithin l m 0xD800 0xDBFF
    | .trailingSurrogate => isWithin l m 0xDC00 0xDFFF
    | .codePoint => isWithin l m 0 0x10FFFF
    | _ => some false
  | .hidden, _ => none
  | .any, k => match k with
    | .languageValue => some true
    | .privateName | .mathematicalValue | .integer | .nonNegativeInteger | .positiveInteger | .closure | .jobClosure | .executionContext | .dataBlock | .sharedDataBlock | .charSet
    | .byte | .list | .record | .parseNode | .nonterminalInstance | .grammarSymbol | .nonterminal | .fieldName | .codeUnit | .leadingSurrogate | .trailingSurrogate | .codePoint
    | .sourceText | .algorithmSteps | .agentSignifier => some false
    | _ => none
  | .whole l m, k => match k with
    | .languageValue | .integralNumber => some true
    | .nonNegativeIntegralNumber | .nonNegativeFiniteNumber => isAtLeast l m 0
    | _ => some false
  | _, .languageValue => some true
  | .number, .integralNumber | .number, .nonNegativeIntegralNumber | .number, .nonNegativeFiniteNumber => none
  | .string _, .propertyKey => some true
  | .string _, .arrayIndex => none
  | _, _ => some false

/-- Whether it is known of a shape what kind of values it has: Numbers, Strings or integers. -/
def Shape.hasKind : Shape → Bool
  | .any | .hidden => false
  | _ => true

/-- An answer that depends on nothing but the kind of a value. -/
def Shape.says (s : Shape) (b : Bool) : Option Bool :=
  match s.hasKind with
  | true => some b
  | false => none

mutual
/-- Whether each value of a shape is of a type. -/
def Shape.isA (s : Shape) : Ty → Option Bool
  | .any => some true
  | .number => s.says s.isNumber
  | .string => s.says (match s with | .string _ => true | _ => false)
  | .undefined | .null | .boolean | .symbol | .bigint | .object | .errorObject _ | .withSlot _ => s.says false
  | .kind k => s.isKind k
  | .lit _ | .interval _ _ _ => none
  | .record _ | .recordWith _ _ | .listOf _ | .nonEmptyListOf _ | .completion _ _ | .node _ => match s with | .hidden => none | _ => some false
  | .either ts => s.isAnyOf ts
  | .butNot t u => match s.isA t, s.isA u with
    | some a, some b => some (a && !b)
    | _, _ => none
/-- The same for one of some types. -/
def Shape.isAnyOf (s : Shape) : List Ty → Option Bool
  | [] => some false
  | t :: ts => match s.isA t, s.isAnyOf ts with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
end

/-- Whether a value that is known is another one than each value of the shape. -/
def Shape.differs {S : Sorts} : Shape → Val S → Bool
  | .number, .num _ | .whole _ _, .num _ | .string _, .str _ | .integer _ _, .math _ | .hidden, _ => false
  | .any, v => !v.isLanguageValue
  | _, _ => true

variable {M : Model} {s : Shape} {v : Value M}

theorem Shape.differs_sound (hv : s.Has v) {w : Value M} (h : s.differs w = true) : isSame v w = false ∧ isSame w v = false := by
  by_cases any : s = .any
  · subst any
    cases hv with
    | any v hv =>
    cases w <;> first
      | (cases h; done)
      | (cases v <;> first | (cases hv; done) | exact ⟨rfl, rfl⟩)
      | (next k => cases v <;> first | (cases hv; done) | (cases k <;> exact ⟨rfl, rfl⟩))
  cases hv <;> cases w <;> first
    | exact absurd rfl any
    | (cases h; done)
    | exact ⟨rfl, rfl⟩
    | (rename_i k; cases k <;> exact ⟨rfl, rfl⟩)

theorem isAtLeast_sound {least most : Option Int} {n a : Int} (h : liesIn least most n = true) {c : Bool} (hc : isAtLeast least most a = some c) : decide (a ≤ n) = c := by
  unfold liesIn at h
  unfold isAtLeast at hc
  cases least <;> cases most <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h hc
  · cases hc
  · split at hc <;> cases hc
    exact decide_eq_false (by omega)
  · split at hc <;> cases hc
    exact decide_eq_true (by omega)
  · split at hc
    · cases hc; exact decide_eq_true (by omega)
    · split at hc <;> cases hc
      exact decide_eq_false (by omega)

/-- The mathematical value of a Number that is an integer. -/
theorem numMath_whole {x : M.Number} {n : Int} (hx : M.numView x = .real n) : M.numMath x = some (.int n) := by
  rw [M.laws.numMath_eq, hx]
  show some (Math.ofRat n) = _
  unfold Math.ofRat
  rw [dite_eq_left (Rat.den_intCast n)]
  exact congrArg (fun n => some (Math.int n)) (Rat.num_intCast n)

/-- The integer that a Number is, when it is one and not *-0*. -/
def wholeOf (x : M.Number) : Option Int :=
  match M.numView x with
  | .real q => if q.den = 1 then some q.num else none
  | _ => none

/-- What is known of a Number that is known. -/
def Shape.ofNumber (x : M.Number) : Shape :=
  match wholeOf x with
  | some n => .whole (some n) (some n)
  | none => .number

theorem liesIn_self (n : Int) : liesIn (some n) (some n) n = true := by simp only [liesIn, Int.le_refl, decide_true, Bool.and_self]

theorem Shape.ofNumber_has (x : M.Number) : (Shape.ofNumber x).Has (M := M) (.num x) := by
  unfold Shape.ofNumber wholeOf
  cases hx : M.numView x with
  | real q =>
    by_cases h : q.den = 1
    · simp only [ite_eq_left h]
      exact .whole x q.num (liesIn_self _) (hx.trans (congrArg NumberView.real (Rat.ext rfl h)))
    · simp only [ite_eq_right h]
      exact .number x
  | _ => exact .number x

theorem isNumber_has (hs : s.isNumber = true) (hv : s.Has v) : ∃ x, v = .num x := by
  cases hv <;> first | exact ⟨_, rfl⟩ | cases hs

theorem isWithin_sound {least most : Option Int} {n : Int} (h : liesIn least most n = true) {a b : Nat} {c : Bool} (hc : isWithin least most a b = some c) :
    Machine.between a b (.math (.int n) : Value M) = c := by
  have same : Machine.between a b (.math (.int n) : Value M) = decide ((a : Int) ≤ n ∧ n ≤ b) := by
    cases n with
    | ofNat n =>
      show (Nat.ble a n && Nat.ble n b) = _
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, decide_eq_true_eq]
      exact and_congr Int.ofNat_le.symm Int.ofNat_le.symm
    | negSucc n => exact (decide_eq_false fun h => by have := h.1; omega).symm
  rw [same]
  unfold liesIn at h
  unfold isWithin at hc
  cases least <;> cases most <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h hc
  · cases hc
  · split at hc <;> cases hc
    exact decide_eq_false (by omega)
  · split at hc <;> cases hc
    exact decide_eq_false (by omega)
  · split at hc
    · cases hc; exact decide_eq_true (by omega)
    · split at hc <;> cases hc
      exact decide_eq_false (by omega)

theorem Shape.isKind_sound (hv : s.Has v) (E : Env M) (σ : M.Store) {k : Kind} {b : Bool} (h : s.isKind k = some b) : Machine.isKind E σ v k = b := by
  cases hv with
  | number | string => cases k <;> first
    | (cases h; done)
    | (cases h; rfl)
  | hidden => cases h
  | any v hv => cases k <;> first
    | (cases h; done)
    | (cases h; exact hv)
    | (cases h; cases v <;> first | rfl | cases hv)
  | @integer least most n hn =>
    cases k <;> first
      | (cases h; rfl)
      | exact isWithin_sound hn h
      | skip
    · -- not negative
      rw [← isAtLeast_sound hn h]
      cases n with
      | ofNat n => exact (decide_eq_true (Int.natCast_nonneg n)).symm
      | negSucc n => exact (decide_eq_false (Int.not_le.2 (Int.negSucc_lt_zero n))).symm
    · -- positive
      rw [← isAtLeast_sound hn h]
      cases n with
      | ofNat n => cases n with
        | zero => rfl
        | succ n => exact (decide_eq_true (show (1 : Int) ≤ Int.ofNat (n + 1) by simp only [Int.ofNat_eq_natCast]; omega)).symm
      | negSucc n => exact (decide_eq_false (by have := Int.negSucc_lt_zero n; omega)).symm
  | @whole least most x n hn hx =>
    have hm := numMath_whole hx
    have whole : Prim.intOfNum x = some n := by unfold Prim.intOfNum; rw [hm]
    cases k <;> first
      | (cases h; rfl)
      | skip
    · -- an integral Number
      cases h
      show (Prim.intOfNum x).isSome = true
      rw [whole]; rfl
    · show (match Prim.intOfNum x with | some (.ofNat _) => true | _ => false) = b
      rw [← isAtLeast_sound hn h, whole]
      cases n with
      | ofNat n => exact (decide_eq_true (Int.natCast_nonneg n)).symm
      | negSucc n => exact (decide_eq_false (Int.not_le.2 (Int.negSucc_lt_zero n))).symm
    · show (match M.numMath x with | some x => !x.lt (.int 0) | none => false) = b
      rw [← isAtLeast_sound hn h, hm]
      have below : (Math.int n).lt (.int 0) = decide (n < 0) := by
        rw [Bool.eq_iff_iff, Math.lt_iff (p := (n : Rat)) (q := ((0 : Int) : Rat)) rfl rfl, decide_eq_true_eq]
        exact Rat.intCast_lt_intCast
      show (!(Math.int n).lt (.int 0)) = _
      rw [below, ← decide_not]; exact decide_eq_decide.2 Int.not_lt

mutual
/-- spec 025 FR3: what a shape answers is so for each value that has it, in every store. -/
theorem Shape.isA_sound (hv : s.Has v) (E : Env M) (σ : M.Store) : ∀ {t : Ty} {b : Bool}, s.isA t = some b → isAIn false E σ t v = b
  | .any, _, h => by cases h; rfl
  | .number, _, h | .string, _, h | .undefined, _, h | .null, _, h | .boolean, _, h | .symbol, _, h | .bigint, _, h | .object, _, h | .errorObject _, _, h
  | .withSlot _, _, h => by cases hv <;> cases h <;> rfl
  | .kind k, _, h => by simp only [isAIn, Bool.false_and]; exact s.isKind_sound hv E σ h
  | .lit _, _, h | .interval _ _ _, _, h => by cases h
  | .record _, _, h | .recordWith _ _, _, h | .listOf _, _, h | .nonEmptyListOf _, _, h | .completion _ _, _, h | .node _, _, h => by
    cases hv <;> cases h <;> first
      | rfl
      | (next hv => revert hv; cases v <;> first | exact fun _ => rfl | exact nofun)
  | .either ts, _, h => by simp only [isAIn]; exact Shape.isAnyOf_sound hv E σ h
  | .butNot t u, b, h => by
    simp only [Shape.isA] at h
    split at h
    · next a c ha hc => cases h; simp only [isAIn, Shape.isA_sound hv E σ ha, Shape.isA_sound hv E σ hc]
    · cases h
theorem Shape.isAnyOf_sound (hv : s.Has v) (E : Env M) (σ : M.Store) : ∀ {ts : List Ty} {b : Bool}, s.isAnyOf ts = some b → isAnyOfIn false E σ ts v = b
  | [], _, h => by cases h; rfl
  | t :: ts, b, h => by
    simp only [Shape.isAnyOf] at h
    split at h
    · next ha => cases h; simp only [isAnyOfIn, Shape.isA_sound hv E σ ha]
    · next hc _ => cases h; simp only [isAnyOfIn, Shape.isAnyOf_sound hv E σ hc]; split <;> rfl
    · next ha hc => cases h; simp only [isAnyOfIn, Shape.isA_sound hv E σ ha, Shape.isAnyOf_sound hv E σ hc]
    · cases h
end

end Facts
