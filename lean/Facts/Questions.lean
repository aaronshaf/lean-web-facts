import EcmaEngine.ComparisonCorrect
import Facts.Quantities
import Facts.Same

/-!
# Questions about unknowns

Whether the count is less than 10, or the same as 3, depends on the count. A run is done once for each answer (`Facts.Cases`), and there the answer is known. Here is which question a
condition asks, so that two programs that want to know the same ask the same, and when nothing has to be asked (spec 025 FR6). Two Numbers that are integers are compared as these
(`Facts.Integers`).
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect.Numbers (numIs_of_view numLt_of_view)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## *NaN* -/

/-- Whether a value is the Number *NaN*. -/
def isNotANumber : Value M → Bool
  | .num x => M.numIs x M.numNaN
  | _ => false

/-- The same of a value that can be unknown, when that is known. -/
def Knowledge.isNaN (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts Bool :=
  match K.hasKind v, v with
  | false, _ => .error none
  | true, .sym r => match K.shape r with
    | some .number => K.answer .isNaN [v]
    | _ => .ok false
  | true, v => .ok (isNotANumber v)

theorem isNaN_sound (hF : F.Knows K) {v : Value M} {b : Bool} (h : K.isNaN v = .ok b) : isNotANumber (F.val v) = b := by
  unfold Knowledge.isNaN at h
  split at h
  · cases h
  · next r hk =>
    split at h
    · next hr =>
      have hv := hF.val_has (v := .sym r) hr
      have said := fun c => hF.answer (c := c) h
      rw [List.map_cons, List.map_nil] at said
      revert hv said
      generalize F.val (.sym r) = v
      intro hv said
      cases hv with
      | number x => exact said _ rfl
    · next hr =>
      cases h
      cases hs : K.shape r with
      | none => rw [hF.sym hs]; rfl
      | some s =>
        have hv := hF.val_has (v := .sym r) hs
        have hk : (match K.shape r with | some s => s.hasKind | none => true) = true := hk
        rw [hs] at hk
        revert hv
        generalize F.val (.sym r) = v
        intro hv
        cases hv with
        | number x => exact absurd hs hr
        | whole x n _ hx =>
          show M.numIs x M.numNaN = false
          rw [Bool.eq_false_iff]
          intro h
          rw [(M.laws.numIs_iff _ _).1 h, M.laws.numView_nan] at hx
          cases hx
        | any | hidden => cases hk
        | _ => rfl
  · next v _ _ hv hk =>
    cases h
    cases v <;> first
      | rfl
      | exact absurd rfl (hv _)
      | by_real (hF.hides (not_hidden hk))

/-! ## The comparisons of §7.2 -/

theorem numIs_self (x : M.Number) : M.numIs x x = true := (M.laws.numIs_iff x x).2 rfl

theorem numIs_comm (x y : M.Number) : M.numIs x y = M.numIs y x := by
  rw [Bool.eq_iff_iff, M.laws.numIs_iff, M.laws.numIs_iff]; exact eq_comm

theorem numIs_eq {x y : M.Number} (h : M.numIs x y = true) : x = y := M.laws.numView_inj _ _ ((M.laws.numIs_iff x y).1 h)

theorem comparedNumbers_comm (how : Sameness) (x y : M.Number) : comparedNumbers how x y = comparedNumbers how y x := by
  cases how <;> simp only [comparedNumbers, numIs_comm x y, Bool.and_comm (isZero x), Bool.and_comm (!M.numIs x M.numNaN)]

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm

/-- The comparisons of §7.2 say the same of two values in either order. -/
theorem compared_comm (how : Sameness) (v w : Value M) : compared how v w = compared how w v := by
  cases v <;> cases w <;> first
    | rfl
    | (simp only [compared, areOfOneType, Bool.true_and]
       cases how <;> first
        | rfl
        | exact comparedNumbers_comm _ _ _
        | exact beq_comm _ _
        | (show M.strIs _ _ = M.strIs _ _; rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strIs_iff]; exact eq_comm)
        | (show M.bigIs _ _ = M.bigIs _ _; rw [Bool.eq_iff_iff, M.laws.bigIs_iff, M.laws.bigIs_iff]; exact eq_comm)
        | (rename_i b c; cases b <;> cases c <;> rfl))

/-- Two values of one type of the language that are the same (§5.2.8) are so for SameValue, too. -/
theorem compared_value {v w : Value M} (h : areOfOneType v w = true) : compared .value v w = isSame v w := by
  cases v <;> cases w <;> first
    | (cases h; done)
    | rfl

/-- Whether a value is a String, or a Number that is no zero and not *NaN*. -/
def isPlain : Value M → Bool
  | .str _ => true
  | .num x => !isZero x && !M.numIs x M.numNaN
  | _ => false

/-- For such a value all comparisons say the same. -/
theorem compared_plain {how : Sameness} (hh : how ≠ .type) {v w : Value M} (h : isPlain w = true) : compared how v w = compared .value v w := by
  cases w <;> first
    | (cases h; done)
    | (cases v <;> first
        | rfl
        | (cases how <;> first
            | exact absurd rfl hh
            | rfl
            | skip))
  all_goals
    next y x =>
    simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [compared, areOfOneType, comparedNumbers, h.1, h.2, Bool.and_false, Bool.or_false, Bool.true_and, Bool.not_false, Bool.and_true]
    try
      cases hs : M.numIs x y with
      | false => rw [Bool.and_false]
      | true => rw [numIs_eq hs, h.2]; rfl

/-- For *NaN*, which is not strictly equal to anything, and the same as itself otherwise. -/
theorem compared_nan {how : Sameness} {v w : Value M} (ht : areOfOneType v w = true) (h : isNotANumber w = true) :
    compared how v w = match how with | .type => true | .strict => false | _ => isNotANumber v := by
  cases w <;> first
    | (cases h; done)
    | skip
  next y =>
  cases v <;> first
    | (cases ht; done)
    | skip
  next x =>
  have hy : y = M.numNaN := numIs_eq h
  subst hy
  have hz : isZero (M := M) M.numNaN = false := by
    have ⟨_, h₁, h₂⟩ := EcmaEngine.ComparisonCorrect.numView_zero_ne (M := M)
    unfold isZero; rw [h₁, h₂]; rfl
  cases how <;> simp only [compared, areOfOneType, comparedNumbers, isNotANumber, hz, numIs_self, Bool.and_false, Bool.or_false, Bool.true_and, Bool.not_true, Bool.false_and]

/-- A value is the same as itself, but for *NaN*, which is not strictly equal to itself. -/
theorem compared_self (how : Sameness) {v : Value M} (h : areOfOneType v v = true) :
    compared how v v = match how with | .strict => !isNotANumber v | _ => true := by
  cases v <;> first
    | (cases h; done)
    | (cases how <;> first
        | rfl
        | (simp only [compared, areOfOneType, comparedNumbers, numIs_self, isNotANumber, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_self]; done)
        | exact Nat.beq_refl _
        | exact (M.laws.strIs_iff _ _).2 rfl
        | exact (M.laws.bigIs_iff _ _).2 rfl
        | (rename_i b; cases b <;> rfl))

theorem numIs_integers {x y : M.Number} {n m : Int} (hx : M.numView x = .real n) (hy : M.numView y = .real m) : M.numIs x y = decide (n = m) := by
  rw [numIs_of_view hx hy]
  exact decide_eq_decide.2 ⟨fun h => Rat.intCast_inj.1 (NumberView.real.inj h), congrArg fun n : Int => NumberView.real n⟩

theorem numIs_nan {x : M.Number} {n : Int} (hx : M.numView x = .real n) : M.numIs x M.numNaN = false := by rw [numIs_of_view hx M.laws.numView_nan]; rfl

theorem isZero_integer {x : M.Number} {n : Int} (hx : M.numView x = .real n) : isZero x = decide (n = 0) := by
  unfold isZero
  rw [numIs_integers hx (EcmaEngine.ShortcutCorrect.Dates.view_int (n := 0) (by decide)), numIs_of_view hx M.laws.numView_negZero]
  exact Bool.or_false _

/-- Two Numbers that are integers are the same for all comparisons when the integers are. -/
theorem compared_integers {how : Sameness} (hh : how ≠ .type) {x y : M.Number} {n m : Int} (hx : M.numView x = .real n) (hy : M.numView y = .real m) :
    compared how (.num x : Value M) (.num y) = decide (n = m) := by
  have both : (decide (n = m) || decide (n = 0) && decide (m = 0)) = decide (n = m) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; omega
  cases how with
  | type => exact absurd rfl hh
  | value => exact numIs_integers hx hy
  | valueZero => show (M.numIs x y || isZero x && isZero y) = _; rw [numIs_integers hx hy, isZero_integer hx, isZero_integer hy, both]
  | strict =>
    show (!M.numIs x M.numNaN && !M.numIs y M.numNaN && (M.numIs x y || isZero x && isZero y)) = _
    rw [numIs_nan hx, numIs_nan hy, numIs_integers hx hy, isZero_integer hx, isZero_integer hy, both]; rfl

/-- Whether a comparison takes *-0* for 0. -/
def joinsZeros : Sameness → Bool
  | .value => false
  | _ => true

/-- A Number that is an integer, and one that is none, are only the same when both are zeros. -/
theorem compared_other {how : Sameness} (hh : how ≠ .type) {x y : M.Number} {n : Int} (hx : M.numView x = .real n) (hy : wholeOf y = none) :
    compared how (.num x : Value M) (.num y) = (joinsZeros how && isZero y && decide (n = 0)) := by
  have is : M.numIs x y = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [wholeOf_iff.2 (((M.laws.numIs_iff x y).1 h).symm.trans hx)] at hy
    cases hy
  have nan (h : isZero y = true) : M.numIs y M.numNaN = false := by
    rw [Bool.eq_false_iff]
    intro h'
    rw [numIs_eq h'] at h
    have ⟨_, h₁, h₂⟩ := EcmaEngine.ComparisonCorrect.numView_zero_ne (M := M)
    unfold isZero at h
    rw [h₁, h₂] at h; cases h
  cases how with
  | type => exact absurd rfl hh
  | value => exact is
  | valueZero => show (M.numIs x y || isZero x && isZero y) = _; rw [is, isZero_integer hx, Bool.false_or, Bool.and_comm]; rfl
  | strict =>
    show (!M.numIs x M.numNaN && !M.numIs y M.numNaN && (M.numIs x y || isZero x && isZero y)) = (true && isZero y && decide (n = 0))
    rw [numIs_nan hx, is, isZero_integer hx]
    cases h : isZero y with
    | true => rw [nan h]; cases decide (n = 0) <;> rfl
    | false => cases decide (n = 0) <;> cases M.numIs y M.numNaN <;> rfl

/-! ### With unknowns -/

/-- What is known, or what somebody else says where there is neither an answer nor a question. -/
def otherwise {S : Sorts} {α : Type} (x y : Told S α) : Told S α :=
  match x with
  | .error none => y
  | x => x

theorem otherwise_ok {S : Sorts} {α : Type} {x y : Told S α} {a : α} (h : otherwise x y = .ok a) : x = .ok a ∨ y = .ok a := by
  unfold otherwise at h
  split at h
  · exact .inr h
  · exact .inl h

/-- What is said of two integers, when two values are known to be some. -/
def Knowledge.ofIntegers {α : Type} (K : Knowledge M.toSorts) (v w : Value M) (x : Told M.toSorts α) : Told M.toSorts α :=
  match K.limits v, K.limits w with
  | some _, some _ => x
  | _, _ => .error none

theorem ofIntegers_ok {α : Type} (hF : F.Knows K) {v w : Value M} {x : Told M.toSorts α} {a : α} (h : K.ofIntegers v w x = .ok a) :
    x = .ok a ∧ ∃ n m, integerOf (F.val v) = some n ∧ integerOf (F.val w) = some m := by
  unfold Knowledge.ofIntegers at h
  split at h
  · next b c hb hc =>
    obtain ⟨n, hn, _⟩ := limits_sound hF hb
    obtain ⟨m, hm, _⟩ := limits_sound hF hc
    exact ⟨h, n, m, hn, hm⟩
  · cases h

/-- Whether a value is plain, as far as that is known without a question. -/
def Knowledge.isPlain (K : Knowledge M.toSorts) (v : Value M) : Bool := K.isText v || Facts.isPlain v

/-- The answer to the question whether two values are the same. Where all comparisons say the same of them, one question stands for all, and where they surely differ there is none. -/
def Knowledge.askSame (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match K.isPlain v || K.isPlain w, K.areApart v w with
  | true, true => .ok false
  | true, false => K.answer (.same .value) (inOrder v w)
  | false, _ => K.answer (.same how) (inOrder v w)

/-- The same of two Strings, or of two Numbers that need not be integers. -/
def Knowledge.comparedOthers (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match how, areOne v w with
  | .type, _ => .ok true
  | .strict, true => (K.isNaN v).map not
  | .strict, false => match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok false
    | _, _ => K.askSame .strict v w
  | _, true => .ok true
  | how, false => match K.isNaN v, K.isNaN w with
    | .ok true, _ => K.isNaN w
    | _, .ok true => K.isNaN v
    | _, _ => K.askSame how v w

/-- Whether a Number that is an integer is the same as a known one that is none. Only *-0* is taken for 0, and not by SameValue. -/
def Knowledge.comparedToOther (K : Knowledge M.toSorts) (how : Sameness) (v : Value M) : Value M → Told M.toSorts Bool
  | .num y => match K.limits v, wholeOf y with
    | some _, none => match joinsZeros how && isZero y with
      | true => K.isEqual v (.math (.int 0))
      | false => .ok false
    | _, _ => .error none
  | _ => .error none

/-- What an operation of §7.2 says of two values of one type, not both of them known, when that is known. -/
def Knowledge.comparedUnknown (K : Knowledge M.toSorts) (how : Sameness) (v w : Value M) : Told M.toSorts Bool :=
  match how with
  | .type => .ok true
  | how => otherwise (K.ofIntegers v w (K.isEqual v w)) <| otherwise (K.comparedToOther how v w) <| otherwise (K.comparedToOther how w v) <| K.comparedOthers how v w

theorem isPlain_sound (hF : F.Knows K) {v : Value M} (h : K.isPlain v = true) : Facts.isPlain (F.val v) = true := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | exact h
    | skip
  next r =>
  simp only [Knowledge.isPlain, Knowledge.isText, Facts.isPlain, Bool.or_false] at h
  split at h
  · next n hr =>
    have hv := hF.val_has (v := .sym r) hr
    revert hv
    generalize F.val (.sym r) = v
    intro hv
    cases hv; rfl
  · cases h

theorem askSame_sound (hF : F.Knows K) {how : Sameness} (hh : how ≠ .type) {v w : Value M} {b : Bool} (h : K.askSame how v w = .ok b) :
    compared how (F.val v) (F.val w) = b := by
  have asked {how : Sameness} (h : K.answer (.same how) (inOrder v w) = .ok b) : compared how (F.val v) (F.val w) = b := by
    rcases inOrder_or v w with e | e <;> rw [e] at h
    · exact hF.answer h rfl
    · rw [compared_comm]; exact hF.answer h rfl
  have plain (hp : (K.isPlain v || K.isPlain w) = true) : compared how (F.val v) (F.val w) = compared .value (F.val v) (F.val w) := by
    rw [Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · rw [compared_comm, compared_plain hh (isPlain_sound hF hp), compared_comm]
    · exact compared_plain hh (isPlain_sound hF hp)
  unfold Knowledge.askSame at h
  split at h
  · next hp ha => cases h; rw [plain hp]; exact areApart_sound hF ha
  · next hp _ => rw [plain hp]; exact asked h
  · exact asked h

theorem comparedOthers_sound (hF : F.Knows K) {how : Sameness} {v w : Value M} {b : Bool} (ht : areOfOneType (F.val v) (F.val w) = true)
    (h : K.comparedOthers how v w = .ok b) : compared how (F.val v) (F.val w) = b := by
  have ht' : areOfOneType (F.val w) (F.val v) = true := by
    have := compared_comm .type (F.val v) (F.val w)
    simp only [compared, Bool.and_true] at this
    rw [← this]; exact ht
  -- SameValue and SameValueZero
  have other {how : Sameness} (hh : how = .value ∨ how = .valueZero) (hs : areOne v w = false) (h : (match K.isNaN v, K.isNaN w with
      | .ok true, _ => K.isNaN w
      | _, .ok true => K.isNaN v
      | _, _ => K.askSame how v w) = .ok b) : compared how (F.val v) (F.val w) = b := by
    split at h
    · next hn =>
      rw [compared_comm, compared_nan ht' (isNaN_sound hF hn)]
      rcases hh with rfl | rfl <;> exact isNaN_sound hF h
    · next hn _ =>
      rw [compared_nan ht (isNaN_sound hF hn)]
      rcases hh with rfl | rfl <;> exact isNaN_sound hF h
    · exact askSame_sound hF (by rcases hh with rfl | rfl <;> exact nofun) h
  cases hs : areOne v w with
  | true =>
    obtain rfl := areOne_eq hs
    rw [compared_self _ ht]
    cases how <;> simp only [Knowledge.comparedOthers, hs] at h <;> first
      | (cases h; rfl)
      | (cases hc : K.isNaN v with
         | error => rw [hc] at h; cases h
         | ok c => rw [hc] at h; cases h; rw [← isNaN_sound hF hc])
  | false =>
    cases how <;> simp only [Knowledge.comparedOthers, hs] at h
    · cases h; simp only [compared, ht, Bool.and_self]
    · exact other (.inl rfl) hs h
    · exact other (.inr rfl) hs h
    · split at h
      · next hn => cases h; rw [compared_comm, compared_nan ht' (isNaN_sound hF hn)]
      · next hn _ => cases h; rw [compared_nan ht (isNaN_sound hF hn)]
      · exact askSame_sound (how := .strict) hF nofun h

theorem comparedToOther_sound (hF : F.Knows K) {how : Sameness} (hh : how ≠ .type) {v w : Value M} {b : Bool} (ht : areOfOneType (F.val v) (F.val w) = true)
    (h : K.comparedToOther how v w = .ok b) : compared how (F.val v) (F.val w) = b := by
  unfold Knowledge.comparedToOther at h
  split at h
  case h_2 => cases h
  next y =>
  split at h
  case h_2 => cases h
  next p hl hy =>
  obtain ⟨l, m⟩ := p
  obtain ⟨n, hn, _⟩ := limits_sound hF hl
  rcases integerOf_cases hn with e | ⟨x, e, hx⟩
  · rw [e] at ht; cases ht
  rw [e]
  rw [show F.val (.num y) = .num y from rfl, compared_other hh hx hy]
  split at h
  · next hz => rw [hz, Bool.true_and]; exact isEqual_sound hF hn (m := 0) rfl h
  · next hz => cases h; rw [hz]; rfl

theorem comparedUnknown_sound (hF : F.Knows K) {how : Sameness} {v w : Value M} {b : Bool} (ht : areOfOneType (F.val v) (F.val w) = true)
    (h : K.comparedUnknown how v w = .ok b) : compared how (F.val v) (F.val w) = b := by
  have ht' : areOfOneType (F.val w) (F.val v) = true := by
    have := compared_comm .type (F.val v) (F.val w)
    simp only [compared, Bool.and_true] at this
    rw [← this]; exact ht
  have others {how : Sameness} (hh : how ≠ .type) (h : otherwise (K.ofIntegers v w (K.isEqual v w)) (otherwise (K.comparedToOther how v w) (otherwise (K.comparedToOther how w v)
      (K.comparedOthers how v w))) = .ok b) : compared how (F.val v) (F.val w) = b := by
    rcases otherwise_ok h with h | h
    · obtain ⟨h, n, m, hn, hm⟩ := ofIntegers_ok hF h
      rw [← isEqual_sound hF hn hm h]
      rcases integerOf_cases hn with e | ⟨x, e, hx⟩ <;> rw [e] at ht ⊢
      · cases ht
      · rcases integerOf_cases hm with e' | ⟨y, e', hy⟩ <;> rw [e'] at ht ⊢
        · cases ht
        · exact compared_integers hh hx hy
    rcases otherwise_ok h with h | h
    · exact comparedToOther_sound hF hh ht h
    rcases otherwise_ok h with h | h
    · rw [compared_comm]; exact comparedToOther_sound hF hh ht' h
    · exact comparedOthers_sound hF ht h
  cases how with
  | type => cases h; simp only [compared, ht, Bool.and_self]
  | _ => exact others nofun h

/-! ## Whether a value is another one (§5.2.8) -/

/-- Whether a value is another one, when that is known. Of two Numbers or two Strings SameValue says it, and of two mathematical values whether they are equal. -/
def Knowledge.isIt (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.same v w with
  | some b => .ok b
  | none => match K.isNumber v && K.isNumber w || K.isText v && K.isText w, K.isQuantity v && K.isQuantity w with
    | true, _ => K.comparedUnknown .value v w
    | false, true => K.coincide v w
    | false, false => .error none

theorem isIt_sound (hF : F.Knows K) {v w : Value M} {b : Bool} (h : K.isIt v w = .ok b) : isSame (F.val v) (F.val w) = b := by
  unfold Knowledge.isIt at h
  split at h
  · next hs => cases h; exact Knowledge.same_sound hF hs
  split at h
  · next ht =>
    have ht : areOfOneType (F.val v) (F.val w) = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ht
      rcases ht with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · obtain ⟨x, hx⟩ := isNumber_sound hF hv
        obtain ⟨y, hy⟩ := isNumber_sound hF hw
        rw [hx, hy]; rfl
      · obtain ⟨s, hs⟩ := isText_sound hF hv
        obtain ⟨t, ht⟩ := isText_sound hF hw
        rw [hs, ht]; rfl
    rw [← compared_value ht]; exact comparedUnknown_sound hF ht h
  · next hq =>
    rw [Bool.and_eq_true] at hq
    obtain ⟨a, ha⟩ := isQuantity_sound hF hq.1
    obtain ⟨b, hb⟩ := isQuantity_sound hF hq.2
    rw [ha, hb]; exact coincide_sound hF ha hb h
  · cases h

/-- Whether a value is one of some, when that is known. -/
def Knowledge.isOneOf (K : Knowledge M.toSorts) (v : Value M) : List (Value M) → Told M.toSorts Bool
  | [] => .ok false
  | w :: ws => match K.isIt v w with
    | .ok true => .ok true
    | .ok false => K.isOneOf v ws
    | .error e => .error e

theorem isOneOf_sound (hF : F.Knows K) {v : Value M} : ∀ {ws : List (Value M)} {b : Bool}, K.isOneOf v ws = .ok b → isAmong (F.val v) (ws.map F.val) = b
  | [], _, h => by cases h; rfl
  | w :: ws, b, h => by
    unfold Knowledge.isOneOf at h
    split at h
    · next hs => cases h; simp only [List.map_cons, isAmong, isIt_sound hF hs]
    · next hs => simp only [List.map_cons, isAmong, isIt_sound hF hs]; exact isOneOf_sound hF h
    · cases h

/-! ## Names -/

/-- Whether a String, known or not, is one of some property keys. -/
def Knowledge.isKey (K : Knowledge M.toSorts) (v : Value M) : List (Key M.toSorts) → Told M.toSorts Bool
  | [] => .ok false
  | .str s :: ks => match K.comparedUnknown .value v (.str s) with
    | .ok true => .ok true
    | .ok false => K.isKey v ks
    | .error q => .error q
  | .sym _ :: ks => K.isKey v ks

theorem isKey_sound (hF : F.Knows K) {v : Value M} {s : M.Str} (hv : F.val v = .str s) : ∀ {ks : List (Key M.toSorts)} {b : Bool}, K.isKey v ks = .ok b →
    (ks.map F.key).any (M.keyIs (.str s)) = b
  | [], _, h => by cases h; rfl
  | .sym r :: ks, b, h => by rw [List.map_cons, List.any_cons]; exact isKey_sound hF hv (ks := ks) h
  | .str t :: ks, b, h => by
    have same {b : Bool} (h : K.comparedUnknown .value v (.str t) = .ok b) : M.keyIs (.str s) (.str t) = b := by
      have := comparedUnknown_sound hF (v := v) (w := .str t) (by rw [hv]; rfl) h
      rw [hv] at this; exact this
    rw [List.map_cons, List.any_cons]
    show (M.keyIs (.str s) (.str t) || _) = b
    unfold Knowledge.isKey at h
    split at h
    · next hs => cases h; rw [same hs]; rfl
    · next hs => rw [same hs, Bool.false_or]; exact isKey_sound hF hv h
    · cases h

/-! ## The order of Numbers -/

/-- Whether a Number that is an integer is less than a known one, which can be an infinity or have a fraction. -/
def Knowledge.isLessThanNumber (K : Knowledge M.toSorts) (v : Value M) : Value M → Told M.toSorts Bool
  | .num y => match K.limits v, M.numView y with
    | none, _ => .error none
    | some _, .nan | some _, .negInf => .ok false
    | some _, .posInf => .ok true
    | some _, .negZero => K.isLessThan v 0
    | some _, .real q => K.isLessThan v q.ceil
  | _ => .error none

/-- Whether it is greater. -/
def Knowledge.isMoreThanNumber (K : Knowledge M.toSorts) (v : Value M) : Value M → Told M.toSorts Bool
  | .num y => match K.limits v, M.numView y with
    | none, _ => .error none
    | some _, .nan | some _, .posInf => .ok false
    | some _, .negInf => .ok true
    | some _, .negZero => (K.isLessThan v 1).map not
    | some _, .real q => (K.isLessThan v (q.floor + 1)).map not
  | _ => .error none

/-- Whether a Number is less than another one, when that is known. It is not when one of them is *NaN*. -/
def Knowledge.isLess (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  otherwise (K.isLessThanNumber v w) <| otherwise (K.isMoreThanNumber w v) <| otherwise (K.ofIntegers v w (K.isBefore v w)) <| match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok false
    | _, _ => K.answer .less [v, w]

/-- "`v` < `w`" and the like (§5.2.6) of two Numbers, not both of them known, when that is known. -/
def Knowledge.isOrdered (K : Knowledge M.toSorts) (op : Notation.Compare) (v w : Value M) : Told M.toSorts Bool :=
  match op with
  | .lt => K.isLess v w
  | .gt => K.isLess w v
  | .le => atMost v w
  | .ge => atMost w v
  | .eq | .ne => .error none
where
  /-- "`v` ≤ `w`" -/
  atMost (v w : Value M) : Told M.toSorts Bool := match K.isNaN v, K.isNaN w with
    | .ok true, _ | _, .ok true => .ok false
    | .error e, _ | _, .error e => .error e
    | .ok false, .ok false => (K.isLess w v).map not

theorem numLt_nan {x y : M.Number} (h : M.numIs x M.numNaN = true ∨ M.numIs y M.numNaN = true) : M.numLt x y = false := by
  rw [Bool.eq_false_iff]
  intro hl
  have hl := (M.laws.numLt_iff x y).1 hl
  rcases h with h | h
  · rw [numIs_eq h, M.laws.numView_nan] at hl; exact hl
  · rw [numIs_eq h, M.laws.numView_nan] at hl; revert hl; cases M.numView x <;> exact id

theorem isLessThanNumber_sound (hF : F.Knows K) {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : K.isLessThanNumber v w = .ok b) :
    M.numLt x y = b := by
  unfold Knowledge.isLessThanNumber at h
  split at h
  case h_2 => cases h
  next y' =>
  cases hw
  cases hl : K.limits v with
  | none => rw [hl] at h; cases h
  | some p =>
    obtain ⟨l, m⟩ := p
    obtain ⟨n, hn, _⟩ := limits_sound hF hl
    rw [hl] at h
    have hx : M.numView x = .real n := by rw [hv] at hn; exact wholeOf_iff.1 hn
    generalize hy : M.numView y = u at h
    refine numLt_of_view hx hy ?_
    cases u with
    | nan => cases h; exact ⟨nofun, nofun⟩
    | negInf => cases h; exact ⟨nofun, nofun⟩
    | posInf => cases h; exact ⟨fun _ => rfl, fun _ => trivial⟩
    | negZero =>
      rw [← isLessThan_sound hF hn h, decide_eq_true_eq]
      show (n : Rat) < 0 ↔ _
      rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]
    | real q =>
      rw [← isLessThan_sound hF hn h, decide_eq_true_eq]
      show (n : Rat) < q ↔ _
      rw [Rat.lt_ceil_iff]

theorem isMoreThanNumber_sound (hF : F.Knows K) {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : K.isMoreThanNumber v w = .ok b) :
    M.numLt y x = b := by
  unfold Knowledge.isMoreThanNumber at h
  split at h
  case h_2 => cases h
  next y' =>
  cases hw
  cases hl : K.limits v with
  | none => rw [hl] at h; cases h
  | some p =>
    obtain ⟨l, m⟩ := p
    obtain ⟨n, hn, _⟩ := limits_sound hF hl
    rw [hl] at h
    have hx : M.numView x = .real n := by rw [hv] at hn; exact wholeOf_iff.1 hn
    generalize hy : M.numView y = u at h
    refine numLt_of_view hy hx ?_
    cases u with
    | nan => cases h; exact ⟨nofun, nofun⟩
    | posInf => cases h; exact ⟨nofun, nofun⟩
    | negInf => cases h; exact ⟨fun _ => rfl, fun _ => nofun⟩
    | negZero =>
      obtain ⟨c, hc, rfl⟩ := map_ok h
      rw [← isLessThan_sound hF hn hc, ← decide_not, decide_eq_true_eq]
      show (0 : Rat) < (n : Rat) ↔ _
      rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]; omega
    | real q =>
      obtain ⟨c, hc, rfl⟩ := map_ok h
      rw [← isLessThan_sound hF hn hc, ← decide_not, decide_eq_true_eq]
      show q < (n : Rat) ↔ _
      rw [← Rat.floor_lt_iff]; omega

theorem isLess_sound (hF : F.Knows K) {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : K.isLess v w = .ok b) : M.numLt x y = b := by
  have nan {v : Value M} {x : M.Number} {b : Bool} (e : F.val v = .num x) (h : K.isNaN v = .ok b) : M.numIs x M.numNaN = b := by
    have := isNaN_sound hF h; rw [e] at this; exact this
  rcases otherwise_ok h with h | h
  · exact isLessThanNumber_sound hF hv hw h
  rcases otherwise_ok h with h | h
  · exact isMoreThanNumber_sound hF hw hv h
  rcases otherwise_ok h with h | h
  · obtain ⟨h, n, m, hn, hm⟩ := ofIntegers_ok hF h
    rw [← isBefore_sound hF hn hm (by rw [hv, hw]; exact .numbers _ _) h]
    rw [hv] at hn; rw [hw] at hm
    exact Val.bool.inj (Option.some.inj (less_value hn hm (.numbers _ _)))
  · split at h
    · next hn => cases h; exact numLt_nan (.inl (nan hv hn))
    · next hn _ => cases h; exact numLt_nan (.inr (nan hw hn))
    · exact hF.answer h (by rw [List.map_cons, List.map_cons, hv, hw]; rfl)

theorem isOrdered_sound (hF : F.Knows K) {op : Notation.Compare} {v w : Value M} {x y : M.Number} (hv : F.val v = .num x) (hw : F.val w = .num y) {b : Bool}
    (h : K.isOrdered op v w = .ok b) : compareValues op (F.val v) (F.val w) = .ok b := by
  rw [hv, hw]
  have nan {v : Value M} {x : M.Number} {b : Bool} (e : F.val v = .num x) (h : K.isNaN v = .ok b) : M.numIs x M.numNaN = b := by
    have := isNaN_sound hF h; rw [e] at this; exact this
  have atMost {v w : Value M} {x y : M.Number} {b : Bool} (hv : F.val v = .num x) (hw : F.val w = .num y) (h : Knowledge.isOrdered.atMost K v w = .ok b) :
      (!(M.numIs x M.numNaN || M.numIs y M.numNaN) && !M.numLt y x) = b := by
    unfold Knowledge.isOrdered.atMost at h
    split at h
    · next hn => cases h; rw [nan hv hn]; rfl
    · next hn _ => cases h; rw [nan hw hn, Bool.or_true]; rfl
    · cases h
    · cases h
    · next h₁ h₂ =>
      obtain ⟨c, hc, rfl⟩ := map_ok h
      rw [nan hv h₁, nan hw h₂, isLess_sound hF hw hv hc]; rfl
  cases op with
  | lt => exact congrArg Except.ok (isLess_sound hF hv hw h)
  | gt => exact congrArg Except.ok (isLess_sound hF hw hv h)
  | le => exact congrArg Except.ok (atMost hv hw h)
  | ge =>
    have := atMost hw hv h
    rw [Bool.or_comm] at this
    exact congrArg Except.ok this
  | eq | ne => cases h

end Facts
