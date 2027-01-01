import EcmaEngine.Binary64.Decimal
import Facts.Calculating

/-!
# What the functions of Math return

`Math.floor` and its like (§21.3.2) take a Number apart by cases before they calculate: not finite, a zero, between 0 and 1, an integer. Here is what they return for every Number, in
every model, with every host, and for every program that has these steps of ES2026 (spec 025 FR5).
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.Binary64 (abs_cases hasSignificand_iff ofUnits_eq_two_pow finite_lt)
open EcmaEngine.ShortcutCorrect.Dates (test_or test_and test_not eval_var evalArgs_one evalArgs_two eval_prim)
open EcmaEngine.ShortcutCorrect.Numbers
open EcmaEngine.ShortcutCorrect.Properties (test_isA)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-! ## Each finite Number has its value -/

/-- The Number value for a number that is the value of a Number is that Number. -/
theorem finite_value {q : Rat} (h : IsFinite q) : NumberValueFor q (.real q) := by
  have ne : q ≠ 2 ^ 1024 ∧ q ≠ -2 ^ 1024 := by
    rcases h with rfl | ⟨m, hm⟩
    · decide +kernel
    · obtain ⟨_, neg, e, hc, rfl⟩ := hasSignificand_iff.1 hm
      exact ofUnits_eq_two_pow (finite_lt hc)
  refine ⟨q, ⟨.inl h, fun r _ => ?_, fun r _ hr e => absurd ?_ hr⟩, ?_⟩
  · have := abs_cases (q - q); have := abs_cases (q - r); grind
  · have := abs_cases (q - q); have := abs_cases (q - r); grind
  · rw [ite_eq_right ne.1, ite_eq_right ne.2, ite_eq_right (by rintro ⟨rfl, h⟩; exact absurd h (by decide))]

theorem view_finite {m : Math} {q : Rat} (hm : m.rat? = some q) (h : IsFinite q) : M.numView (M.numOf m) = .real q :=
  Binary64.numberValueFor_unique (M.laws.numView_of m q hm) (finite_value h)

theorem half_finite : IsFinite (1 / 2) ∧ IsFinite (-1 / 2) :=
  ⟨.inr ⟨2 ^ 52, false, -53, by decide +kernel, .inl (by decide)⟩, .inr ⟨2 ^ 52, true, -53, by decide +kernel, .inl (by decide)⟩⟩

/-! ## What is asked -/

section
variable {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView}

/-- "_x_ is an integral Number" -/
def isWhole : NumberView → Bool
  | .real q => Nat.beq q.den 1
  | .negZero => true
  | _ => false

theorem test_isWhole (hi : local? L i = .num x) (hx : M.numView x = v) : test E L (.isA (.var i) (.kind .integralNumber)) σ = .ok (isWhole v) σ := by
  refine test_isA (eval_var hi nofun) ?_
  show (Prim.intOfNum x).isSome = _
  unfold Prim.intOfNum
  rw [M.laws.numMath_eq, hx]
  cases v with
  | real q =>
    show (match some (Math.ofRat q) with | some (.int n) => some n | _ => none).isSome = Nat.beq q.den 1
    by_cases h : q.den = 1
    · rw [show Math.ofRat q = .int q.num from dite_eq_left h, h]; rfl
    · rw [show Math.ofRat q = .frac q h from dite_eq_right h]
      show false = _
      symm; rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
  | _ => rfl

/-- "_x_ < _c_" and the like, where the text has the value of _c_ -/
theorem test_literal {n : Int} {d : Nat} {c q : Rat} (hi : local? L i = .num x) (hx : M.numView x = .real q) (hc : M.numView (M.numOf (Prim.ratio n d)) = .real c) :
    test E L (.compare .lt (.var i) (.lit (.number (.rational n d)))) σ = .ok (decide (q < c)) σ ∧
    test E L (.compare .gt (.var i) (.lit (.number (.rational n d)))) σ = .ok (decide (c < q)) σ ∧
    test E L (.compare .ge (.var i) (.lit (.number (.rational n d)))) σ = .ok (decide (c ≤ q)) σ := by
  have hl : eval E L (.lit (.number (.rational n d))) σ = .ok (.num (M.numOf (Prim.ratio n d))) σ := rfl
  have less {x y : M.Number} {p q : Rat} (hx : M.numView x = .real p) (hy : M.numView y = .real q) : M.numLt x y = decide (p < q) :=
    numLt_of_view hx hy (by rw [decide_eq_true_eq]; exact Iff.rfl)
  have nan {y : M.Number} {q : Rat} (hy : M.numView y = .real q) : M.numIs y M.numNaN = false := by
    rw [numIs_of_view hy M.laws.numView_nan]; exact decide_eq_false nofun
  refine ⟨test_order .lt (eval_var hi nofun) hl (congrArg Except.ok (less hx hc)), test_order .gt (eval_var hi nofun) hl (congrArg Except.ok (less hc hx)),
    test_order .ge (eval_var hi nofun) hl (congrArg Except.ok ?_)⟩
  rw [nan hx, nan hc, less hx hc, Bool.or_self, Bool.not_false, Bool.true_and, ← decide_not]
  exact decide_eq_decide.2 Rat.not_lt

/-- "_x_ < *-0*𝔽" -/
theorem test_minus {q : Rat} (hi : local? L i = .num x) (hx : M.numView x = .real q) : test E L (.compare .lt (.var i) (.lit (.number .negativeZero))) σ = .ok (decide (q < 0)) σ :=
  test_below hi hx

/-- "the … integral Number …" that is close to a Number -/
theorem eval_integral {how : Name} {q : Rat} {n : Int} (hi : local? L i = .num x) (hx : M.numView x = .real q)
    (hn : ∀ x : M.Number, (M.numMath x).bind Math.rat? = some q → Prim.integral E [.enum how, .num x] σ = .ok (.num (M.numOf (.int n))) σ) :
    eval E L (.asCompletion (.prim .integral [.lit (.enum how), .var i])) σ = .ok (.normal (.num (M.numOf (.int n)))) σ := by
  refine eval_completed ?_
  rw [eval_prim (evalArgs_two (v := .enum how) rfl (eval_var hi nofun))]
  exact hn x (by rw [M.laws.numMath_eq, hx]; exact Math.rat?_ofRat q)

/-- "the Number value for the square root of ℝ(_x_)" -/
theorem eval_root {q : Rat} (hi : local? L i = .num x) (hx : M.numView x = .real q) (pos : 0 ≤ q) :
    eval E L (.prim .toNumber [.prim .realFunction [.lit (.enum n%"square root"), .prim .toMath [.var i]]]) σ = .ok (.num (M.numSqrt x)) σ := by
  have number : M.numOf (Math.ofRat q) = x := eq_of_view (view_finite (Math.rat?_ofRat q) (M.laws.numView_finite x q hx)) hx
  have math : eval E L (.prim .toMath [.var i]) σ = .ok (.math (Math.ofRat q)) σ := eval_math (eval_var hi nofun) (by rw [M.laws.numMath_eq, hx])
  have inner : eval E L (.prim .realFunction [.lit (.enum n%"square root"), .prim .toMath [.var i]]) σ = .ok (.real (.apply n%"square root" (.rational q))) σ := by
    rw [eval_prim (evalArgs_two (v := .enum n%"square root") rfl math)]
    show (match ((Math.ofRat q).rat?.map RealTerm.rational) with | some x => Prim.pure (.real (.apply _ x)) σ | none => Prim.badArgs σ) = _
    rw [Math.rat?_ofRat]; rfl
  rw [eval_prim (evalArgs_one inner rfl)]
  show (match Nat.beq n%"square root" n%"square root", decide (0 ≤ q) with | true, true => Prim.pure (.num (M.numSqrt (M.numOf (Math.ofRat q)))) σ | _, _ => Prim.badArgs σ) = _
  rw [number, decide_eq_true pos]; rfl

end

/-! ## The integers that are close -/

theorem floor_is {q : Rat} {n : Int} (h₁ : (n : Rat) ≤ q) (h₂ : q < ((n + 1 : Int) : Rat)) : q.floor = n := by
  have := Rat.le_floor_iff.2 h₁
  have := Rat.floor_lt_iff.2 h₂
  omega

theorem tdiv_eq (q : Rat) : Int.tdiv q.num q.den = truncated q := by
  unfold truncated
  split
  · next h =>
    have neg : ¬0 ≤ q.num := by rw [Rat.num_nonneg]; exact Rat.not_le.2 h
    rw [Rat.floor_def, Rat.neg_num, Rat.neg_den, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  · next h =>
    have pos : 0 ≤ q.num := Rat.num_nonneg.2 (Rat.not_lt.1 h)
    rw [Rat.floor_def, Int.tdiv_eq_ediv_of_nonneg pos]

theorem whole_eq {q : Rat} (h : q.den = 1) : (q.num : Rat) = q := Rat.ext rfl h.symm

/-- An integer is close to itself. -/
theorem of_whole (how : Rounding) {q : Rat} (h : q.den = 1) : how.of q = q.num := by
  have e := whole_eq h
  generalize q.num = n at e
  subst e
  have half : (0 : Rat) < mkRat 1 2 ∧ mkRat 1 2 < ((1 : Int) : Rat) := by decide
  cases how with
  | ceil => exact Rat.ceil_intCast n
  | floor => exact Rat.floor_intCast n
  | round => exact floor_is (q := (n : Rat) + mkRat 1 2) (by grind) (by rw [Rat.intCast_add]; grind)
  | trunc =>
    show truncated _ = _
    unfold truncated
    split
    · rw [← Rat.intCast_neg, Rat.floor_intCast, Int.neg_neg]
    · rw [Rat.floor_intCast]

/-- A Number that is an integer already, or none that is finite, stays what it is. -/
theorem rounded_same (how : Rounding) {x : M.Number} {v : NumberView} (hx : M.numView x = v) (h : (!isReal v || isWhole v) = true) : roundedOf how x = x := by
  unfold roundedOf
  rw [hx]
  cases v with
  | real q =>
    have den : q.den = 1 := by simpa [isReal, isWhole] using h
    have e := whole_eq den
    simp only [of_whole how den]
    have same : M.numOf (.int q.num) = x := eq_of_view (view_finite (m := .int q.num) (q := q) (by rw [Math.rat?_int, e]) (M.laws.numView_finite x q hx)) hx
    split
    · next hz =>
      have := hz.2
      rw [← e, hz.1] at this; exact absurd this (by decide)
    · exact same
  | _ => rfl

theorem rounded_real (how : Rounding) {x : M.Number} {q : Rat} (hx : M.numView x = .real q) :
    roundedOf how x = if how.of q = 0 ∧ q < 0 then M.numNegZero else M.numOf (.int (how.of q)) := by
  unfold roundedOf; rw [hx]

/-! ## The functions -/

section
variable (has : HasSteps P) (this new : Value M)
include has

/-- Math.floor (§21.3.2.16) -/
theorem floor_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.floor%" [this, new, .num x] fun v σ' => v = .normal (.num (roundedOf .floor x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.floor%") (by decide)
  refine ⟨_, has.others n%"%Math.floor%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isZero rfl hx)) (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [rounded_same .floor hx (by cases v <;> simp_all [isReal, isWhole, NumberView.isZero])]
  obtain ⟨q, rfl⟩ : ∃ q, v = .real q := by cases v <;> simp_all [isReal, NumberView.isZero]
  have one : M.numView (M.numOf (Prim.ratio 1 1)) = .real 1 := Dates.view_int (n := 1) (by decide)
  have zero : M.numView (M.numOf (Prim.ratio 0 1)) = .real 0 := view_zero
  refine .branch (at_ 4) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_literal rfl hx one).1 (fun _ => (test_literal rfl hx zero).2.1) fun _ => rfl)
    (fun h => .ret (at_ 5) (v := .normal (.num (M.numOf (.int 0)))) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₁ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [rounded_real .floor hx, show Rounding.floor.of q = 0 from floor_is (Rat.le_of_lt h.2) h.1, ite_eq_right (by grind)]
  refine .branch (at_ 6) (fun E _ => test_isWhole rfl hx) (fun h => .ret (at_ 7) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩)
    fun h₂ => .ret (at_ 8) (v := .normal (.num (M.numOf (.int q.floor)))) (fun E _ => eval_integral rfl hx fun x h => ?_) ⟨?_, rfl⟩
  · rw [rounded_same .floor hx (by rw [h, Bool.or_true])]
  · unfold Prim.integral; simp only [h]; rfl
  · rw [rounded_real .floor hx, ite_eq_right fun ⟨a, b⟩ => by have := Rat.floor_lt_iff.2 (show q < ((0 : Int) : Rat) from b); rw [show q.floor = 0 from a] at this; omega]; rfl

/-- Math.ceil (§21.3.2.10) -/
theorem ceil_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.ceil%" [this, new, .num x] fun v σ' => v = .normal (.num (roundedOf .ceil x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.ceil%") (by decide)
  refine ⟨_, has.others n%"%Math.ceil%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isZero rfl hx)) (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [rounded_same .ceil hx (by cases v <;> simp_all [isReal, isWhole, NumberView.isZero])]
  obtain ⟨q, rfl⟩ : ∃ q, v = .real q := by cases v <;> simp_all [isReal, NumberView.isZero]
  have minusOne : M.numView (M.numOf (Prim.ratio (-1) 1)) = .real (-1) := Dates.view_int (n := -1) (by decide)
  refine .branch (at_ 4) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_minus rfl hx) (fun _ => (test_literal rfl hx minusOne).2.1) fun _ => rfl)
    (fun h => .ret (at_ 5) (v := .normal (.num M.numNegZero)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₁ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have a : q.ceil ≤ 0 := Rat.ceil_le_iff.2 (Rat.le_of_lt h.1)
    have b : -1 < q.ceil := Rat.lt_ceil_iff.2 h.2
    rw [rounded_real .ceil hx, ite_eq_left ⟨show q.ceil = 0 by omega, h.1⟩]
  refine .branch (at_ 6) (fun E _ => test_isWhole rfl hx) (fun h => .ret (at_ 7) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩)
    fun h₂ => .ret (at_ 8) (v := .normal (.num (M.numOf (.int q.ceil)))) (fun E _ => eval_integral rfl hx fun x h => ?_) ⟨?_, rfl⟩
  · rw [rounded_same .ceil hx (by rw [h, Bool.or_true])]
  · unfold Prim.integral; simp only [h]; rfl
  · have no : ¬(Rounding.ceil.of q = 0 ∧ q < 0) := fun ⟨a, b⟩ => by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₁
      have := Rat.ceil_le_iff.2 (show q ≤ ((-1 : Int) : Rat) from Rat.not_lt.1 (h₁.resolve_left fun h => h b))
      rw [show q.ceil = 0 from a] at this; omega
    rw [rounded_real .ceil hx, ite_eq_right no]; rfl

/-- Math.trunc (§21.3.2.35) -/
theorem trunc_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.trunc%" [this, new, .num x] fun v σ' => v = .normal (.num (roundedOf .trunc x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.trunc%") (by decide)
  refine ⟨_, has.others n%"%Math.trunc%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isZero rfl hx)) (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [rounded_same .trunc hx (by cases v <;> simp_all [isReal, isWhole, NumberView.isZero])]
  obtain ⟨q, rfl⟩ : ∃ q, v = .real q := by cases v <;> simp_all [isReal, NumberView.isZero]
  have one : M.numView (M.numOf (Prim.ratio 1 1)) = .real 1 := Dates.view_int (n := 1) (by decide)
  have zero : M.numView (M.numOf (Prim.ratio 0 1)) = .real 0 := view_zero
  have minusOne : M.numView (M.numOf (Prim.ratio (-1) 1)) = .real (-1) := Dates.view_int (n := -1) (by decide)
  have above (h : ¬q < 0) : Rounding.trunc.of q = q.floor := ite_eq_right h
  have below (h : q < 0) : Rounding.trunc.of q = -(-q).floor := ite_eq_left h
  refine .branch (at_ 4) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_literal rfl hx one).1 (fun _ => (test_literal rfl hx zero).2.1) fun _ => rfl)
    (fun h => .ret (at_ 5) (v := .normal (.num (M.numOf (.int 0)))) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₁ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have pos : ¬q < 0 := by grind
    rw [rounded_real .trunc hx, above pos, show q.floor = 0 from floor_is (Rat.le_of_lt h.2) h.1, ite_eq_right (by grind)]
  refine .branch (at_ 6) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_minus rfl hx) (fun _ => (test_literal rfl hx minusOne).2.1) fun _ => rfl)
    (fun h => .ret (at_ 7) (v := .normal (.num M.numNegZero)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₂ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have none : (-q).floor = 0 := floor_is (by show (0 : Rat) ≤ -q; grind) (by show -q < (1 : Rat); grind)
    rw [rounded_real .trunc hx, below h.1, none, ite_eq_left ⟨rfl, h.1⟩]
  refine .ret (at_ 8) (v := .normal (.num (M.numOf (.int (truncated q))))) (fun E _ => eval_integral rfl hx fun x h => ?_) ⟨?_, rfl⟩
  · unfold Prim.integral; simp only [h]; rw [← tdiv_eq]; rfl
  · have no : ¬(Rounding.trunc.of q = 0 ∧ q < 0) := fun ⟨a, b⟩ => by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₂
      have far := h₂.resolve_left fun h => h b
      have := Rat.le_floor_iff.2 (show ((1 : Int) : Rat) ≤ -q by show (1 : Rat) ≤ -q; grind)
      rw [below b] at a; omega
    rw [rounded_real .trunc hx, ite_eq_right no]; rfl

/-- Math.round (§21.3.2.28) -/
theorem round_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.round%" [this, new, .num x] fun v σ' => v = .normal (.num (roundedOf .round x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.round%") (by decide)
  refine ⟨_, has.others n%"%Math.round%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isWhole rfl hx)) (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [rounded_same .round hx h]
  obtain ⟨q, rfl⟩ : ∃ q, v = .real q := by cases v <;> simp_all [isReal, isWhole]
  have zero : M.numView (M.numOf (Prim.ratio 0 1)) = .real 0 := view_zero
  have half : M.numView (M.numOf (Prim.ratio 5 10)) = .real (1 / 2) := view_finite (m := Prim.ratio 5 10) (by decide +kernel) half_finite.1
  have minusHalf : M.numView (M.numOf (Prim.ratio (-5) 10)) = .real (-1 / 2) := view_finite (m := Prim.ratio (-5) 10) (by decide +kernel) half_finite.2
  have is : mkRat 1 2 = 1 / 2 := by decide +kernel
  refine .branch (at_ 4) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_literal rfl hx half).1 (fun _ => (test_literal rfl hx zero).2.1) fun _ => rfl)
    (fun h => .ret (at_ 5) (v := .normal (.num (M.numOf (.int 0)))) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₁ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have none : Rounding.round.of q = 0 := floor_is (by show (0 : Rat) ≤ q + mkRat 1 2; grind) (by show q + mkRat 1 2 < (1 : Rat); grind)
    rw [rounded_real .round hx, none, ite_eq_right (by grind)]
  refine .branch (at_ 6) (fun E _ => test_and (σ₁ := σ₁) (σ₂ := σ₁) (test_minus rfl hx) (fun _ => (test_literal rfl hx minusHalf).2.2) fun _ => rfl)
    (fun h => .ret (at_ 7) (v := .normal (.num M.numNegZero)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₂ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have none : Rounding.round.of q = 0 := floor_is (by show (0 : Rat) ≤ q + mkRat 1 2; grind) (by show q + mkRat 1 2 < (1 : Rat); grind)
    rw [rounded_real .round hx, none, ite_eq_left ⟨rfl, h.1⟩]
  refine .ret (at_ 8) (v := .normal (.num (M.numOf (.int (q + mkRat 1 2).floor)))) (fun E _ => eval_integral rfl hx fun x h => ?_) ⟨?_, rfl⟩
  · unfold Prim.integral; simp only [h]; rfl
  · have no : ¬(Rounding.round.of q = 0 ∧ q < 0) := fun ⟨a, b⟩ => by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h₂
      have far := h₂.resolve_left fun h => h b
      have := Rat.floor_lt_iff.2 (show q + mkRat 1 2 < ((0 : Int) : Rat) by show q + mkRat 1 2 < (0 : Rat); grind)
      rw [show (q + mkRat 1 2).floor = 0 from a] at this; omega
    rw [rounded_real .round hx, ite_eq_right no]; rfl

/-- Math.abs (§21.3.2.1) -/
theorem abs_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.abs%" [this, new, .num x] fun v σ' => v = .normal (.num (magnitudeOf x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.abs%") (by decide)
  refine ⟨_, has.others n%"%Math.abs%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  have inf := M.laws.numView_of_inf
  have nx : M.numView (M.numNeg x) = v.neg := by rw [M.laws.numView_neg, hx]
  have value {y : M.Number} (h : (match v.isNeg with | true => M.numNeg x | false => x) = y) : (.normal (.num y) : Value M) = .normal (.num (magnitudeOf x)) := by
    unfold magnitudeOf; rw [hx]
    exact (congrArg (fun y => (.normal (.num y) : Value M)) h).symm
  refine .branch (at_ 2) (fun E _ => test_num rfl rfl hx M.laws.numView_nan) (fun h => .ret (at_ 3) (v := .normal (.num M.numNaN)) (fun E _ => rfl) ⟨value ?_, rfl⟩) fun h₀ => ?_
  · obtain rfl := of_decide_eq_true h; exact eq_of_view hx M.laws.numView_nan
  refine .branch (at_ 4) (fun E _ => test_num rfl rfl hx M.laws.numView_negZero) (fun h => .ret (at_ 5) (v := .normal (.num (M.numOf (.int 0)))) (fun E _ => rfl) ⟨value ?_, rfl⟩) fun h₁ => ?_
  · obtain rfl := of_decide_eq_true h; exact eq_of_view nx view_zero
  refine .branch (at_ 6) (fun E _ => test_num rfl rfl hx inf.2) (fun h => .ret (at_ 7) (v := .normal (.num (M.numOf .posInf))) (fun E _ => rfl) ⟨value ?_, rfl⟩) fun h₂ => ?_
  · obtain rfl := of_decide_eq_true h; exact eq_of_view nx inf.1
  refine .branch (at_ 8) (fun E _ => test_below rfl hx) (fun h => .ret (at_ 9) (v := .normal (.num (M.numNeg x))) (fun E _ => rfl) ⟨value ?_, rfl⟩)
    fun h => .ret (at_ 10) (v := .normal (.num x)) (fun E _ => rfl) ⟨value ?_, rfl⟩
  · rw [show v.isNeg = true by cases v <;> simp_all [isBelow, NumberView.isNeg]]
  · rw [show v.isNeg = false by cases v <;> simp_all [isBelow, NumberView.isNeg]]

/-- Math.sqrt (§21.3.2.32) -/
theorem sqrt_steps (x : M.Number) : EndsIn P H cx ag σ n%"%Math.sqrt%" [this, new, .num x] fun v σ' => v = .normal (.num (rootOf x)) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"%Math.sqrt%") (by decide)
  refine ⟨_, has.others n%"%Math.sqrt%" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  have itself (h : rootOf x = x) : (.normal (.num x) : Value M) = .normal (.num (rootOf x)) := by rw [h]
  refine .branch (at_ 2) (b := decide (v = .nan) || v.isZero || decide (v = .posInf)) (fun E _ => ?_) (fun h => .ret (at_ 3) (v := .normal (.num x)) (fun E _ => rfl) ⟨itself ?_, rfl⟩) fun h₀ => ?_
  · show aboutAll firstIsAmong (.ok [.num x, .num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero, .num (M.numOf .posInf)] σ₁) = _
    have same (y : M.Number) : isSame (.num x : Value M) (.num y) = M.numIs x y := rfl
    show Res.ok (isAmong (.num x) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero, .num (M.numOf .posInf)]) σ₁ = _
    simp only [isAmong, same, numIs_of_view hx M.laws.numView_nan, numIs_of_view hx view_zero, numIs_of_view hx M.laws.numView_negZero, numIs_of_view hx M.laws.numView_of_inf.1]
    congr 1
    cases v <;> simp [NumberView.isZero] <;> split <;> simp_all
  · unfold rootOf; rw [hx]
    cases v with
    | real q =>
      obtain rfl : q = 0 := by simpa [NumberView.isZero] using h
      rfl
    | _ => first | rfl | cases h
  refine .branch (at_ 4) (fun E _ => test_below rfl hx) (fun h => .ret (at_ 5) (v := .normal (.num M.numNaN)) (fun E _ => rfl) ⟨?_, rfl⟩) fun h₁ => ?_
  · unfold rootOf; rw [hx]
    cases v with
    | real q => simp only [if_pos (of_decide_eq_true h)]
    | _ => first | rfl | cases h
  obtain ⟨q, rfl⟩ : ∃ q, v = .real q := by cases v <;> simp_all [isBelow, NumberView.isZero]
  have pos : ¬q < 0 := of_decide_eq_false h₁
  have ne : q ≠ 0 := by rintro rfl; cases h₀
  refine .ret (at_ 6) (v := .normal (.num (M.numSqrt x))) (fun E _ => eval_completed ?_) ⟨?_, rfl⟩
  · exact eval_root rfl hx (Rat.not_lt.1 pos)
  · unfold rootOf; rw [hx]; simp only [ite_eq_right pos, ite_eq_right ne]

end

end Facts
