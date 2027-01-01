import Facts.Integers
import Facts.Rounding

/-!
# Between which integers a result lies

What is known of the value that an operation gives, from the bounds of the integers that it is given. A count that is an integer from 0 to 2^53 stays one when it gets greater by 1: there 2^53
is followed by itself, since the Number of 2^53 + 1 is that of 2^53 (§6.1.6.1). So a page that counts its clicks has such a count forever (spec 025 FR4).
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect.Dates (view_int)

variable {M : Model}

/-! ## Bounds -/

def addBounds : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

def mulBounds : Option Int → Option Int → Option Int
  | some a, some b => some (a * b)
  | _, _ => none

def negBound (a : Option Int) : Option Int := a.map (- ·)

/-- Whether everything above a lower bound is at least `n`. -/
def startsAt (n : Int) : Option Int → Bool
  | some l => decide (n ≤ l)
  | none => false

/-- The less one of two upper bounds. -/
def minBound : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

theorem liesIn_add {l m l' m' : Option Int} {n k : Int} (h : liesIn l m n = true) (h' : liesIn l' m' k = true) : liesIn (addBounds l l') (addBounds m m') (n + k) = true := by
  rw [liesIn_iff] at h h' ⊢
  refine ⟨fun a e => ?_, fun b e => ?_⟩
  · unfold addBounds at e
    split at e <;> cases e
    have := h.1 _ rfl; have := h'.1 _ rfl; omega
  · unfold addBounds at e
    split at e <;> cases e
    have := h.2 _ rfl; have := h'.2 _ rfl; omega

theorem liesIn_neg {l m : Option Int} {n : Int} (h : liesIn l m n = true) : liesIn (negBound m) (negBound l) (-n) = true := by
  rw [liesIn_iff] at h ⊢
  refine ⟨fun a e => ?_, fun b e => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := h.2 c hc; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := h.1 c hc; omega

theorem startsAt_sound {l m : Option Int} {n k : Int} (h : startsAt k l = true) (hn : liesIn l m n = true) : k ≤ n := by
  rw [liesIn_iff] at hn
  cases l with
  | none => cases h
  | some l => have := of_decide_eq_true h; have := hn.1 l rfl; omega

theorem liesIn_mul {l m l' m' : Option Int} {n k : Int} (hl : startsAt 0 l = true) (hl' : startsAt 0 l' = true) (h : liesIn l m n = true) (h' : liesIn l' m' k = true) :
    liesIn (mulBounds l l') (mulBounds m m') (n * k) = true := by
  have hn := startsAt_sound hl h
  have hk := startsAt_sound hl' h'
  rw [liesIn_iff] at h h' ⊢
  refine ⟨fun a e => ?_, fun b e => ?_⟩
  · unfold mulBounds at e
    split at e <;> cases e
    exact Int.mul_le_mul (h.1 _ rfl) (h'.1 _ rfl) (of_decide_eq_true hl') hn
  · unfold mulBounds at e
    split at e <;> cases e
    exact Int.mul_le_mul (h.2 _ rfl) (h'.2 _ rfl) hk (Int.le_trans hn (h.2 _ rfl))

/-! ## The Number of an integer -/

/-- The integer that the Number of an integer up to 2^53 + 1 is. -/
def nearest (n : Int) : Int := max (min n 9007199254740992) (-9007199254740992)

/-- What is known of the Number of an integer that lies between two others (§6.1.6.1). Up to 2^53 it is that integer, and the Number of 2^53 + 1 is that of 2^53. -/
def Shape.numberOf (l m : Option Int) : Shape :=
  match l, m with
  | some l, some m => match decide (-9007199254740993 ≤ l) && decide (m ≤ 9007199254740993) with
    | true => .whole (some (nearest l)) (some (nearest m))
    | false => .number
  | _, _ => .number

theorem next_is_last : NumberValueFor ((9007199254740993 : Int) : Rat) (.real ((9007199254740992 : Int) : Rat)) ∧
    NumberValueFor ((-9007199254740993 : Int) : Rat) (.real ((-9007199254740992 : Int) : Rat)) := by
  constructor
  · have h := EcmaEngine.Binary64.round_correct ((9007199254740993 : Int) : Rat)
    rw [show (EcmaEngine.Binary64.ofRat ((9007199254740993 : Int) : Rat)).view = .real ((9007199254740992 : Int) : Rat) by decide +kernel] at h
    exact h
  · have h := EcmaEngine.Binary64.round_correct ((-9007199254740993 : Int) : Rat)
    rw [show (EcmaEngine.Binary64.ofRat ((-9007199254740993 : Int) : Rat)).view = .real ((-9007199254740992 : Int) : Rat) by decide +kernel] at h
    exact h

/-- A Number that is the one for an integer up to 2^53. -/
theorem view_of_integer {x : M.Number} {n : Int} (h : n.natAbs ≤ 2 ^ 53) (hx : NumberValueFor (n : Rat) (M.numView x)) : M.numView x = .real n :=
  EcmaEngine.Binary64.numberValueFor_unique hx ((view_int (M := M) h).symm ▸ M.laws.numView_of (.int n) n rfl)

theorem numberOf_has {l m : Option Int} {n : Int} (hn : liesIn l m n = true) {x : M.Number} (hx : NumberValueFor (n : Rat) (M.numView x)) : (Shape.numberOf l m).Has (M := M) (.num x) := by
  unfold Shape.numberOf
  split
  · next l m =>
    split
    · next h =>
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      have hl := (liesIn_iff.1 hn).1 l rfl
      have hm := (liesIn_iff.1 hn).2 m rfl
      refine .whole x (nearest n) (liesIn_iff.2 ⟨fun _ e => ?_, fun _ e => ?_⟩) ?_
      · cases e; unfold nearest; omega
      · cases e; unfold nearest; omega
      · by_cases up : n = 9007199254740993
        · subst up; exact EcmaEngine.Binary64.numberValueFor_unique hx next_is_last.1
        by_cases down : n = -9007199254740993
        · subst down; exact EcmaEngine.Binary64.numberValueFor_unique hx next_is_last.2
        rw [show nearest n = n by unfold nearest; omega]
        exact view_of_integer (by omega) hx
    · exact .number x
  · exact .number x

/-! ## Operations on Numbers and integers -/

/-- Two Numbers give some Number, when nothing better is known. -/
def Shape.someNumber (a b : Shape) : Option Shape := match a.isNumber && b.isNumber with
  | true => some .number
  | false => none

def Shape.sum : Shape → Shape → Option Shape
  | .integer l m, .integer l' m' => some (.integer (addBounds l l') (addBounds m m'))
  | .whole l m, .whole l' m' => some (.numberOf (addBounds l l') (addBounds m m'))
  | a, b => a.someNumber b

/-- A Number that is 0 has no other sign as an integer: that is *-0*. -/
def Shape.minus : Shape → Option Shape
  | .integer l m => some (.integer (negBound m) (negBound l))
  | .whole l m => match startsAt 1 l || startsAt 1 (negBound m) with
    | true => some (.whole (negBound m) (negBound l))
    | false => some .number
  | .number => some .number
  | _ => none

/-- A product of a negative Number and 0 is *-0*, so nothing is said of negative ones. -/
def Shape.product : Shape → Shape → Option Shape
  | .integer l m, .integer l' m' => match startsAt 0 l && startsAt 0 l' with
    | true => some (.integer (mulBounds l l') (mulBounds m m'))
    | false => some (.integer none none)
  | .whole l m, .whole l' m' => match startsAt 0 l && startsAt 0 l' with
    | true => some (.numberOf (mulBounds l l') (mulBounds m m'))
    | false => some .number
  | a, b => a.someNumber b

variable {v w : Value M} {a b s : Shape}

theorem someNumber_sound {op : Op} {f : M.Number → M.Number → M.Number} (hf : ∀ x y, op.value [.num x, .num y] = some (.num (f x y))) (ha : a.Has v) (hb : b.Has w)
    (h : a.someNumber b = some s) : ∃ u, op.value [v, w] = some u ∧ s.Has u := by
  unfold Shape.someNumber at h
  split at h
  · next hn =>
    cases h
    rw [Bool.and_eq_true] at hn
    obtain ⟨x, rfl⟩ := isNumber_has hn.1 ha
    obtain ⟨y, rfl⟩ := isNumber_has hn.2 hb
    exact ⟨_, hf x y, .number _⟩
  · cases h

theorem Shape.sum_sound (ha : a.Has v) (hb : b.Has w) (h : a.sum b = some s) : ∃ u, Op.sum.value [v, w] = some u ∧ s.Has u := by
  unfold Shape.sum at h
  split at h
  · cases h; cases ha; cases hb
    next n hn k hk => exact ⟨_, rfl, .integer _ (liesIn_add hn hk)⟩
  · cases h; cases ha; cases hb
    next x n hx hn y k hy hk =>
    have add := M.laws.numView_add x y
    rw [hx, hy] at add
    have add : NumberValueFor ((n : Rat) + (k : Rat)) (M.numView (M.numAdd x y)) := add
    rw [← Rat.intCast_add] at add
    exact ⟨_, rfl, numberOf_has (liesIn_add hn hk) add⟩
  · exact someNumber_sound (fun _ _ => rfl) ha hb h

theorem Shape.minus_sound (ha : a.Has v) (h : a.minus = some s) : ∃ u, Op.minus.value [v] = some u ∧ s.Has u := by
  unfold Shape.minus at h
  split at h
  · cases h; cases ha
    next n hn => exact ⟨_, rfl, .integer _ (liesIn_neg hn)⟩
  · next l m =>
    cases ha
    next x n hx hn =>
    split at h
    · next hz =>
      cases h
      have ne : n ≠ 0 := by
        rw [Bool.or_eq_true] at hz
        rcases hz with hz | hz
        · have := startsAt_sound hz hn; omega
        · have := startsAt_sound hz (liesIn_neg hn); omega
      refine ⟨_, rfl, .whole _ (-n) (liesIn_neg hn) ?_⟩
      rw [M.laws.numView_neg, hx]
      show (if (n : Rat) = 0 then NumberView.negZero else .real (-(n : Rat))) = _
      rw [ite_eq_right (fun e => ne (Rat.intCast_inj.1 (e.trans Rat.intCast_zero.symm))), Rat.intCast_neg]
    · cases h; exact ⟨_, rfl, .number _⟩
  · cases h; cases ha; exact ⟨_, rfl, .number _⟩
  · cases h

theorem Shape.product_sound (ha : a.Has v) (hb : b.Has w) (h : a.product b = some s) : ∃ u, Op.product.value [v, w] = some u ∧ s.Has u := by
  unfold Shape.product at h
  split at h
  · cases ha; cases hb
    next n hn k hk =>
    split at h
    · next hz =>
      cases h
      rw [Bool.and_eq_true] at hz
      exact ⟨_, rfl, .integer _ (liesIn_mul hz.1 hz.2 hn hk)⟩
    · cases h; exact ⟨_, rfl, .integer _ rfl⟩
  · cases ha; cases hb
    next x n hx hn y k hy hk =>
    split at h
    · next hz =>
      cases h
      rw [Bool.and_eq_true] at hz
      have n0 := startsAt_sound hz.1 hn
      have k0 := startsAt_sound hz.2 hk
      have mul := M.laws.numView_mul x y
      rw [hx, hy] at mul
      refine ⟨_, rfl, numberOf_has (liesIn_mul hz.1 hz.2 hn hk) ?_⟩
      have notNeg {n : Int} (h : 0 ≤ n) : (NumberView.real (n : Rat)).isNeg = false :=
        decide_eq_false fun h' => by
          have h' : (n : Rat) < ((0 : Int) : Rat) := by rw [Rat.intCast_zero]; exact h'
          have := Rat.intCast_lt_intCast.1 h'; omega
      have mul : if (NumberView.real (n : Rat)).isZero || (NumberView.real (k : Rat)).isZero
          then M.numView (M.numMul x y) = NumberView.signed (.real n) (.real k) (.real 0) .negZero
          else NumberValueFor ((n : Rat) * (k : Rat)) (M.numView (M.numMul x y)) := mul
      rw [Rat.intCast_mul]
      split at mul
      · next h =>
        have zero : (n : Rat) * (k : Rat) = 0 := by
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · rw [show (n : Rat) = 0 from of_decide_eq_true h, Rat.zero_mul]
          · rw [show (k : Rat) = 0 from of_decide_eq_true h, Rat.mul_zero]
        rw [mul, zero]
        unfold NumberView.signed
        rw [notNeg n0, notNeg k0]
        exact EcmaEngine.Binary64.numberValueFor_zero
      · exact mul
    · cases h; exact ⟨_, rfl, .number _⟩
  · exact someNumber_sound (fun _ _ => rfl) ha hb h

/-- What is left of a Number that isn't negative is less than the divisor. What is left of a negative one can be *-0*. -/
def Shape.remainder : Shape → Shape → Option Shape
  | .whole l m, .whole l' m' => match startsAt 0 l && startsAt 1 l', minBound m (m'.map (· - 1)) with
    | true, some u => match decide (u ≤ 9007199254740992) with
      | true => some (.whole (some 0) (some u))
      | false => some .number
    | _, _ => some .number
  | a, b => a.someNumber b

theorem floor_of_quotient {n d : Int} (hd : 1 ≤ d) : ((n : Rat) / (d : Rat)).floor = n / d := by
  have pos : (0 : Rat) < (d : Rat) := by rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]; omega
  refine floor_is ?_ ?_
  · rw [← Rat.not_lt, Rat.div_lt_iff pos, ← Rat.intCast_mul, Rat.intCast_lt_intCast]
    exact Int.not_lt.2 (Int.ediv_mul_le n (by omega))
  · rw [Rat.div_lt_iff pos, ← Rat.intCast_mul, Rat.intCast_lt_intCast]
    exact Int.lt_ediv_add_one_mul_self n (by omega)

/-- Number::remainder (§6.1.6.1.6) of integers that aren't negative. -/
theorem remainder_view {x y : M.Number} {n d : Int} (hx : M.numView x = .real n) (hy : M.numView y = .real d) (hn : 0 ≤ n) (hd : 1 ≤ d) (small : n % d ≤ 9007199254740992) :
    M.numView (remainderOf x y) = .real (n % d : Int) := by
  have cast {k : Int} : (k : Rat) = 0 ↔ k = 0 := by rw [← Rat.intCast_zero, Rat.intCast_inj]
  have least := Int.emod_nonneg n (show d ≠ 0 by omega)
  unfold remainderOf
  rw [hx, hy]
  show M.numView (match decide ((d : Rat) = 0), decide ((n : Rat) = 0) with
    | true, _ => M.numNaN
    | false, true => x
    | false, false => let r := (n : Rat) - d * truncated ((n : Rat) / d); if r = 0 ∧ (n : Rat) < 0 then M.numNegZero else M.numOf (.ofRat r)) = _
  rw [show decide ((d : Rat) = 0) = false from decide_eq_false fun e => by have := cast.1 e; omega]
  by_cases h0 : n = 0
  · subst h0
    rw [show decide (((0 : Int) : Rat) = 0) = true from decide_eq_true (cast.2 rfl)]
    simp only
    rw [hx, Int.zero_emod]
  · rw [show decide ((n : Rat) = 0) = false from decide_eq_false fun e => h0 (cast.1 e)]
    have pos : ¬(n : Rat) < 0 := by rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]; omega
    have quotient : truncated ((n : Rat) / d) = n / d := by
      unfold truncated
      rw [floor_of_quotient hd, ite_eq_right]
      rw [Rat.div_lt_iff (by rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]; omega), Rat.zero_mul]
      exact pos
    have left : (n : Rat) - d * ((n / d : Int) : Rat) = ((n % d : Int) : Rat) := by
      rw [← Rat.intCast_mul, ← Rat.intCast_sub]
      exact congrArg _ (by rw [Int.emod_def])
    simp only [quotient, left]
    rw [ite_eq_right (fun h => pos h.2)]
    have whole : Math.ofRat ((n % d : Int) : Rat) = .int (n % d) := Math.ofRat_of_rat? (x := .int (n % d)) rfl
    rw [whole]
    exact view_int (by omega)

theorem Shape.remainder_sound (ha : a.Has v) (hb : b.Has w) (h : a.remainder b = some s) : ∃ u, Op.remainder.value [v, w] = some u ∧ s.Has u := by
  unfold Shape.remainder at h
  split at h
  · cases ha; cases hb
    next l m l' m' x n hx hn y k hy hk =>
    have some_ : Shape.number.Has (.num (remainderOf x y) : Value M) := .number _
    split at h
    · next u hz hu =>
      split at h
      · next hs =>
        cases h
        rw [Bool.and_eq_true] at hz
        have n0 := startsAt_sound hz.1 hn
        have k1 := startsAt_sound hz.2 hk
        have hs := of_decide_eq_true hs
        have least := Int.emod_nonneg n (show k ≠ 0 by omega)
        have most := Int.emod_lt_of_pos n (show 0 < k by omega)
        have less : n % k ≤ n := by
          have := Int.mul_ediv_add_emod n k
          have := Int.mul_nonneg (show 0 ≤ k by omega) (Int.ediv_nonneg n0 (show 0 ≤ k by omega))
          omega
        have upper : n % k ≤ u := by
          cases m with
          | some m =>
            have := (liesIn_iff.1 hn).2 m rfl
            cases m' with
            | some m' => have := (liesIn_iff.1 hk).2 m' rfl; cases hu; show _ ≤ min m (m' - 1); omega
            | none => cases hu; omega
          | none => cases m' with
            | some m' => have := (liesIn_iff.1 hk).2 m' rfl; cases hu; show _ ≤ m' - 1; omega
            | none => cases hu
        exact ⟨_, rfl, .whole _ (n % k) (liesIn_iff.2 ⟨fun _ e => by cases e; exact least, fun _ e => by cases e; exact upper⟩) (remainder_view hx hy n0 k1 (by omega))⟩
      · cases h; exact ⟨_, rfl, some_⟩
    · cases h; exact ⟨_, rfl, some_⟩
  · exact someNumber_sound (fun _ _ => rfl) ha hb h

/-- The upper bound of an integer that is the same one as 32 bits. -/
def Shape.under : Shape → Option Int
  | .whole (some l) (some m) => match decide (0 ≤ l) && decide (m ≤ 2147483647) with
    | true => some m
    | false => none
  | _ => none

/-- The bounds of what an operation on 32 bits gives. With an operand that isn't negative, & gives nothing greater than that. -/
def Bits.bounds (op : Bits) (a b : Shape) : Int × Int :=
  match op with
  | .rightZero => (0, 4294967295)
  | .and => match minBound a.under b.under with
    | some m => (0, m)
    | none => (-2147483648, 2147483647)
  | _ => (-2147483648, 2147483647)

def Shape.bits (op : Bits) (a b : Shape) : Option Shape := match a.isNumber && b.isNumber with
  | true => some (.whole (some (op.bounds a b).1) (some (op.bounds a b).2))
  | false => none

theorem signed32_range (n : Int) : -2147483648 ≤ Prim.signed32 n ∧ Prim.signed32 n ≤ 2147483647 := by rw [signed32_eq]; split <;> omega

theorem signed32_same {n : Nat} (h : n ≤ 2147483647) : Prim.signed32 n = n := by rw [signed32_eq]; split <;> omega

theorem minBound_le {a b : Option Int} {m n : Int} (h : minBound a b = some m) (ha : ∀ k, a = some k → n ≤ k) (hb : ∀ k, b = some k → n ≤ k) : n ≤ m := by
  cases a with
  | none => cases b with
    | none => cases h
    | some b => cases h; exact hb _ rfl
  | some a => cases b with
    | none => cases h; exact ha _ rfl
    | some b => cases h; have := ha _ rfl; have := hb _ rfl; show n ≤ min a b; omega

theorem minBound_some {a b : Option Int} {m : Int} (h : minBound a b = some m) : a = some m ∨ b = some m := by
  cases a with
  | none => cases b with
    | none => cases h
    | some b => exact .inr h
  | some a => cases b with
    | none => exact .inl h
    | some b =>
      cases h
      rcases Int.le_total a b with e | e
      · exact .inl (congrArg some (by omega))
      · exact .inr (congrArg some (by omega))

/-- The 32 bits of an integer that has no more, and isn't negative. -/
theorem bits32_under {a : Shape} {x : M.Number} (ha : a.Has (.num x : Value M)) {m : Int} (h : a.under = some m) : (bits32 x : Int) ≤ m ∧ m ≤ 2147483647 := by
  unfold Shape.under at h
  split at h
  · split at h
    · next hb =>
      cases h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      cases ha
      next n hn hx =>
      have := (liesIn_iff.1 hn).1 _ rfl
      have := (liesIn_iff.1 hn).2 _ rfl
      have whole : wholePart x = n := by unfold wholePart; rw [numMath_whole hx]; rfl
      rw [bits32_eq, whole]; omega
    · cases h
  · cases h

theorem Bits.value_bounds (op : Bits) {a b : Shape} {x y : M.Number} (ha : a.Has (.num x : Value M)) (hb : b.Has (.num y : Value M)) :
    (op.bounds a b).1 ≤ op.value x y ∧ op.value x y ≤ (op.bounds a b).2 := by
  cases op with
  | and =>
    show (match minBound a.under b.under with | some m => (0, m) | none => (-2147483648, 2147483647) : Int × Int).1 ≤ Prim.signed32 (Nat.land (bits32 x) (bits32 y)) ∧
      Prim.signed32 (Nat.land (bits32 x) (bits32 y)) ≤ (match minBound a.under b.under with | some m => (0, m) | none => (-2147483648, 2147483647) : Int × Int).2
    split
    · next m hm =>
      have left : Nat.land (bits32 x) (bits32 y) ≤ bits32 x := Nat.and_le_left
      have right : Nat.land (bits32 x) (bits32 y) ≤ bits32 y := Nat.and_le_right
      have most : ((Nat.land (bits32 x) (bits32 y) : Nat) : Int) ≤ m :=
        minBound_le hm (fun k h => by have := (bits32_under ha h).1; omega) fun k h => by have := (bits32_under hb h).1; omega
      have top : m ≤ 2147483647 := by
        rcases minBound_some hm with h | h
        · exact (bits32_under ha h).2
        · exact (bits32_under hb h).2
      rw [signed32_same (by omega)]
      exact ⟨Int.natCast_nonneg _, most⟩
    · exact signed32_range _
  | xor | or | left => exact signed32_range _
  | right =>
    have range := signed32_range (wholePart x)
    have pos : (0 : Int) < (2 ^ (bits32 y % 32) : Nat) := Int.natCast_pos.2 (Nat.two_pow_pos _)
    show -2147483648 ≤ Int.fdiv (int32 x) _ ∧ Int.fdiv (int32 x) _ ≤ 2147483647
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)]
    unfold int32
    generalize Prim.signed32 (wholePart x) = n at range
    generalize ((2 ^ (bits32 y % 32) : Nat) : Int) = d at pos
    constructor
    · rw [Int.le_ediv_iff_mul_le pos]
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show (0 : Int) ≤ 2147483648 by decide)
      omega
    · have := Int.ediv_le_ediv pos range.2
      have := Int.ediv_le_self (a := 2147483647) d (by decide)
      omega
  | rightZero =>
    have top := bits32_eq x
    have less := Nat.div_le_self (bits32 x) (2 ^ (bits32 y % 32))
    show (0 : Int) ≤ (bits32 x / 2 ^ (bits32 y % 32) : Nat) ∧ ((bits32 x / 2 ^ (bits32 y % 32) : Nat) : Int) ≤ 4294967295
    generalize bits32 x / 2 ^ (bits32 y % 32) = q at less
    omega

theorem Shape.bits_sound {op : Bits} (ha : a.Has v) (hb : b.Has w) (h : a.bits op b = some s) : ∃ u, (Op.bits op).value [v, w] = some u ∧ s.Has u := by
  unfold Shape.bits at h
  split at h
  · next hn =>
    cases h
    rw [Bool.and_eq_true] at hn
    obtain ⟨x, rfl⟩ := isNumber_has hn.1 ha
    obtain ⟨y, rfl⟩ := isNumber_has hn.2 hb
    have lies := op.value_bounds ha hb
    have small : (op.value x y).natAbs ≤ 2 ^ 53 := by
      have : -2147483648 ≤ op.value x y ∧ op.value x y ≤ 4294967295 := by
        have unsigned := (Bits.rightZero).value_bounds ha hb
        cases op with
        | rightZero => exact ⟨by have := unsigned.1; change (0 : Int) ≤ _ at this; omega, unsigned.2⟩
        | and => have := signed32_range (Nat.land (bits32 x) (bits32 y)); exact ⟨this.1, by show Prim.signed32 _ ≤ _; omega⟩
        | _ => have := lies.1; have := lies.2; change _ ≤ (2147483647 : Int) at this; exact ⟨lies.1, by omega⟩
      omega
    exact ⟨_, rfl, .whole _ (op.value x y) (liesIn_iff.2 ⟨fun _ e => by cases e; exact lies.1, fun _ e => by cases e; exact lies.2⟩) (view_int small)⟩
  · cases h

def Shape.bitNot : Shape → Option Shape
  | .whole _ _ | .number => some (.whole (some (-2147483648)) (some 2147483647))
  | _ => none

theorem Shape.bitNot_sound (ha : a.Has v) (h : a.bitNot = some s) : ∃ u, Op.bitNot.value [v] = some u ∧ s.Has u := by
  have not (x : M.Number) : Shape.Has (.whole (some (-2147483648)) (some 2147483647)) (.num (M.numOf (.int (-int32 x - 1))) : Value M) := by
    have range := signed32_range (wholePart x)
    unfold int32
    exact .whole _ (-Prim.signed32 (wholePart x) - 1) (liesIn_iff.2 ⟨fun _ e => by cases e; omega, fun _ e => by cases e; omega⟩) (view_int (by omega))
  cases ha <;> cases h <;> exact ⟨_, rfl, not _⟩

/-- An integer stays what it is when it is rounded. -/
def Shape.rounded : Shape → Option Shape
  | .whole l m => some (.whole l m)
  | .number => some .number
  | _ => none

theorem Shape.rounded_sound {how : Rounding} (ha : a.Has v) (h : a.rounded = some s) : ∃ u, (Op.rounded how).value [v] = some u ∧ s.Has u := by
  cases ha with
  | whole x n hn hx =>
    cases h
    refine ⟨_, rfl, ?_⟩
    rw [rounded_same how hx (by show (!true || decide ((n : Rat).den = 1)) = true; rw [Rat.den_intCast]; rfl)]
    exact .whole x n hn hx
  | number => cases h; exact ⟨_, rfl, .number _⟩
  | _ => cases h

/-- An integer without its sign. -/
def Shape.magnitude : Shape → Option Shape
  | .whole l m => some (.whole (some (max 0 (max (l.getD 0) (-(m.getD 0))))) (match l, m with | some l, some m => some (max m (-l)) | _, _ => none))
  | .number => some .number
  | _ => none

theorem Shape.magnitude_sound (ha : a.Has v) (h : a.magnitude = some s) : ∃ u, Op.magnitude.value [v] = some u ∧ s.Has u := by
  cases ha with
  | @whole l m x n hn hx =>
    cases h
    rw [liesIn_iff] at hn
    have view : M.numView (magnitudeOf x) = .real ((n.natAbs : Int) : Rat) := by
      have sign : (M.numView x).isNeg = decide (n < 0) := by
        rw [hx]
        show decide ((n : Rat) < 0) = _
        refine decide_eq_decide.2 ?_
        rw [← Rat.intCast_zero, Rat.intCast_lt_intCast]
      unfold magnitudeOf
      rw [sign]
      by_cases h : n < 0
      · rw [decide_eq_true h]
        show M.numView (M.numNeg x) = _
        rw [M.laws.numView_neg, hx]
        show (if (n : Rat) = 0 then NumberView.negZero else .real (-(n : Rat))) = _
        rw [ite_eq_right (fun e => by have := Rat.intCast_inj.1 (e.trans Rat.intCast_zero.symm); omega), ← Rat.intCast_neg, show -n = (n.natAbs : Int) by omega]
      · rw [decide_eq_false h]
        show M.numView x = _
        rw [hx, show n = (n.natAbs : Int) by omega]; rfl
    refine ⟨_, rfl, .whole _ n.natAbs (liesIn_iff.2 ⟨fun _ e => ?_, fun _ e => ?_⟩) view⟩
    · cases e
      have h₁ : l.getD 0 ≤ n.natAbs := by
        cases l with
        | none => exact Int.natCast_nonneg _
        | some l => have := hn.1 l rfl; show l ≤ _; omega
      have h₂ : -(m.getD 0) ≤ n.natAbs := by
        cases m with
        | none => show -0 ≤ _; omega
        | some m => have := hn.2 m rfl; show -m ≤ _; omega
      omega
    · cases l with
      | none => cases e
      | some l => cases m with
        | none => cases e
        | some m => cases e; have := hn.1 l rfl; have := hn.2 m rfl; omega
  | number => cases h; exact ⟨_, rfl, .number _⟩
  | _ => cases h

end Facts
