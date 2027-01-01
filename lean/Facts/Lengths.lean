import EcmaEngine.UntilCorrect
import Facts.Questions

/-!
# How long an unknown String is

Many steps ask how long a String is, and then calculate with that. An unknown is a value of the language, and a length is a mathematical value, so it has to be known. Where a String is
short, such as the text of a Number, a run can be done once for each length that it can have: whether the length is 0, whether it is 1, and so on are questions about one term, the
length as a Number (spec 025 FR6). When the length is known, so are the places where the parts of a concatenation begin, and what is cut out of it is put together of these parts again.
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect.Dates (math_int)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-- A natural number as a Number. -/
def natural (n : Nat) : Value M := .num (M.numOf (.int n))

/-! ## The length -/

/-- The first number from `n` on that the length `t` is. It is `more` greater at most, so it is that when it is none of the others. -/
def Knowledge.counted (K : Knowledge M.toSorts) (t : Value M) : (more n : Nat) → Told M.toSorts Nat
  | 0, n => .ok n
  | more + 1, n => match K.isIt t (natural n) with
    | .ok true => .ok n
    | .ok false => K.counted t more (n + 1)
    | .error q => .error q

/-- How long a String can be whose length is asked for. -/
def mostAsked : Nat := 128

/-- How many code units a value has that is no concatenation. -/
def Knowledge.lengthOfOne (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts Nat :=
  match v with
  | .str s => .ok (M.strLength s)
  | .sym r => match K.shape r with
    | some (.string most) => match Nat.ble most mostAsked, K.valueOf .length [v] with
      | true, .ok t => K.counted t most 0
      | true, .error q => .error q
      | false, _ => .error none
    | _ => .error none
  | _ => .error none

/-- How many some values have together. -/
def Knowledge.lengthOfAll (K : Knowledge M.toSorts) : List (Value M) → Told M.toSorts Nat
  | [] => .ok 0
  | v :: vs => match K.lengthOfOne v, K.lengthOfAll vs with
    | .ok n, .ok m => .ok (n + m)
    | .error q, _ | _, .error q => .error q

/-- How many code units a String has, when that is known. -/
def Knowledge.lengthOf (K : Knowledge M.toSorts) (v : Value M) : Told M.toSorts Nat := K.lengthOfAll (K.partsOf v)

theorem numOf_inj {m n : Nat} (hm : m ≤ 2 ^ 53) (hn : n ≤ 2 ^ 53) (h : M.numOf (.int m) = M.numOf (.int n)) : m = n := by
  have := (math_int (M := M) (n := m) (by omega)).symm.trans ((congrArg M.numMath h).trans (math_int (n := n) (by omega)))
  simp only [Option.some.injEq, Math.int.injEq] at this; omega

theorem counted_sound (hF : F.Knows K) {t : Value M} {l : Nat} (ht : F.val t = natural l) : ∀ {more n : Nat} {b : Nat}, n + more ≤ 2 ^ 53 → n ≤ l → l ≤ n + more →
    K.counted t more n = .ok b → b = l
  | 0, n, b, _, h₁, h₂, h => by cases h; omega
  | more + 1, n, b, small, h₁, h₂, h => by
    unfold Knowledge.counted at h
    split at h
    · next hi =>
      cases h
      have := isIt_sound hF hi
      rw [ht] at this
      exact (numOf_inj (by omega) (by omega) (numIs_eq this)).symm
    · next hi =>
      have := isIt_sound hF hi
      rw [ht] at this
      have ne : n ≠ l := by rintro rfl; rw [show isSame (natural (M := M) n) (F.val (natural n)) = true from numIs_self _] at this; cases this
      exact counted_sound hF ht (by omega) (by omega) (by omega) h
    · cases h

theorem lengthOfOne_sound (hF : F.Knows K) {v : Value M} {n : Nat} {s : M.Str} (h : K.lengthOfOne v = .ok n) (hv : F.val v = .str s) : (M.strUnits s).length = n := by
  rw [← M.laws.strLength_eq]
  unfold Knowledge.lengthOfOne at h
  split at h
  · cases h; cases hv; rfl
  · next r =>
    split at h
    · next most hr =>
      split at h
      · next t hm ht =>
        have has := hF.val_has (v := .sym r) hr
        rw [hv] at has
        have short : M.strLength s ≤ most := by cases has; assumption
        have asked : most ≤ 128 := by rw [Nat.ble_eq] at hm; exact hm
        exact (counted_sound hF (hF.valueOf ht (w := natural (M.strLength s)) (by rw [List.map_cons, List.map_nil, hv]; rfl)) (by omega) (Nat.zero_le _) (by omega) h).symm
      · cases h
      · cases h
    · cases h
  · cases h

theorem lengthOfAll_sound (hF : F.Knows K) : ∀ {vs : List (Value M)} {n : Nat} {us : List Nat}, K.lengthOfAll vs = .ok n → Spells (vs.map F.val) us → us.length = n
  | [], _, _, h, hs => by cases h; cases hs; rfl
  | v :: vs, n, us, h, hs => by
    rw [List.map_cons] at hs
    generalize hv : F.val v = w at hs
    cases hs with
    | cons s hs =>
      unfold Knowledge.lengthOfAll at h
      split at h
      · next hn hm => cases h; rw [List.length_append, lengthOfOne_sound hF hn hv, lengthOfAll_sound hF hm hs]
      · cases h
      · cases h

theorem spells_self {v : Value M} {s : M.Str} (hv : F.val v = .str s) : Spells [F.val v] (M.strUnits s) := by
  rw [hv, ← List.append_nil (M.strUnits s)]; exact .cons s .nil

theorem lengthOf_sound (hF : F.Knows K) {v : Value M} {n : Nat} {s : M.Str} (h : K.lengthOf v = .ok n) (hv : F.val v = .str s) : (M.strUnits s).length = n :=
  lengthOfAll_sound hF h (partsOf_spells hF (spells_self hv))

/-! ## What is cut out -/

/-- What the part `v` of a String, with `n` code units, has of those from `a` up to `b`. -/
def Knowledge.cutOne (K : Knowledge M.toSorts) (v : Value M) (n a b : Nat) : Told M.toSorts (List (Value M)) :=
  match Nat.ble (min b n) a, Nat.beq a 0 && Nat.ble n b with
  | true, _ => .ok []
  | false, true => .ok [v]
  | false, false => match v with
    | .str s => .ok [.str (M.strSub s a b)]
    | v => (K.valueOf .part [v, natural a, natural (min b n)]).map ([·])

/-- What some parts of a String have from the code unit `a` up to `b`. -/
def Knowledge.cut (K : Knowledge M.toSorts) : List (Value M) → (a b : Nat) → Told M.toSorts (List (Value M))
  | [], _, _ => .ok []
  | v :: vs, a, b => match K.lengthOfOne v with
    | .error q => .error q
    | .ok n => match K.cutOne v n a b, K.cut vs (a - n) (b - n) with
      | .ok us, .ok ws => .ok (us ++ ws)
      | .error q, _ | _, .error q => .error q

/-- What a String has from the code unit `a` up to `b`, when it has so many. -/
def Knowledge.substring (K : Knowledge M.toSorts) (v : Value M) (a b : Nat) : Told M.toSorts (Value M) :=
  match K.lengthOf v with
  | .error q => .error q
  | .ok n => match Nat.ble a b && Nat.ble b n, K.cut (K.partsOf v) a b with
    | true, .ok vs => K.join vs
    | true, .error q => .error q
    | false, _ => .error none

theorem naturalOf_numOf {n : Nat} (h : n ≤ 2 ^ 53) : naturalOf (M.numOf (.int n)) = n := by
  unfold naturalOf Prim.intOfNum
  rw [math_int (by omega)]

theorem cutOne_sound (hF : F.Knows K) {v : Value M} {n a b : Nat} {ws : List (Value M)} {s : M.Str} (hn : K.lengthOfOne v = .ok n) (hv : F.val v = .str s)
    (h : K.cutOne v n a b = .ok ws) : Spells (ws.map F.val) (((M.strUnits s).take b).drop a) := by
  have len := lengthOfOne_sound hF hn hv
  have short : (∃ t, v = .str t) ∨ n ≤ 2 ^ 53 := by
    cases v <;> first
      | exact .inl ⟨_, rfl⟩
      | (cases hn; done)
      | skip
    next r =>
    refine .inr ?_
    unfold Knowledge.lengthOfOne at hn
    simp only at hn
    split at hn
    · next most hr =>
      split at hn
      · next t hm _ =>
        have has := hF.val_has (v := .sym r) hr
        rw [hv] at has
        have : M.strLength s ≤ most := by cases has; assumption
        have asked : most ≤ 128 := by rw [Nat.ble_eq] at hm; exact hm
        rw [M.laws.strLength_eq] at this; omega
      · cases hn
      · cases hn
    · cases hn
  unfold Knowledge.cutOne at h
  split at h
  · next h₁ =>
    cases h
    rw [Nat.ble_eq] at h₁
    rw [List.drop_eq_nil_iff.2 (by rw [List.length_take]; omega)]; exact .nil
  · next h₂ =>
    cases h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h₂
    rw [h₂.1, List.drop_zero, List.take_of_length_le (by omega)]; exact spells_self hv
  · split at h
    · next t =>
      cases h; cases hv
      rw [← M.laws.strUnits_sub]; exact spells_self (F := F) (v := .str (M.strSub s a b)) rfl
    · next no =>
      have small : n ≤ 2 ^ 53 := short.resolve_left fun ⟨t, e⟩ => no t e
      next h₁ _ _ =>
      cases hw : K.valueOf .part [v, natural a, natural (min b n)] with
      | error => rw [hw] at h; cases h
      | ok w =>
        rw [hw] at h; cases h
        have big : a < min b n := by
          have := h₁; rw [← Bool.not_eq_true, Nat.ble_eq] at this; omega
        have made := hF.valueOf hw (w := .str (M.strSub s a (min b n))) (by
          rw [List.map_cons, hv]
          show some (Val.str (M.strSub s (naturalOf (M.numOf (.int a))) (naturalOf (M.numOf (.int (min b n : Nat)))))) = _
          rw [naturalOf_numOf (by omega), naturalOf_numOf (by omega)])
        have same : ((M.strUnits s).take b).drop a = M.strUnits (M.strSub s a (min b n)) := by
          rw [M.laws.strUnits_sub]
          by_cases hb : b ≤ n
          · rw [Nat.min_eq_left hb]
          · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [same]; exact spells_self made

theorem cut_sound (hF : F.Knows K) : ∀ {vs ws : List (Value M)} {a b : Nat} {us : List Nat}, K.cut vs a b = .ok ws → Spells (vs.map F.val) us → Spells (ws.map F.val) ((us.take b).drop a)
  | [], _, _, _, _, h, hs => by cases h; cases hs; rw [List.take_nil, List.drop_nil]; exact .nil
  | v :: vs, ws, a, b, us, h, hs => by
    rw [List.map_cons] at hs
    generalize hv : F.val v = w at hs
    cases hs with
    | @cons s _ us hs =>
      unfold Knowledge.cut at h
      split at h
      · cases h
      · next n hn =>
        have len := lengthOfOne_sound hF hn hv
        split at h
        · next us' ws' h₁ h₂ =>
          cases h
          rw [List.map_append]
          have both : ((M.strUnits s ++ us).take b).drop a = ((M.strUnits s).take b).drop a ++ (us.take (b - n)).drop (a - n) := by
            rw [List.take_append, List.drop_append, len, List.length_take, len]
            by_cases hb : n ≤ b
            · rw [Nat.min_eq_right hb]
            · rw [show b - n = 0 by omega, List.take_zero, List.drop_nil, List.drop_nil]
          rw [both]
          exact (cutOne_sound hF hn hv h₁).append (cut_sound hF h₂ hs)
        · cases h
        · cases h

theorem substring_sound (hF : F.Knows K) {v w : Value M} {a b : Nat} {s : M.Str} (h : K.substring v a b = .ok w) (hv : F.val v = .str s) :
    a ≤ b ∧ b ≤ M.strLength s ∧ F.val w = .str (M.strSub s a b) := by
  unfold Knowledge.substring at h
  split at h
  · cases h
  · next n hn =>
    have len := lengthOf_sound hF hn hv
    split at h
    · next vs hb hc =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
      obtain ⟨t, ht, hu⟩ := join_spells hF h (cut_sound hF hc (partsOf_spells hF (spells_self hv)))
      refine ⟨hb.1, by rw [M.laws.strLength_eq]; omega, ht.trans (congrArg Val.str (M.laws.strUnits_inj _ _ ?_))⟩
      rw [hu, M.laws.strUnits_sub]
    · cases h
    · cases h

end Facts
