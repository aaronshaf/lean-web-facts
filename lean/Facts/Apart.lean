import Facts.Concat
import Facts.Digits

/-!
# Strings that are surely not the same

Whether an unknown String is another one is a question, but often the answer is clear. The text of a Number begins with a digit, a minus sign, or the first letter of `Infinity` or
`NaN`, so it is not the name of a method. And `"item" + n` is no String that doesn't begin with `item`. So where a name is looked up in an object, it is only asked about those that
it could be. How such a String begins, and that the text of a Number has no other characters than such texts have, is known as well (spec 025 FR6).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-! ## How the text of a Number begins -/

/-- Whether the text of a Number can begin with a code unit: `-`, a digit, `I` or `N`. -/
def beginsNumber (u : Nat) : Bool := Nat.beq u 0x2D || (Nat.ble 0x30 u && Nat.ble u 0x39) || Nat.beq u 0x49 || Nat.beq u 0x4E

/-- Some code units that are there, and begin like the text of a Number. -/
def BeginsNumber (us : List Nat) : Prop := ∃ u vs, us = u :: vs ∧ beginsNumber u = true

theorem BeginsNumber.append {us : List Nat} (h : BeginsNumber us) (vs : List Nat) : BeginsNumber (us ++ vs) := by
  obtain ⟨u, ws, rfl, hu⟩ := h; exact ⟨u, ws ++ vs, rfl, hu⟩

theorem BeginsNumber.take {us : List Nat} (h : BeginsNumber us) {n : Nat} (hn : 0 < n) : BeginsNumber (us.take n) := by
  obtain ⟨u, ws, rfl, hu⟩ := h
  cases n with
  | zero => cases hn
  | succ n => exact ⟨u, ws.take n, rfl, hu⟩

theorem digitsOf_some {radix : Nat} : ∀ (fuel n : Nat) {acc : List Nat}, acc ≠ [] → Prim.digitsOf radix fuel n acc ≠ []
  | 0, _, _, h => by unfold Prim.digitsOf; exact h
  | fuel + 1, n, acc, h => by
    unfold Prim.digitsOf
    split
    · exact h
    · exact digitsOf_some fuel _ nofun

theorem digitUnits_begin (n : Nat) : BeginsNumber (Prim.digitUnits 10 n) := by
  unfold Prim.digitUnits
  split
  · exact ⟨_, _, rfl, rfl⟩
  · next n =>
    have small := EcmaEngine.ShortcutCorrect.Keys.digitsOf_lt (radix := 10) (by decide) (log2 (n + 1) + 1) (n + 1) [] fun _ h => absurd h List.not_mem_nil
    have some_ : Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) [] ≠ [] := by
      unfold Prim.digitsOf
      exact digitsOf_some _ _ nofun
    revert small some_
    generalize Prim.digitsOf 10 (log2 (n + 1) + 1) (n + 1) [] = ds
    intro small some_
    cases ds with
    | nil => exact absurd rfl some_
    | cons d ds => exact ⟨_, _, rfl, (by decide : ∀ d, d < 10 → beginsNumber (Prim.digitUnit d) = true) d (small d List.mem_cons_self)⟩

theorem digitsText_begin (n : Int) (k s : Nat) : BeginsNumber (digitsText (n, k, s)) := by
  have ds := digitUnits_begin s
  unfold digitsText
  simp only
  split
  · split
    · exact ds.append _
    · split
      · next h => rw [List.append_assoc]; exact (ds.take (by have := of_decide_eq_true h; omega)).append _
      · exact ⟨_, _, rfl, rfl⟩
  · split
    · rw [List.append_assoc]; exact ds.append _
    · simp only [List.append_assoc]; exact (ds.take (by decide)).append _

theorem numberUnits_begin (x : M.Number) : BeginsNumber (numberUnits x) := by
  have above (x : M.Number) : BeginsNumber (aboveUnits x) := by
    unfold aboveUnits
    split
    · exact ⟨_, _, rfl, rfl⟩
    · exact digitsText_begin ..
  rw [numberUnits_eq]
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact above x

/-! ## Which characters the text of a Number has -/

/-- Digits, a point, signs, the `e` of an exponent, and the letters of `Infinity` and `NaN`. -/
def numberCharacters : List Nat := (u%"0123456789.-+eInfinityNaN").units

theorem digitUnits_characters (n : Nat) : ∀ u ∈ Prim.digitUnits 10 n, u ∈ numberCharacters := by
  unfold Prim.digitUnits
  split
  · decide
  · next n =>
    have small := EcmaEngine.ShortcutCorrect.Keys.digitsOf_lt (radix := 10) (by decide) (log2 (n + 1) + 1) (n + 1) [] fun _ h => absurd h List.not_mem_nil
    intro u hu
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
    exact (by decide : ∀ d, d < 10 → Prim.digitUnit d ∈ numberCharacters) d (small d hd)

theorem digitsText_characters (n : Int) (k s : Nat) : ∀ u ∈ digitsText (n, k, s), u ∈ numberCharacters := by
  have ds := digitUnits_characters s
  have zeros (m : Nat) : ∀ u ∈ List.replicate m 0x30, u ∈ numberCharacters := fun u h => by rw [List.eq_of_mem_replicate h]; decide
  have point : ∀ u ∈ [0x2E], u ∈ numberCharacters := by decide
  have before : ∀ u ∈ [0x30, 0x2E], u ∈ numberCharacters := by decide
  have sign : ∀ u ∈ [0x65, if n < 0 then 0x2D else 0x2B], u ∈ numberCharacters := by split <;> decide
  have exponent := digitUnits_characters (n - 1).natAbs
  have both {us vs : List Nat} (hu : ∀ u ∈ us, u ∈ numberCharacters) (hv : ∀ u ∈ vs, u ∈ numberCharacters) : ∀ u ∈ us ++ vs, u ∈ numberCharacters :=
    fun u h => (List.mem_append.1 h).elim (hu u) (hv u)
  have some_ (m : Nat) : ∀ u ∈ (Prim.digitUnits 10 s).take m, u ∈ numberCharacters := fun u h => ds u (List.mem_of_mem_take h)
  have rest (m : Nat) : ∀ u ∈ (Prim.digitUnits 10 s).drop m, u ∈ numberCharacters := fun u h => ds u (List.mem_of_mem_drop h)
  unfold digitsText
  simp only
  split
  · split
    · exact both ds (zeros _)
    · split
      · exact both (both (some_ _) point) (rest _)
      · exact both (both before (zeros _)) ds
  · split
    · exact both (both ds sign) exponent
    · exact both (both (both (both (some_ _) point) (rest _)) sign) exponent

theorem numberUnits_characters (x : M.Number) : ∀ u ∈ numberUnits x, u ∈ numberCharacters := by
  have above (x : M.Number) : ∀ u ∈ aboveUnits x, u ∈ numberCharacters := by
    unfold aboveUnits
    split
    · decide
    · exact digitsText_characters _ _ _
  rw [numberUnits_eq]
  split
  · decide
  · decide
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · decide
    · exact above _ u hu
  · exact above x

/-! ## Texts of Numbers -/

/-- Whether a value is a Number, known or not. -/
def Knowledge.isNumber (K : Knowledge M.toSorts) : Value M → Bool
  | .num _ => true
  | .sym r => match K.shape r with
    | some s => s.isNumber
    | none => false
  | _ => false

theorem isNumber_sound (hF : F.Knows K) {v : Value M} (h : K.isNumber v = true) : ∃ x, F.val v = .num x := by
  cases v with
  | num x => exact ⟨x, rfl⟩
  | sym r =>
    simp only [Knowledge.isNumber] at h
    split at h
    · next hr => exact isNumber_has h (hF.val_has (v := .sym r) hr)
    · cases h
  | _ => cases h

/-- The Number that an unknown String is the text of, when it was made that way. -/
def Knowledge.textOf (K : Knowledge M.toSorts) (v : Value M) : Option (Value M) :=
  match K.madeOf v with
  | some (.text, [w]) => match K.isNumber w with
    | true => some w
    | false => none
  | _ => none

theorem textOf_sound (hF : F.Knows K) {v w : Value M} (h : K.textOf v = some w) : ∃ x, F.val w = .num x ∧ F.val v = .str (M.strOfUnits (numberUnits x)) := by
  unfold Knowledge.textOf at h
  split at h
  case h_2 => cases h
  next u hm =>
  split at h
  case h_2 => cases h
  next hs =>
  cases h
  obtain ⟨x, hx⟩ := isNumber_sound hF hs
  exact ⟨x, hx, hF.madeOf hm (by rw [List.map_cons, List.map_nil, hx]; rfl)⟩

/-! ## Strings that begin in another way -/

/-- What comes after some code units in others, when these begin with them. -/
def after : List Nat → List Nat → Option (List Nat)
  | [], vs => some vs
  | u :: us, v :: vs => match Nat.beq u v with
    | true => after us vs
    | false => none
  | _ :: _, [] => none

theorem after_some : ∀ {us vs ws : List Nat}, after us vs = some ws → vs = us ++ ws
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h
  | u :: us, v :: vs, ws, h => by
    unfold after at h
    split at h
    · next e => rw [List.cons_append, ← after_some h, Nat.eq_of_beq_eq_true e]
    · cases h

theorem after_append : ∀ us ws : List Nat, after us (us ++ ws) = some ws
  | [], _ => rfl
  | u :: us, ws => by rw [List.cons_append, after, Nat.beq_refl]; exact after_append us ws

/-- Whether some parts, one after the other, can't be a String with these code units. -/
def Knowledge.isOther (K : Knowledge M.toSorts) : List (Value M) → List Nat → Bool
  | [], us => !us.isEmpty
  | .str s :: vs, us => match after (M.strUnits s) us with
    | some us => K.isOther vs us
    | none => true
  | v :: _, us => match K.textOf v, us with
    | some _, [] => true
    | some _, u :: _ => !beginsNumber u
    | none, _ => false

theorem isOther_sound (hF : F.Knows K) : ∀ {vs : List (Value M)} {us ws : List Nat}, Spells (vs.map F.val) ws → K.isOther vs us = true → ws ≠ us
  | [], us, _, hs, h => by
    cases hs
    rintro rfl
    have h : false = true := h
    cases h
  | v :: vs, us, ws, hs, h => by
    rw [List.map_cons] at hs
    generalize e : F.val v = w at hs
    cases hs with
    | @cons s _ ws hs =>
      unfold Knowledge.isOther at h
      split at h
      · next e' => cases e'
      · next t ts us e' =>
        cases e'
        cases e
        split at h
        · next rest hp =>
          rw [after_some hp]
          exact fun he => isOther_sound hF hs h (List.append_cancel_left he)
        · next hp =>
          rintro rfl
          rw [after_append] at hp
          cases hp
      · next v' _ us _ e' =>
        cases e'
        split at h
        · next t ht =>
          obtain ⟨x, _, hx⟩ := textOf_sound hF ht
          obtain ⟨u, rest, hu, _⟩ := numberUnits_begin x
          cases e.symm.trans hx
          rw [M.laws.strUnits_of _ (numberUnits_short x).2, hu]
          exact nofun
        · next t u rest ht =>
          obtain ⟨x, _, hx⟩ := textOf_sound hF ht
          obtain ⟨u', rest', hu, hb⟩ := numberUnits_begin x
          cases e.symm.trans hx
          rw [M.laws.strUnits_of _ (numberUnits_short x).2, hu]
          intro he
          rw [List.cons_append, List.cons.injEq] at he
          rw [he.1] at hb
          rw [hb] at h; cases h
        · cases h

/-- Whether some parts, one after the other, begin with these code units, when that is known. -/
def Knowledge.beginsWith (K : Knowledge M.toSorts) : List (Value M) → List Nat → Option Bool
  | _, [] => some true
  | [], _ :: _ => some false
  | .str s :: vs, us => match after us (M.strUnits s), after (M.strUnits s) us with
    | some _, _ => some true
    | none, some us => K.beginsWith vs us
    | none, none => some false
  | v :: _, u :: _ => match K.textOf v, beginsNumber u with
    | some _, false => some false
    | _, _ => none

theorem startsWith_eq (s t : M.Str) : Prim.startsWith s t = (after (M.strUnits t) (M.strUnits s)).isSome := by
  unfold Prim.startsWith
  rw [M.laws.strLength_eq, M.laws.strLength_eq, Bool.eq_iff_iff, Bool.and_eq_true, M.laws.strIs_iff, M.laws.strUnits_sub, List.drop_zero, Nat.ble_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨(M.strUnits s).drop (M.strUnits t).length, ?_⟩
    have both := List.take_append_drop (M.strUnits t).length (M.strUnits s)
    rw [h] at both
    have := after_append (M.strUnits t) ((M.strUnits s).drop (M.strUnits t).length)
    rwa [both] at this
  · rintro ⟨ws, h⟩
    rw [after_some h]
    exact ⟨by rw [List.length_append]; omega, by rw [List.take_left']; rfl⟩

/-- The code units behind a beginning that is there begin with the rest, or nothing does. -/
theorem after_append_left : ∀ us vs ws : List Nat, after (us ++ vs) (us ++ ws) = after vs ws
  | [], _, _ => rfl
  | u :: us, vs, ws => by rw [List.cons_append, List.cons_append, after, Nat.beq_refl]; exact after_append_left us vs ws

/-- Where neither of two goes on as the other, no more code units behind the second make it begin with the first. -/
theorem after_none : ∀ {us vs : List Nat}, after us vs = none → after vs us = none → ∀ ws : List Nat, after us (vs ++ ws) = none
  | [], _, h, _, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | u :: us, v :: vs, h, h', ws => by
    rw [List.cons_append]
    unfold after at h h' ⊢
    split
    · next e =>
      rw [e] at h
      rw [show Nat.beq v u = true from by rw [Nat.eq_of_beq_eq_true e]; exact Nat.beq_refl _] at h'
      exact after_none h h' ws
    · rfl

theorem beginsWith_sound (hF : F.Knows K) : ∀ {vs : List (Value M)} {us ws : List Nat} {b : Bool}, Spells (vs.map F.val) ws → K.beginsWith vs us = some b → (after us ws).isSome = b
  | vs, [], ws, b, _, h => by
    have : some true = some b := by cases vs <;> exact h
    cases this
    rfl
  | [], _ :: _, _, _, hs, h => by cases hs; cases h; rfl
  | v :: vs, u :: us, ws, b, hs, h => by
    rw [List.map_cons] at hs
    generalize e : F.val v = w at hs
    cases hs with
    | @cons s _ ws hs =>
      unfold Knowledge.beginsWith at h
      split at h
      · next e' => cases e'
      · next e' _ => cases e'
      · next t ts e' _ =>
        cases e'
        cases e
        split at h
        · next _ _ rest hp =>
          cases h
          rw [after_some hp, List.append_assoc, after_append]
          rfl
        · next _ _ rest hp hq =>
          rw [after_some hq, after_append_left]
          exact beginsWith_sound hF hs h
        · next hp hq =>
          cases h
          rw [after_none hp hq]
          rfl
      · next v' _ u' us' _ e' e'' =>
        cases e'
        cases e''
        split at h
        · next t ht hu =>
          cases h
          obtain ⟨x, _, hx⟩ := textOf_sound hF ht
          obtain ⟨u', rest', hu', hb⟩ := numberUnits_begin x
          cases e.symm.trans hx
          rw [M.laws.strUnits_of _ (numberUnits_short x).2, hu', List.cons_append]
          unfold after
          rw [show Nat.beq u u' = false from by
            cases e : Nat.beq u u' with
            | false => rfl
            | true => rw [← Nat.eq_of_beq_eq_true e, hu] at hb; cases hb]
          rfl
        · cases h

/-- Whether an unknown String is surely not a known one. -/
def Knowledge.areApart (K : Knowledge M.toSorts) (v w : Value M) : Bool :=
  match v, w with
  | .sym _, .str s => K.isOther (K.partsOf v) (M.strUnits s)
  | .str s, .sym _ => K.isOther (K.partsOf w) (M.strUnits s)
  | _, _ => false

theorem areApart_sound (hF : F.Knows K) {v w : Value M} (h : K.areApart v w = true) : compared .value (F.val v) (F.val w) = false := by
  have apart {v : Value M} {s : M.Str} (h : K.isOther (K.partsOf v) (M.strUnits s) = true) : compared .value (F.val v) (.str s) = false ∧ compared .value (.str s) (F.val v) = false := by
    cases e : F.val v <;> first
      | exact ⟨rfl, rfl⟩
      | skip
    next t =>
    have hs : Spells [F.val v] (M.strUnits t) := by rw [e, ← List.append_nil (M.strUnits t)]; exact .cons t .nil
    have ne := isOther_sound hF (partsOf_spells hF hs) h
    exact ⟨by show M.strIs t s = false; rw [← Bool.not_eq_true, M.laws.strIs_iff]; exact ne, by show M.strIs s t = false; rw [← Bool.not_eq_true, M.laws.strIs_iff]; exact ne.symm⟩
  unfold Knowledge.areApart at h
  split at h
  · exact (apart h).1
  · exact (apart h).2
  · cases h

end Facts
