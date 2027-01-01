import Facts.Concat
import Facts.Digits

/-!
# Strings that are surely not the same

Whether an unknown String is another one is a question, but often the answer is clear. The text of a Number begins with a digit, a minus sign, or the first letter of `Infinity` or
`NaN`, so it is not the name of a method. And `"item" + n` is no String that doesn't begin with `item`. So where a name is looked up in an object, it is only asked about those that
it could be (spec 025 FR6).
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

/-! ## Texts of Numbers -/

/-- Whether a value is a Number, known or not. -/
def Knowledge.isNumber (K : Knowledge M.toSorts) : Value M → Bool
  | .num _ => true
  | .sym r => match K.shape r with
    | some .number => true
    | _ => false
  | _ => false

theorem isNumber_sound (hF : F.Knows K) {v : Value M} (h : K.isNumber v = true) : ∃ x, F.val v = .num x := by
  cases v with
  | num x => exact ⟨x, rfl⟩
  | sym r =>
    simp only [Knowledge.isNumber] at h
    split at h
    · next hr =>
      have hv := hF.val_has (v := .sym r) hr
      revert hv
      generalize F.val (.sym r) = v
      intro hv
      cases hv with | number x => exact ⟨x, rfl⟩
    · cases h
  | _ => cases h

/-- The Number that an unknown String is the text of, when it was made that way. -/
def Knowledge.textOf (K : Knowledge M.toSorts) (v : Value M) : Option (Value M) :=
  match v with
  | .sym r => match K.origin r with
    | some (.text, [w]) => match K.make .text [w], K.isNumber w with
      | some (.sym r'), true => match Nat.beq r r' with
        | true => some w
        | false => none
      | _, _ => none
    | _ => none
  | _ => none

theorem textOf_sound (hF : F.Knows K) {v w : Value M} (h : K.textOf v = some w) : ∃ x, F.val w = .num x ∧ F.val v = .str (M.strOfUnits (numberUnits x)) := by
  unfold Knowledge.textOf at h
  split at h
  case h_2 => cases h
  next r =>
  split at h
  case h_2 => cases h
  next u _ =>
  split at h
  case h_2 => cases h
  next r' hm hs =>
  split at h
  case h_2 => cases h
  next hr =>
  cases h
  obtain rfl := Nat.eq_of_beq_eq_true hr
  obtain ⟨x, hx⟩ := isNumber_sound hF hs
  exact ⟨x, hx, hF.made _ _ _ _ hm (by rw [List.map_cons, List.map_nil, hx]; rfl)⟩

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
