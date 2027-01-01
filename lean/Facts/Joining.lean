import Facts.Knows

/-!
# Strings with a separator between them

Putting the Strings of a List together with a separator between them (§23.1.3.18 and others) is a concatenation that has the separator as a part after each String but the last one
(spec 025 FR4).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {σ : M.Store}

/-- Some values, with a separator between them. -/
def between (separator : Value M) : List (Value M) → List (Value M)
  | v :: w :: vs => v :: separator :: between separator (w :: vs)
  | vs => vs

/-- What can be a separator: a String, or a code unit. -/
def separatorOf : Value M → Option M.Str
  | .str s => some s
  | .math (.int (.ofNat u)) => match Nat.blt u 65536 with
    | true => some (M.strOfUnits [u])
    | false => none
  | _ => none

theorem between_map (f : Value M → Value M) (separator : Value M) : ∀ vs : List (Value M), (between separator vs).map f = between (f separator) (vs.map f)
  | [] | [_] => rfl
  | v :: w :: vs => congrArg (f v :: f separator :: ·) (between_map f separator (w :: vs))

/-- The parts are the Strings that the primitive puts together, and they have as many code units. -/
theorem between_parts {separator : Value M} {s : M.Str} (hs : separatorOf separator = some s) : ∀ ss : List M.Str,
    Prim.strsOfParts σ (between separator (ss.map .str)) = some (Prim.separated s ss) ∧ Prim.partsLength σ (between separator (ss.map .str)) = Prim.lengthOfAll (Prim.separated s ss)
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | a :: b :: ss => by
    have part : Prim.strOfPart σ separator = some s ∧ Prim.partLength σ separator = M.strLength s := by
      unfold separatorOf at hs
      split at hs
      · cases hs; exact ⟨rfl, rfl⟩
      · next u =>
        split at hs
        · next hu =>
          cases hs
          rw [Nat.blt_eq] at hu
          refine ⟨rfl, ?_⟩
          rw [M.laws.strLength_eq, M.laws.strUnits_of [u] fun v hv => by rw [List.mem_singleton.1 hv]; exact hu]; rfl
        · cases hs
      · cases hs
    obtain ⟨h₁, h₂⟩ := between_parts hs (b :: ss)
    simp only [List.map_cons] at h₁ h₂
    constructor
    · simp only [List.map_cons, between, Prim.strsOfParts, Prim.separated, part.1, h₁]; rfl
    · simp only [List.map_cons, between, Prim.partsLength, Prim.separated, Prim.lengthOfAll, part.2, h₂]; rfl

theorem strings?_strs : ∀ ss : List M.Str, Prim.strings? (ss.map (.str · : M.Str → Value M)) = some ss
  | [] => rfl
  | s :: ss => by simp only [List.map_cons, Prim.strings?, strings?_strs ss]

/-- The primitive gives their concatenation, where a String can be that long. -/
theorem join_gives (E : Env M) {r : Ref} {separator : Value M} {s : M.Str} {ss : List M.Str} (hs : separatorOf separator = some s) (he : M.elems σ r = ss.map .str)
    (hl : Prim.partsLength σ (between separator (ss.map .str)) ≤ M.limits.stringLength) :
    Prim.join E [.list r, separator] σ = .ok (.str (Prim.concatAll 64 (Prim.separated s ss))) σ := by
  have fits : (Prim.joined (Prim.separated s ss) σ : Res M (Value M)) = .ok (.str (Prim.concatAll 64 (Prim.separated s ss))) σ := by
    rw [(between_parts hs ss).2] at hl
    unfold Prim.joined Prim.tooLong
    rw [show Nat.ble (Prim.lengthOfAll (Prim.separated s ss)) M.limits.stringLength = true by rw [Nat.ble_eq]; exact hl]; rfl
  unfold separatorOf at hs
  split at hs
  · cases hs; unfold Prim.join; simp only [he, strings?_strs]; exact fits
  · split at hs
    · cases hs; unfold Prim.join; simp only [he, strings?_strs]; exact fits
    · cases hs
  · cases hs

end Facts
