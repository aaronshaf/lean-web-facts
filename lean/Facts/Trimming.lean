import Facts.Operation

/-!
# A String without the white space around it

What is left when white space is taken away from the ends of a String (§22.1.3.32.1) is a part of it, so it is not longer (spec 025 FR4).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-- A surrogate pair, and the code point that it is (§11.1.3). -/
theorem surrogates {u v c : Nat} (hu : u / 1024 = 54) (hv : v / 1024 = 55) (hc : c = (u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :
    Nat.ble c 0xFFFF = false ∧ Nat.div (c - 0x10000) 0x400 + 0xD800 = u ∧ Nat.mod (c - 0x10000) 0x400 + 0xDC00 = v := by
  refine ⟨by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, ?_, ?_⟩
  · show (c - 0x10000) / 0x400 + 0xD800 = u; omega
  · show (c - 0x10000) % 0x400 + 0xDC00 = v; omega

theorem encode_small {u : Nat} (h : Nat.ble u 0xFFFF = true) (us : List Nat) : Prim.encode (u :: us) = u :: Prim.encode us := by rw [Prim.encode, h]

theorem encode_large {c : Nat} (h : Nat.ble c 0xFFFF = false) (us : List Nat) :
    Prim.encode (c :: us) = (Nat.div (c - 0x10000) 0x400 + 0xD800) :: (Nat.mod (c - 0x10000) 0x400 + 0xDC00) :: Prim.encode us := by rw [Prim.encode, h]

/-- UTF-16 gives the code units back that some code points were read from. -/
theorem encode_codePointsOf : ∀ us : List Nat, (∀ u ∈ us, u < 65536) → Prim.encode (Prim.codePointsOf us) = us
  | [], _ => rfl
  | [u], h => encode_small (by rw [Nat.ble_eq]; exact Nat.le_of_lt_succ (h u List.mem_cons_self)) []
  | u :: v :: us, h => by
    have hu : Nat.ble u 0xFFFF = true := by rw [Nat.ble_eq]; exact Nat.le_of_lt_succ (h u List.mem_cons_self)
    unfold Prim.codePointsOf
    simp only
    split
    · next pair =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at pair
      obtain ⟨h₁, h₂, h₃⟩ := surrogates pair.1 pair.2 rfl
      rw [encode_large h₁, h₂, h₃, encode_codePointsOf us fun w hw => h w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))]
    · rw [encode_small hu, encode_codePointsOf (v :: us) fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- Fewer code points, in the same order, have fewer code units, in the same order. -/
theorem encode_sublist {cs ds : List Nat} (h : cs.Sublist ds) : (Prim.encode cs).Sublist (Prim.encode ds) := by
  induction h with
  | slnil => exact .slnil
  | cons c _ ih =>
    rw [Prim.encode.eq_2 c]
    split
    · exact ih.cons _
    · exact (ih.cons _).cons _
  | cons_cons c _ ih =>
    rw [Prim.encode.eq_2 c, Prim.encode.eq_2 c]
    split
    · exact ih.cons_cons _
    · exact (ih.cons_cons _).cons_cons _

theorem trimStart_sublist (spaces : Chars) : ∀ cs : List Nat, (Prim.trimStart spaces cs).Sublist cs
  | [] => .slnil
  | c :: cs => by
    unfold Prim.trimStart
    split
    · exact (trimStart_sublist spaces cs).cons _
    · exact List.Sublist.refl _

theorem trimUnits_sublist (spaces : Chars) (side : Side) {us : List Nat} (h : ∀ u ∈ us, u < 65536) : (trimUnits spaces side us).Sublist us := by
  have back (cs : List Nat) : (Prim.trimStart spaces cs.reverse).reverse.Sublist cs := by
    have := List.reverse_sublist.2 (trimStart_sublist spaces cs.reverse)
    rwa [List.reverse_reverse] at this
  have := encode_codePointsOf us h
  unfold trimUnits
  generalize Prim.codePointsOf us = cs at this ⊢
  rw [← this]
  refine encode_sublist ?_
  cases side with
  | start => exact trimStart_sublist _ _
  | stop => exact back _
  | both => exact (back _).trans (trimStart_sublist _ _)

theorem strUnits_trimmed (side : Side) (s : M.Str) : M.strUnits (trimmed side s) = trimUnits M.unicode.spaceSeparators side (M.strUnits s) :=
  M.laws.strUnits_of _ fun u hu => M.laws.strUnits_lt s u ((trimUnits_sublist _ side (M.laws.strUnits_lt s)).subset hu)

/-- It is not longer. -/
theorem trimmed_length (side : Side) (s : M.Str) : M.strLength (trimmed side s) ≤ M.strLength s := by
  rw [M.laws.strLength_eq, M.laws.strLength_eq, strUnits_trimmed]
  exact (trimUnits_sublist _ side (M.laws.strUnits_lt s)).length_le

/-- The primitive gives it, where a String can be that long. -/
theorem trim_gives (E : Env M) (σ : M.Store) (w : Name) {s : M.Str} (h : M.strLength s ≤ M.limits.stringLength) :
    Prim.trim E [.str s, .enum w] σ = .ok (.str (trimmed (sideOf w) s)) σ := by
  have same : Prim.trim E [.str s, .enum w] σ = Prim.newString (trimUnits M.unicode.spaceSeparators (sideOf w) (M.strUnits s)) σ := by
    unfold sideOf
    by_cases h₁ : w = n%"start"
    · subst h₁; rfl
    · by_cases h₂ : w = n%"end"
      · subst h₂; rfl
      · have h₁ : Nat.beq w n%"start" = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h₁
        have h₂ : Nat.beq w n%"end" = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h₂
        unfold Prim.trim
        simp only [h₁, h₂]; rfl
  have fits : Prim.tooLong M (trimUnits M.unicode.spaceSeparators (sideOf w) (M.strUnits s)).length = none := by
    unfold Prim.tooLong
    rw [show Nat.ble (trimUnits M.unicode.spaceSeparators (sideOf w) (M.strUnits s)).length M.limits.stringLength = true by
      rw [Nat.ble_eq]
      refine Nat.le_trans (trimUnits_sublist _ _ (M.laws.strUnits_lt s)).length_le ?_
      rwa [← M.laws.strLength_eq]]
  rw [same]
  unfold Prim.newString Prim.stringOf
  rw [fits]; rfl

end Facts
