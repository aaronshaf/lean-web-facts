import EcmaEngine.Store
import Facts.Filling

/-!
# What a cell says of its properties

A cell of a small store can leave open what it has under some names (`Filling.unsaid`). Then the real cell can have such a property anywhere between the others, and nobody knows the order
of those that are said, either: an answer of a server with two fields can have them in either order. So where something is unsaid, two cells are compared by what each name gives. Where
all is said, they have the same properties in the same order (spec 025 FR2, spec 027 FR5).
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs

abbrev Props := List (Key sorts × Property sorts)

/-- The properties `qs` are `ps` with the unknowns filled in, for the cell at `r`. -/
structure SameProps (F : Filling sorts) (r : Ref) (ps qs : Props) : Prop where
  /-- Each name that is said gives the same, and so does each Symbol. -/
  found : ∀ k, isNamed (F.unsaid r) k = false → lookup Hashed.same (F.key k) qs = (lookup Hashed.same k ps).map F.property
  /-- No other Symbol is a key there. -/
  symbols : ∀ s q, (Key.sym s, q) ∈ qs → ∃ t p, (Key.sym t, p) ∈ ps ∧ F.addr t = s
  /-- Where all names are said, the order is the same, too. -/
  all : (∀ s, F.unsaid r s = false) → qs = ps.map fun p => (F.key p.1, F.property p.2)

section
variable {κ α : Type} [Hashed κ]

theorem is_same {a b : κ} : Hashed.same a b = true ↔ a = b := Hashed.same_iff a b

theorem lookup_mem {k : κ} {a : α} : ∀ {ps : List (κ × α)}, lookup Hashed.same k ps = some a → (k, a) ∈ ps
  | [], h => by cases h
  | (j, b) :: ps, h => by
    unfold lookup at h
    split at h
    · next e => cases h; rw [is_same.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_of_mem {k : κ} {a : α} : ∀ {ps : List (κ × α)}, (k, a) ∈ ps → ∃ b, lookup Hashed.same k ps = some b
  | [], h => by cases h
  | (j, b) :: ps, h => by
    unfold lookup
    split
    · exact ⟨b, rfl⟩
    · next e =>
      rcases List.mem_cons.1 h with h | h
      · cases h; rw [is_same.2 rfl] at e; cases e
      · exact lookup_of_mem h

theorem lookup_written {k j : κ} (a : α) : ∀ ps : List (κ × α), (j = k → lookup Hashed.same j (write Hashed.same k a ps) = some a) ∧
    (j ≠ k → lookup Hashed.same j (write Hashed.same k a ps) = lookup Hashed.same j ps)
  | [] => by
    simp only [write, lookup]
    cases e : Hashed.same j k with
    | true => exact ⟨fun _ => rfl, fun h => absurd (is_same.1 e) h⟩
    | false => exact ⟨fun h => absurd (is_same.2 h) (by rw [e]; exact Bool.false_ne_true), fun _ => rfl⟩
  | (i, b) :: ps => by
    have ih := lookup_written (k := k) (j := j) a ps
    simp only [write]
    cases e : Hashed.same k i with
    | true =>
      obtain rfl := is_same.1 e
      simp only [lookup]
      cases e' : Hashed.same j k with
      | true => exact ⟨fun _ => rfl, fun h => absurd (is_same.1 e') h⟩
      | false => exact ⟨fun h => absurd (is_same.2 h) (by rw [e']; exact Bool.false_ne_true), fun _ => rfl⟩
    | false =>
      simp only [lookup]
      cases e' : Hashed.same j i with
      | true =>
        obtain rfl := is_same.1 e'
        exact ⟨fun h => absurd (is_same.2 h.symm) (by rw [e]; exact Bool.false_ne_true), fun _ => rfl⟩
      | false => exact ih

theorem lookup_removed {k j : κ} : ∀ ps : List (κ × α), (j = k → lookup Hashed.same j (erase Hashed.same k ps) = none) ∧
    (j ≠ k → lookup Hashed.same j (erase Hashed.same k ps) = lookup Hashed.same j ps)
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | (i, b) :: ps => by
    have ih := lookup_removed (k := k) (j := j) ps
    simp only [erase]
    cases e : Hashed.same i k with
    | true =>
      obtain rfl := is_same.1 e
      refine ⟨ih.1, fun h => ?_⟩
      rw [ih.2 h]
      simp only [lookup]
      rw [show Hashed.same j i = false from Bool.eq_false_iff.2 fun e => h (is_same.1 e)]
    | false =>
      simp only [lookup]
      cases e' : Hashed.same j i with
      | true =>
        obtain rfl := is_same.1 e'
        exact ⟨fun h => absurd (is_same.2 h) (by rw [e]; exact Bool.false_ne_true), fun _ => rfl⟩
      | false => exact ih

end

namespace SameProps
variable {F G : Filling sorts} {r : Ref} {ps qs : Props}

theorem str_only {k : Key sorts} (h : ∀ s, k ≠ .sym s) : F.key k = k := by
  cases k with
  | str => rfl
  | sym s => exact absurd rfl (h s)

/-- A property is set here and there. -/
theorem set (h : SameProps F r ps qs) {k : Key sorts} (hk : F.sharesKey k = false) (p : Property sorts)
    (same : (∀ s, F.unsaid r s = false) → write Hashed.same (F.key k) (F.property p) (ps.map fun p => (F.key p.1, F.property p.2)) =
      (write Hashed.same k p ps).map fun p => (F.key p.1, F.property p.2)) :
    SameProps F r (write Hashed.same k p ps) (write Hashed.same (F.key k) (F.property p) qs) where
  found j hj := by
    by_cases e : j = k
    · rw [(lookup_written p ps).1 e, (lookup_written (F.property p) qs).1 (congrArg F.key e)]; rfl
    · rw [(lookup_written p ps).2 e, (lookup_written (F.property p) qs).2 fun c => e (F.key_inj hk c)]
      exact h.found j hj
  symbols s q hq := by
    by_cases e : Key.sym s = F.key k
    · cases k with
      | str => cases e
      | sym t =>
        have := (lookup_written (k := Key.sym t) (j := Key.sym t) p ps).1 rfl
        exact ⟨t, p, lookup_mem this, (Key.sym.inj e).symm⟩
    · obtain ⟨b, hb⟩ := lookup_of_mem hq
      rw [(lookup_written (F.property p) qs).2 e] at hb
      obtain ⟨t, p', hp', rfl⟩ := h.symbols s b (lookup_mem hb)
      obtain ⟨c, hc⟩ := lookup_of_mem hp'
      have ne : Key.sym t ≠ k := fun c => e (congrArg F.key c)
      exact ⟨t, c, lookup_mem ((lookup_written p ps).2 ne |>.trans hc), rfl⟩
  all ha := by rw [h.all ha]; exact same ha

/-- A property goes here and there. -/
theorem remove (h : SameProps F r ps qs) (alone : ∀ p ∈ ps, F.sharesKey p.1 = false) (k : Key sorts)
    (same : (∀ s, F.unsaid r s = false) → erase Hashed.same (F.key k) (ps.map fun p => (F.key p.1, F.property p.2)) =
      (erase Hashed.same k ps).map fun p => (F.key p.1, F.property p.2)) :
    SameProps F r (erase Hashed.same k ps) (erase Hashed.same (F.key k) qs) where
  found j hj := by
    by_cases e : j = k
    · rw [(lookup_removed ps).1 e, (lookup_removed qs).1 (congrArg F.key e)]; rfl
    · rw [(lookup_removed ps).2 e]
      by_cases e' : F.key j = F.key k
      · -- Such a key is a Symbol that can be at one address with others, and no cell has one.
        rw [(lookup_removed qs).1 e']
        cases hl : lookup Hashed.same j ps with
        | none => rfl
        | some a => exact absurd (F.key_inj (alone _ (lookup_mem hl)) e'.symm).symm e
      · rw [(lookup_removed qs).2 e']; exact h.found j hj
  symbols s q hq := by
    obtain ⟨b, hb⟩ := lookup_of_mem hq
    by_cases e : Key.sym s = F.key k
    · rw [(lookup_removed qs).1 e] at hb; cases hb
    · rw [(lookup_removed qs).2 e] at hb
      obtain ⟨t, p', hp', rfl⟩ := h.symbols s b (lookup_mem hb)
      obtain ⟨c, hc⟩ := lookup_of_mem hp'
      have ne : Key.sym t ≠ k := fun c => e (congrArg F.key c)
      exact ⟨t, c, lookup_mem ((lookup_removed ps).2 ne |>.trans hc), rfl⟩
  all ha := by rw [h.all ha]; exact same ha

/-! ### One side alone, under a name of which nothing is said -/

section
variable {s : Text} (hs : F.unsaid r s = true)
include hs

theorem said_ne {k : Key sorts} (hk : isNamed (F.unsaid r) k = false) : k ≠ .str s := by
  rintro rfl
  rw [show isNamed (S := sorts) (F.unsaid r) (.str s) = F.unsaid r s from rfl, hs] at hk
  cases hk

theorem key_ne {k : Key sorts} (hk : isNamed (F.unsaid r) k = false) : F.key k ≠ .str s := by
  cases k with
  | str t => exact said_ne hs hk
  | sym t => exact nofun

theorem setLeft (h : SameProps F r ps qs) (p : Property sorts) : SameProps F r (write Hashed.same (.str s) p ps) qs where
  found j hj := by rw [(lookup_written p ps).2 (said_ne hs hj)]; exact h.found j hj
  symbols s' q hq := by
    obtain ⟨t, p', hp', e⟩ := h.symbols s' q hq
    obtain ⟨c, hc⟩ := lookup_of_mem hp'
    exact ⟨t, c, lookup_mem (((lookup_written (k := Key.str s) (j := Key.sym t) p ps).2 (fun c => by cases c)).trans hc), e⟩
  all ha := by rw [ha s] at hs; cases hs

theorem setRight (h : SameProps F r ps qs) (p : Property sorts) : SameProps F r ps (write Hashed.same (.str s) p qs) where
  found j hj := by rw [(lookup_written p qs).2 (key_ne hs hj)]; exact h.found j hj
  symbols s' q hq := by
    obtain ⟨b, hb⟩ := lookup_of_mem hq
    rw [(lookup_written (k := Key.str s) (j := Key.sym s') p qs).2 (fun c => by cases c)] at hb
    exact h.symbols s' b (lookup_mem hb)
  all ha := by rw [ha s] at hs; cases hs

theorem removeRight (h : SameProps F r ps qs) : SameProps F r ps (erase Hashed.same (.str s) qs) where
  found j hj := by rw [(lookup_removed qs).2 (key_ne hs hj)]; exact h.found j hj
  symbols s' q hq := by
    obtain ⟨b, hb⟩ := lookup_of_mem hq
    rw [(lookup_removed (k := Key.str s) (j := Key.sym s') qs).2 (fun c => by cases c)] at hb
    exact h.symbols s' b (lookup_mem hb)
  all ha := by rw [ha s] at hs; cases hs

end

/-! ### Other fillings -/

theorem isNamed_less {names names' : Text → Bool} (h : ∀ s, names s = true → names' s = true) {k : Key sorts} (hk : isNamed (S := sorts) names' k = false) :
    isNamed (S := sorts) names k = false := by
  cases k with
  | sym => rfl
  | str s =>
    cases hn : names s with
    | false => exact hn
    | true => rw [show isNamed (S := sorts) names' (.str s) = names' s from rfl, h s hn] at hk; cases hk

/-- A filling that does the same with these properties, and says no more of names. -/
theorem of_less (h : SameProps F r ps qs) (less : ∀ s, F.unsaid r s = true → G.unsaid r s = true) (key : ∀ p ∈ ps, F.key p.1 = G.key p.1)
    (property : ∀ p ∈ ps, F.property p.2 = G.property p.2) (alone : ∀ p ∈ ps, G.sharesKey p.1 = false) : SameProps G r ps qs where
  found k hk := by
    have hf := h.found k (isNamed_less less hk)
    cases hl : lookup Hashed.same k ps with
    | some a =>
      have hm := lookup_mem hl
      rw [hl, Option.map_some] at hf
      rw [← key _ hm, hf, Option.map_some]
      exact congrArg some (property _ hm)
    | none =>
      rw [Option.map_none]
      cases k with
      | str s => rw [hl] at hf; exact hf
      | sym t =>
        cases hq : lookup Hashed.same (G.key (.sym t)) qs with
        | none => rfl
        | some a =>
          obtain ⟨u, p, hp, e⟩ := h.symbols (G.addr t) a (lookup_mem hq)
          have e : G.key (.sym t) = G.key (.sym u) := congrArg Key.sym (e.symm.trans (Key.sym.inj (key _ hp)))
          cases G.key_inj (alone _ hp) e
          obtain ⟨b, hb⟩ := lookup_of_mem hp
          rw [hl] at hb; cases hb
  symbols s q hq := by
    obtain ⟨t, p, hp, rfl⟩ := h.symbols s q hq
    exact ⟨t, p, hp, (Key.sym.inj (key _ hp)).symm⟩
  all ha := by
    have all (s : Text) : F.unsaid r s = false := by
      cases hs : F.unsaid r s with
      | false => rfl
      | true => have := ha s; rw [less s hs] at this; cases this
    rw [h.all all]
    exact List.map_congr_left fun p hp => by rw [key p hp, property p hp]

/-- No properties. -/
theorem none : SameProps F r [] [] where
  found _ _ := rfl
  symbols _ _ h := by cases h
  all _ := rfl

/-- One filling after the other. -/
theorem comp {H : Filling sorts} {rs : Props} (h : SameProps F r ps qs) (h' : SameProps G (F.addr r) qs rs) (key : ∀ k : Key sorts, H.key k = G.key (F.key k))
    (property : ∀ p : Property sorts, H.property p = G.property (F.property p)) (unsaid : ∀ s, H.unsaid r s = (F.unsaid r s || G.unsaid (F.addr r) s)) : SameProps H r ps rs where
  found k hk := by
    have both : isNamed (S := sorts) (F.unsaid r) k = false ∧ isNamed (S := sorts) (G.unsaid (F.addr r)) (F.key k) = false := by
      cases k with
      | sym => exact ⟨rfl, rfl⟩
      | str s => exact Bool.or_eq_false_iff.1 ((unsaid s).symm.trans hk)
    rw [key, h'.found _ both.2, h.found _ both.1, Option.map_map]
    exact congrArg (Option.map · _) (funext fun p => (property p).symm)
  symbols s q hq := by
    obtain ⟨t, p, hp, rfl⟩ := h'.symbols s q hq
    obtain ⟨u, p', hp', rfl⟩ := h.symbols t p hp
    exact ⟨u, p', hp', Key.sym.inj (key (.sym u))⟩
  all ha := by
    have both (s : Text) := Bool.or_eq_false_iff.1 ((unsaid s).symm.trans (ha s))
    rw [h'.all fun s => (both s).2, h.all fun s => (both s).1, List.map_map]
    exact List.map_congr_left fun p _ => by rw [key, property]; rfl

/-- The properties as they are. -/
theorem itself (key : ∀ k : Key sorts, F.key k = k) (property : ∀ p : Property sorts, F.property p = p) : SameProps F r ps ps where
  found k _ := by rw [key]; cases lookup Hashed.same k ps <;> simp only [Option.map_none, Option.map_some, property]
  symbols s q hq := ⟨s, q, hq, Key.sym.inj (key (.sym s))⟩
  all _ := by simp only [key, property]; exact (List.map_id' ps).symm

end SameProps

end Facts.Exact
