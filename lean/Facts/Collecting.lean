import Facts.Evaluate

/-!
# Collecting garbage

An engine can take what nothing in use refers to out of the places that hold it weakly (§9.9, `Ecma.Machine.Garbage`). With unknowns it takes what the search of `Facts.Garbage`
finds: what the machine takes with any values in their place, each thing where it is there (spec 020 FR8). Where an unknown that can be an object would have to be looked at, it stops.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-! ## Taking it -/

/-- Empties the entries whose key is taken, when it is known of each key whether it is (`Garbage.emptyEntries`). -/
def Knowledge.emptyEntries (K : Knowledge M.toSorts) (isTaken : Value M → Bool) : List Ref → M.Store → Option M.Store
  | [], σ => some σ
  | p :: ps, σ => match K.sees (M.field σ p n%"Key") with
    | true => K.emptyEntries isTaken ps (match isTaken (M.field σ p n%"Key") with
      | true => Garbage.emptyField p n%"Value" (Garbage.emptyField p n%"Key" σ)
      | false => σ)
    | false => none

/-- Whether all addresses in a WeakSet are known. -/
def Knowledge.seesSet (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"WeakSetData") && K.seesAll (Garbage.elemsOf σ (M.field σ r n%"WeakSetData"))

/-- Takes what is taken out of the places that hold it weakly, at each of some addresses (`Garbage.take`). -/
def Knowledge.take (K : Knowledge M.toSorts) (isTaken : Value M → Bool) : List Ref → M.Store → Option M.Store
  | [], σ => some σ
  | r :: rs, σ => match K.sees (M.field σ r n%"WeakRefTarget") && K.seesEntries σ r && K.seesSet (Garbage.emptyTarget isTaken r σ) r with
    | true => match K.emptyEntries isTaken (K.entriesOf σ r) (Garbage.emptySet isTaken r (Garbage.emptyTarget isTaken r σ)) with
      | some σ => K.take isTaken rs σ
      | none => none
    | false => none

/-- Whether something is a FinalizationRegistry with a cell about something that is taken (`Garbage.hasTaken`). -/
def Knowledge.hasTaken (K : Knowledge M.toSorts) (σ : M.Store) (isTaken : Value M → Bool) (r : Ref) : Bool :=
  (K.refsOfList (Garbage.elemsOf σ (M.field σ r n%"Cells"))).any fun c => isTaken (M.field σ c n%"WeakRefTarget")

/-- Whether it is known what its cells are about. -/
def Knowledge.seesCells (K : Knowledge M.toSorts) (σ : M.Store) (r : Ref) : Bool :=
  K.sees (M.field σ r n%"Cells") && K.seesAll (Garbage.elemsOf σ (M.field σ r n%"Cells")) &&
    (K.refsOfList (Garbage.elemsOf σ (M.field σ r n%"Cells"))).all fun c => K.sees (M.field σ c n%"WeakRefTarget")

/-- Which of `chosen` can be taken together (`Garbage.together`). -/
def Knowledge.together (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (Garbage.Taking M) :=
  match K.garbage home σ roots with
  | none => none
  | some vs =>
    let asked := Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)
    match K.seesAll vs && K.seesAll chosen with
    | false => none
    | true => match K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
      | none => none
      | some f => some { holders := f.holders.reverse, isTaken := fun v => K.hasAny asked v && !K.hasAny f.marks v }

/-- Takes what can be taken of `chosen` (`Garbage.collect`). -/
def Knowledge.collect (K : Knowledge M.toSorts) (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) : Option (List Ref × M.Store) :=
  match K.together home σ roots chosen with
  | none => none
  | some t => match t.holders.all (K.seesCells σ), K.take t.isTaken t.holders σ with
    | true, some σ' => some (t.holders.filter (K.hasTaken σ t.isTaken), σ')
    | _, _ => none

theorem emptyField_keeps (h : Fills M F R) (hR : R σ τ) (r : Ref) (f : Name) : R (Garbage.emptyField r f σ) (Garbage.emptyField (F.addr r) f τ) := by
  unfold Garbage.emptyField
  rw [h.kind r hR]
  cases M.kind σ r with
  | none => exact hR
  | some _ => exact h.setField r f Garbage.empty hR

section
variable {isTaken isTaken' : Value M → Bool} (ht : ∀ v, K.sees v = true → isTaken' (F.val v) = isTaken v)
include ht

theorem emptyTarget_keeps (h : Fills M F R) (hR : R σ τ) {r : Ref} (hs : K.sees (M.field σ r n%"WeakRefTarget") = true) :
    R (Garbage.emptyTarget isTaken r σ) (Garbage.emptyTarget isTaken' (F.addr r) τ) := by
  unfold Garbage.emptyTarget
  rw [h.field r _ hR, ht _ hs]
  cases isTaken (M.field σ r n%"WeakRefTarget") with
  | true => exact emptyField_keeps h hR r _
  | false => exact hR

theorem emptyMembers_map : ∀ {vs : List (Value M)}, K.seesAll vs = true → Garbage.emptyMembers isTaken' (vs.map F.val) = (Garbage.emptyMembers isTaken vs).map F.val
  | [], _ => rfl
  | v :: vs, hs => by
    obtain ⟨hv, hs⟩ := seesAll_cons hs
    simp only [List.map_cons, Garbage.emptyMembers, ht v hv, emptyMembers_map hs]
    cases isTaken v <;> rfl

theorem emptySet_keeps (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hs : K.seesSet σ r = true) : R (Garbage.emptySet isTaken r σ) (Garbage.emptySet isTaken' (F.addr r) τ) := by
  unfold Knowledge.seesSet at hs
  unfold Garbage.emptySet
  rw [h.field r _ hR]
  revert hs
  cases M.field σ r n%"WeakSetData" with
  | list l =>
    intro hs
    have hs : K.seesAll (M.elems σ l) = true := (Bool.and_eq_true_iff.1 hs).2
    simp only [Filling.val, h.elems l hR, h.kind l hR, List.any_map, emptyMembers_map ht hs]
    rw [show (M.elems σ l).any (isTaken' ∘ F.val) = (M.elems σ l).any isTaken from any_eq fun v hv => ht v (seesAll_mem hs v hv)]
    cases (M.elems σ l).any isTaken with
    | false => exact hR
    | true => cases M.kind σ l with
      | none => exact hR
      | some _ => exact h.setElems l _ hR
  | sym s => intro _; obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang s; rw [e]; cases w <;> first | (cases hw; done) | exact hR
  | real x => intro hs; rcases F.real_cases (sees_hides hF (v := .real x) (Bool.and_eq_true_iff.1 hs).1) with e | ⟨_, e⟩ <;> rw [e] <;> exact hR
  | _ => exact fun _ => hR

theorem emptyEntries_keeps (h : Fills M F R) : ∀ {ps : List Ref} {σ τ σ' : M.Store}, R σ τ → K.emptyEntries isTaken ps σ = some σ' →
    R σ' (Garbage.emptyEntries isTaken' (ps.map F.addr) τ)
  | [], _, _, _, hR, hs => by cases hs; exact hR
  | p :: ps, σ, τ, _, hR, hs => by
    unfold Knowledge.emptyEntries at hs
    split at hs
    case h_2 => cases hs
    next hv =>
    simp only [List.map_cons, Garbage.emptyEntries]
    refine emptyEntries_keeps h ?_ hs
    rw [h.field p _ hR, ht _ hv]
    cases isTaken (M.field σ p n%"Key") with
    | true => exact emptyField_keeps h (emptyField_keeps h hR p _) p _
    | false => exact hR

theorem take_keeps (h : Fills M F R) (hF : F.Knows K) : ∀ {rs : List Ref} {σ τ σ' : M.Store}, R σ τ → K.take isTaken rs σ = some σ' → R σ' (Garbage.take isTaken' (rs.map F.addr) τ)
  | [], _, _, _, hR, hs => by cases hs; exact hR
  | r :: rs, σ, τ, _, hR, hs => by
    unfold Knowledge.take at hs
    split at hs
    case h_2 => cases hs
    next seen =>
    simp only [Bool.and_eq_true] at seen
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := seen
    split at hs
    case h_2 => cases hs
    next he =>
    simp only [List.map_cons, Garbage.take, entriesOf_val h hF hR h₂]
    exact take_keeps h hF (emptyEntries_keeps ht h (emptySet_keeps ht h hF (emptyTarget_keeps ht h hR h₁) h₃) he) hs

theorem hasTaken_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {r : Ref} (hs : K.seesCells σ r = true) : Garbage.hasTaken τ isTaken' (F.addr r) = K.hasTaken σ isTaken r := by
  simp only [Knowledge.seesCells, Bool.and_eq_true] at hs
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hs
  unfold Garbage.hasTaken Knowledge.hasTaken
  rw [h.field r _ hR, elemsOf_val h hF hR h₁, refsOfList_val hF h₂, List.any_map]
  refine any_eq fun c hc => ?_
  show isTaken' (M.field τ (F.addr c) n%"WeakRefTarget") = _
  rw [h.field c _ hR, ht _ (List.all_eq_true.1 h₃ c hc)]

end

/-- What is taken is the same, each thing where it is. -/
structure TakingFilled (F : Filling M.toSorts) (K : Knowledge M.toSorts) (t t' : Garbage.Taking M) : Prop where
  holders : t'.holders = t.holders.map F.addr
  isTaken : ∀ v, K.sees v = true → t'.isTaken (F.val v) = t.isTaken v

theorem together_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {t : Garbage.Taking M}
    (hs : K.together home σ roots chosen = some t) : ∃ t', Garbage.together home τ (roots.map F.addr) (chosen.map F.val) = some t' ∧ TakingFilled F K t t' := by
  unfold Knowledge.together at hs
  unfold Garbage.together
  cases hg : K.garbage home σ roots with
  | none => rw [hg] at hs; cases hs
  | some vs =>
    rw [hg] at hs
    rw [garbage_filled h hF hR home roots hg]
    simp only at hs ⊢
    split at hs
    · cases hs
    next seen =>
    obtain ⟨sv, sc⟩ := Bool.and_eq_true_iff.1 seen
    have ha : MarksFilled F (Garbage.Marks.addAll (K.refsOfList chosen) (.new σ)) (Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ)) := by
      rw [refsOfList_val hF sc]
      exact (MarksFilled.new σ τ).addAll _
    revert ha
    generalize Garbage.Marks.addAll (K.refsOfList chosen) (.new σ) = asked at hs
    generalize Garbage.Marks.addAll (Val.refsOfList (chosen.map F.val)) (.new τ) = asked'
    intro ha
    have hv : (vs.map F.val).filter (fun v => !asked'.hasAny v) = (vs.filter fun v => !K.hasAny asked v).map F.val := by
      rw [List.filter_map]
      exact congrArg (List.map F.val) (List.filter_congr fun v hv => congrArg not (ha.hasAny hF (seesAll_mem sv v hv)))
    rw [hv, addRefsOfList_val hF (seesAll_of fun v hv => seesAll_mem sv v (List.mem_filter.1 hv).1)]
    cases hr : K.reached home σ (K.addRefsOfList (vs.filter fun v => !K.hasAny asked v) roots) with
    | none => rw [hr] at hs; cases hs
    | some f =>
      rw [hr] at hs
      cases hs
      obtain ⟨f', hf', hm, hh⟩ := reached_filled h hF hR home _ hr
      rw [hf']
      refine ⟨_, rfl, ?_, fun v hs => ?_⟩
      · show f'.holders.reverse = _
        rw [hh, List.map_reverse]
      · show (asked'.hasAny (F.val v) && !f'.marks.hasAny (F.val v)) = (K.hasAny asked v && !K.hasAny f.marks v)
        rw [ha.hasAny hF hs, hm.hasAny hF hs]

theorem collect_filled (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (home : Name) (roots : List Ref) (chosen : List (Value M)) {registries : List Ref} {σ' : M.Store}
    (hs : K.collect home σ roots chosen = some (registries, σ')) :
    ∃ τ', Garbage.collect home τ (roots.map F.addr) (chosen.map F.val) = some (registries.map F.addr, τ') ∧ R σ' τ' := by
  unfold Knowledge.collect at hs
  unfold Garbage.collect
  cases hg : K.together home σ roots chosen with
  | none => rw [hg] at hs; cases hs
  | some t =>
    rw [hg] at hs
    simp only at hs
    split at hs <;> cases hs
    next seen ht =>
    obtain ⟨t', ht', hh, hi⟩ := together_filled h hF hR home roots chosen hg
    rw [ht', Option.map_some, hh]
    refine ⟨_, congrArg (fun l => some (l, _)) ?_, take_keeps hi h hF hR ht⟩
    rw [List.filter_map]
    exact congrArg (List.map F.addr) (List.filter_congr fun r hr => hasTaken_eq hi h hF hR (List.all_eq_true.1 seen r hr))

/-- Takes what was chosen of the garbage, where some values are not known (`Act.takeGarbage`). -/
def Knowledge.takeGarbage (K : Knowledge M.toSorts) (E : Env M) (vs : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match vs, M.field σ E.agent n%"Signifier" with
  | [.list chosen, .list held, .list registries], .enum home => match E.callers.all K.seesFrame && K.seesAll (M.elems σ held) with
    | true => match K.collect home σ (K.roots E.callers cx E.agent ++ K.refsOfList (M.elems σ held)) (M.elems σ chosen) with
      | some (fgs, σ) => .ok (M.setElems σ registries (M.elems σ registries ++ fgs.map .obj)) cx
      | none => .fail unknownFault σ
    | false => .fail unknownFault σ
  | _, _ => .fail unknownFault σ

/-- spec 020 FR8: garbage is taken with unknowns as it is with any values in their place. -/
theorem takeGarbage_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (vs : List (Value M)) (cx : List Ref) :
    AlikeA F R (K.takeGarbage E vs σ cx) (Act.takeGarbage (F.env E) (vs.map F.val) τ (cx.map F.addr)) := by
  unfold Knowledge.takeGarbage
  split
  · next chosen held registries home hs =>
    split
    case h_2 => exact .fail
    next seen =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 seen
    split
    · next fgs σ' hg =>
      obtain ⟨τ', hg', hR'⟩ := collect_filled h hF hR home _ _ hg
      rw [List.map_append, ← refsOfList_val hF h₂, ← roots_val hF h₁, ← h.elems held hR, ← h.elems chosen hR] at hg'
      have hs' : M.field τ (F.env E).agent n%"Signifier" = .enum home := (h.field _ _ hR).trans (by rw [hs]; rfl)
      simp only [List.map_cons, List.map_nil, Filling.val, Act.takeGarbage, hs']
      rw [show Garbage.collect home τ (Garbage.roots (F.env E).callers (cx.map F.addr) (F.env E).agent ++ Val.refsOfList (M.elems τ (F.addr held))) (M.elems τ (F.addr chosen)) = _ from hg']
      have := h.setElems registries (M.elems σ' registries ++ fgs.map .obj) hR'
      rw [List.map_append, ← h.elems registries hR', List.map_map] at this
      simp only [List.map_map]
      exact .ok this
    · exact .fail
  · exact .fail

end Facts
