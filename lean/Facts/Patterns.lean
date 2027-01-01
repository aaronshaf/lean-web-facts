import Facts.Lists

/-!
# Primitives on patterns and Parse Nodes, with unknowns

CharSets, what the Unicode Character Database says about them, the characters of a text, and the nodes around a Parse Node (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## CharSets -/

theorem charSetElement_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {s : List Nat} (hs : Prim.charSetElement σ v = some s) :
    Prim.charSetElement τ (F.val v) = some s := by
  unfold Prim.charSetElement at hs
  split at hs
  · exact hs
  · next r => simp only [Filling.val, Prim.charSetElement, h.elems r hR, natsOf_sound hs]
  · cases hs

theorem charSetOf_sound (h : Fills M F R) (hR : R σ τ) : ∀ {vs : List (Value M)} {A : CharSet}, Prim.charSetOf σ vs = some A → Prim.charSetOf τ (vs.map F.val) = some A
  | [], _, hA => hA
  | v :: vs, A, hA => by
    unfold Prim.charSetOf at hA
    split at hA
    · next hv hs => simp only [List.map_cons, Prim.charSetOf, charSetElement_sound h hR hv, charSetOf_sound h hR hs]; exact hA
    · cases hA

theorem charSetElement_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (v : Value M) : Prim.charSetElement τ (F.val v) = Prim.charSetElement σ v := by
  cases v with
  | list r => simp only [Filling.val, Prim.charSetElement, h.elems r hR, natsOf_both both]
  | sym r => rw [F.both_sym both]; rfl
  | real x => rw [F.both_real both]; rfl
  | math x => cases x with
    | int n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem charSetOf_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) : ∀ vs : List (Value M), Prim.charSetOf τ (vs.map F.val) = Prim.charSetOf σ vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, Prim.charSetOf, charSetElement_both h hR both v, charSetOf_both h hR both vs]

/-- Lists of natural numbers, each a new one. -/
theorem newLists_alike (h : Fills M F R) : ∀ (ss : List (List Nat)) {σ τ : M.Store}, R σ τ →
    (Prim.newLists ss τ).1 = (Prim.newLists ss σ).1.map F.val ∧ R (Prim.newLists ss σ).2 (Prim.newLists ss τ).2
  | [], _, _, hR => ⟨rfl, hR⟩
  | s :: ss, σ, τ, hR => by
    have hr := h.alloc_ref n%"List" [] hR
    have hs := h.setElems (M.alloc σ n%"List" []).1 (s.map Prim.nat) (h.alloc n%"List" [] hR) (h.alloc_alone n%"List" [] hR)
    rw [← hr, List.map_map, show F.val ∘ Prim.nat = (Prim.nat : Nat → Value M) from rfl] at hs
    have ih := newLists_alike h ss hs
    refine ⟨?_, ih.2⟩
    show Val.list (M.alloc τ n%"List" []).1 :: (Prim.newLists ss _).1 = _ :: _
    exact congr (congrArg _ (congrArg Val.list hr)) ih.1

theorem listOfLists_alike (h : Fills M F R) (hR : R σ τ) (ss : List (List Nat)) : Alike F R F.val (Prim.listOfLists ss σ) (Prim.listOfLists ss τ) := by
  have hl := newLists_alike h ss hR
  show Alike F R F.val (Prim.newList (Prim.newLists ss σ).1 (Prim.newLists ss σ).2) (Prim.newList (Prim.newLists ss τ).1 (Prim.newLists ss τ).2)
  rw [hl.1]
  exact newList_alike h hl.2 _

/-! ## Names of the Unicode Character Database -/

theorem nameOf_sound (h : Fills M F R) (hR : R σ τ) {v : Value M} {n : Name} (hn : Prim.nameOf σ v = some n) : Prim.nameOf τ (F.val v) = some n := by
  unfold Prim.nameOf at hn ⊢
  split at hn
  · next hc => rw [codePointsVal_sound h hR hc]; exact hn
  · cases hn

theorem nameOf_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (v : Value M) : Prim.nameOf τ (F.val v) = Prim.nameOf σ v := by
  unfold Prim.nameOf; rw [codePointsVal_both h hR both]

theorem canonicalValue_both (h : Fills M F R) (hR : R σ τ) (both : F.both = true) (p v : Value M) :
    Prim.canonicalValue τ (F.val p) (F.val v) = Prim.canonicalValue σ p v := by
  unfold Prim.canonicalValue; rw [nameOf_both h hR both, nameOf_both h hR both]

theorem canonicalValue_sound (h : Fills M F R) (hR : R σ τ) {p v : Value M} {c : Name} (hc : Prim.canonicalValue σ p v = some c) :
    Prim.canonicalValue τ (F.val p) (F.val v) = some c := by
  unfold Prim.canonicalValue at hc ⊢
  split at hc
  · next hp hv => rw [nameOf_sound h hR hp, nameOf_sound h hR hv]; exact hc
  · cases hc

namespace Prims

theorem charSet : Follows (M := M) Prim.charSet := by
  intro F R h E σ τ hR args hk
  unfold Prim.charSet
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    split
    · next hA => rw [charSetOf_sound h hR hA]; exact .ok hR
    · next hn => exact .fail fun both => by rw [charSetOf_both h hR both, hn]; failed
  · exact .fail

theorem onlyElement : Follows (M := M) Prim.onlyElement := by
  intro F R h E σ τ hR args hk
  unfold Prim.onlyElement
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact newNats_alike h hR _
    · exact .fail
  · exact .fail

theorem stringsByLength : Follows (M := M) Prim.stringsByLength := by
  intro F R h E σ τ hR args hk
  unfold Prim.stringsByLength
  split
  · exact listOfLists_alike h hR _
  · exact .fail

theorem charSetElements : Follows (M := M) Prim.charSetElements := by
  intro F R h E σ τ hR args hk
  unfold Prim.charSetElements
  split
  · exact listOfLists_alike h hR _
  · exact .fail

theorem extraWordCharacters : Follows (M := M) Prim.extraWordCharacters := by
  intro F R h E σ τ hR args hk
  unfold Prim.extraWordCharacters
  split
  · next rer A =>
    simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · next hf => rw [flagsOf_sound h hR hf]; exact .ok hR
    · exact .fail
  · exact .fail

theorem canonicalPropertyValue : Follows (M := M) Prim.canonicalPropertyValue := by
  intro F R h E σ τ hR args hk
  unfold Prim.canonicalPropertyValue
  split
  · simp only [List.map_cons, List.map_nil]
    split
    · next hc => rw [canonicalValue_sound h hR hc]; exact .ok hR
    · next hn => exact .fail fun both => by rw [canonicalValue_both h hR both, hn]; failed
  · exact .fail

theorem charactersWithProperty : Follows (M := M) Prim.charactersWithProperty := by
  intro F R h E σ τ hR args hk
  unfold Prim.charactersWithProperty
  split
  · simp only [List.map_cons, List.map_nil]
    split
    · next hn hc =>
      rw [nameOf_sound h hR hn, canonicalValue_sound h hR hc]
      simp only
      split
      · exact .ok hR
      · exact .fail
    · next hn =>
      refine .fail fun both => ?_
      rw [nameOf_both h hR both, canonicalValue_both h hR both]
      split
      · next h₁ h₂ => exact absurd h₂ (hn _ _ h₁)
      · failed
  · exact .fail

theorem elementsWithProperty : Follows (M := M) Prim.elementsWithProperty := by
  intro F R h E σ τ hR args hk
  unfold Prim.elementsWithProperty
  split
  · simp only [List.map_cons, List.map_nil]
    split
    · next hn =>
      rw [nameOf_sound h hR hn]
      simp only
      split
      · exact .ok hR
      · exact .fail
    · next hn => exact .fail fun both => by rw [nameOf_both h hR both, hn]; failed
  · exact .fail

theorem characterIndex : Follows (M := M) Prim.characterIndex := by
  intro F R h E σ τ hR args hk
  unfold Prim.characterIndex
  split
  · next r unit =>
    simp only [List.map_cons, List.map_nil, Filling.val, Prim.indexIn, charactersOf, h.elems r hR]
    cases hn : natsOf (M.elems σ r) with
    | none => exact .fail fun both => by rw [natsOf_both both, hn]; failed
    | some cs => rw [natsOf_sound hn]; exact .ok hR
  · exact .fail

theorem closest : Follows (M := M) Prim.closest := by
  intro F R h E σ τ hR args hk
  unfold Prim.closest
  split
  · next r t n =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    rcases names_or (F := F) (M.elems σ r) with e | ⟨nb, e⟩ <;> rw [e]
    · split
      · exact closestOf_alike h hR _ t n
      · exact .fail
    · exact .fail
  · exact .fail

theorem emptyNode : Follows (M := M) Prim.emptyNode := by
  intro F R h E σ τ hR args hk
  unfold Prim.emptyNode
  split
  · next alt =>
    have hr := h.alloc_ref n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] hR
    have hs := h.setField (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 n%"Root"
      (.node (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 (.node 0 alt 0 false 0 0 [] []))
      (h.alloc n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] hR) (h.alloc_alone n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] hR)
    have hn := Alike.ok (F := F) (to := F.val) (a := Val.node (M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))]).1 (.node 0 alt 0 false 0 0 [] [])) hs
    simp only [Filling.val, ← hr] at hn
    exact hn
  · exact .fail

end Prims

end Facts
