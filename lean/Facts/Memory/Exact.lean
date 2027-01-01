import EcmaEngine.Answers
import Facts.Memory.Touches

/-!
# The cells of the exact store

Each operation of lean-web's store changes the cell that it is about, and no other one (`exact_cells`).
-/

namespace Facts.Memory

open Ecma Ecma.Machine EcmaEngine

/-! ## Lists of pairs -/

section
variable {κ α : Type} {same : κ → κ → Bool}

theorem mem_write {k : κ} {v : α} : ∀ {ps : List (κ × α)} {q : κ × α}, q ∈ write same k v ps → q ∈ ps ∨ q.2 = v ∧ (q.1 = k ∨ ∃ w, (q.1, w) ∈ ps)
  | [], q, h => by cases List.mem_singleton.1 h; exact .inr ⟨rfl, .inl rfl⟩
  | (j, w) :: ps, q, h => by
    rw [write] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨rfl, .inr ⟨w, .head _⟩⟩
      · exact .inl (.tail _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (.head _)
      · exact (mem_write h).imp (.tail _) fun ⟨hv, hk⟩ => ⟨hv, hk.imp id fun ⟨w, hw⟩ => ⟨w, .tail _ hw⟩⟩

theorem mem_erase {k : κ} : ∀ {ps : List (κ × α)} {q : κ × α}, q ∈ erase same k ps → q ∈ ps
  | [], _, h => h
  | (j, w) :: ps, q, h => by
    rw [erase] at h
    split at h
    · exact .tail _ (mem_erase h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (mem_erase h)

end

variable {p : Profile} {answers : Answers}

/-- A cell of the exact store, as the operations show it. -/
def shown (c : EcmaEngine.Cell) : Memory.Cell (withAnswers p answers) :=
  { kind := c.kind, fields := c.fields, elems := c.elems.toList, props := c.props.toList, bindings := c.bindings.toList, suspended := c.suspended }

theorem cellAt_exact (σ : EcmaEngine.Store) (r : Ref) : cellAt (M := withAnswers p answers) σ r = (σ.cell? r).map shown := by
  show ((EcmaEngine.Store.kind σ r).map fun k => (_ : Memory.Cell (withAnswers p answers))) = _
  unfold EcmaEngine.Store.kind
  cases h : EcmaEngine.Store.cell? σ r with
  | none => rfl
  | some c =>
    simp only [Option.map_some, shown]
    have hf : (withAnswers p answers).fields σ r = c.fields := by show EcmaEngine.Store.fields σ r = _; unfold EcmaEngine.Store.fields; rw [h]
    have he : (withAnswers p answers).elems σ r = c.elems.toList := by show (EcmaEngine.Store.elems σ r).toList = _; unfold EcmaEngine.Store.elems; rw [h]
    have hp : (withAnswers p answers).props σ r = c.props.toList := by show (EcmaEngine.Store.props σ r).toList = _; unfold EcmaEngine.Store.props; rw [h]
    have hb : (withAnswers p answers).bindings σ r = c.bindings.toList := by show (EcmaEngine.Store.bindings σ r).toList = _; unfold EcmaEngine.Store.bindings; rw [h]
    have hs : (withAnswers p answers).suspended σ r = c.suspended := by show EcmaEngine.Store.suspended σ r = _; unfold EcmaEngine.Store.suspended; rw [h]
    rw [hf, he, hp, hb, hs]

theorem cellAt_change {f : EcmaEngine.Cell → EcmaEngine.Cell} {g : Memory.Cell (withAnswers p answers) → Memory.Cell (withAnswers p answers)} (h : ∀ c, shown (f c) = g (shown c))
    (σ : EcmaEngine.Store) (r r' : Ref) :
    cellAt (M := withAnswers p answers) (σ.change f r) r' = if r' = r then (cellAt (M := withAnswers p answers) σ r').map g else cellAt (M := withAnswers p answers) σ r' := by
  refine (cellAt_exact (σ.change f r) r').trans ?_
  rw [EcmaEngine.Store.cell?_change]
  have hc := cellAt_exact (p := p) (answers := answers) σ r'
  split
  · refine .trans ?_ (congrArg (Option.map g) hc).symm
    rw [Option.map_map, Option.map_map]; exact congrArg (Option.map · _) (funext h)
  · exact hc.symm

theorem elems_eq (c : EcmaEngine.Cell) {vs ws : List (Val sorts)} (h : vs = ws) :
    ({ shown c with elems := vs } : Memory.Cell (withAnswers p answers)) = { shown c with elems := ws } := by rw [h]

variable (p : Profile) (answers : Answers)

/-- spec 026 FR1: each operation of the exact store changes one cell. -/
theorem exact_cells : CellLaws (withAnswers p answers) where
  keys _ _ := rfl
  bindings_none σ r h := by
    change EcmaEngine.Store.kind σ r = none at h
    show (EcmaEngine.Store.bindings σ r).toList = []
    unfold EcmaEngine.Store.kind at h
    unfold EcmaEngine.Store.bindings
    split at h
    · cases h
    · rfl
  alloc_new σ k fs := (cellAt_exact (p := p) (answers := answers) σ _).trans (congrArg (Option.map _) (EcmaEngine.Store.cell?_new σ _))
  alloc σ k fs r := by
    refine (cellAt_exact (p := p) (answers := answers) _ r).trans ?_
    refine (congrArg (Option.map _) (EcmaEngine.Store.cell?_add σ _ r)).trans ?_
    show _ = if r = σ.size then _ else _
    split
    · rfl
    · exact (cellAt_exact σ r).symm
  setField σ r f v r' := cellAt_change (fun _ => rfl) σ r r'
  setElems σ r vs r' := cellAt_change (f := (·.withElems (.ofList vs))) (g := fun c => { c with elems := vs }) (fun c => elems_eq c (Row.toList_ofList vs)) σ r r'
  extend σ r other vs r' := cellAt_change (f := (·.withElems ((EcmaEngine.Store.elems σ other).pushAll vs))) (g := fun c => { c with elems := (withAnswers p answers).elems σ other ++ vs })
    (fun c => elems_eq c (Row.toList_pushAll vs (EcmaEngine.Store.elems σ other))) σ r r'
  setElem σ r i v r' := cellAt_change (f := fun c => c.withElems (c.elems.set i v)) (g := fun c => { c with elems := c.elems.set i v })
    (fun c => elems_eq c (Row.toList_set c.elems i v)) σ r r'
  push σ r v r' := cellAt_change (f := fun c => c.withElems (c.elems.push v)) (g := fun c => { c with elems := c.elems ++ [v] }) (fun c => elems_eq c (Row.toList_push c.elems v)) σ r r'
  removeFirst σ r r' := cellAt_change (f := fun c => c.withElems c.elems.removeFirst) (g := fun c => { c with elems := c.elems.tail })
    (fun c => elems_eq c (Row.toList_removeFirst c.elems)) σ r r'
  setProp σ r k q r' := ⟨fun c => write (Hashed.same (κ := Key sorts)) k q c.props, fun _ _ h => mem_write h,
    cellAt_change (fun c => congrArg (fun ps => ({ shown c with props := ps } : Memory.Cell (withAnswers p answers))) (Pairs.toList_set c.props k q)) σ r r'⟩
  removeProp σ r k r' := ⟨fun c => erase (Hashed.same (κ := Key sorts)) k c.props, fun _ _ h => mem_erase h,
    cellAt_change (fun c => congrArg (fun ps => ({ shown c with props := ps } : Memory.Cell (withAnswers p answers))) (Pairs.toList_remove c.props k)) σ r r'⟩
  setBinding σ r n b r' := ⟨fun c => write (Hashed.same (κ := Text)) n b c.bindings, fun _ _ h => (mem_write h).imp id (·.1),
    cellAt_change (fun c => congrArg (fun bs => ({ shown c with bindings := bs } : Memory.Cell (withAnswers p answers))) (Pairs.toList_set c.bindings n b)) σ r r'⟩
  removeBinding σ r n r' := ⟨fun c => erase (Hashed.same (κ := Text)) n c.bindings, fun _ _ h => mem_erase h,
    cellAt_change (fun c => congrArg (fun bs => ({ shown c with bindings := bs } : Memory.Cell (withAnswers p answers))) (Pairs.toList_remove c.bindings n)) σ r r'⟩
  setSuspended σ r fs r' := cellAt_change (fun _ => rfl) σ r r'

end Facts.Memory
