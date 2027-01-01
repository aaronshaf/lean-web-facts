import Facts.Memory.Answers

/-!
Somebody who has only some objects gets to these, to what is in them and to new ones, and changes no other object (spec 026 FR2).
-/

open Ecma Ecma.Machine EcmaEngine Facts Facts.Memory

/-- JavaScript in one engine, with the time zones that it knows. -/
abbrev Engine : Model := withAnswers .v8 (Intl.Zones.answers .v8)

/-- A host that answers nothing and keeps nothing. -/
def silent : HostOps Engine where
  State := Unit
  Choice := Empty
  op := fun _ _ _ _ _ => .stop (.unsupported 0)

instance : Holds silent.State := ⟨fun _ h => h, fun _ => [], fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem silent_keeps : Reach.HostKeeps silent := fun _ _ _ _ _ _ _ _ _ => trivial

/-- After a step of any program an object is as it was, when the activations, the contexts, the agent and the host had no way to it. -/
example {P : Machine.Program} {T : Ref → Prop} {c d : Config Engine silent} (hf : ∀ r ∈ Holds.refs c.frames, T r) (hs : Shut T c.store) (hw : (world c).Has T)
    (h : Machine.step P silent c = .next d) (r : Ref) (hr : Memory.Has c.store r) (hT : ¬T r) : cellAt d.store r = cellAt c.store r := by
  have := came (exact_cells _ _) (answers_inside _ _) silent_keeps hf hs hw (P := P)
  rw [h] at this
  exact this.2.store.others r hr hT

/-! ## What is refused -/

/-- A store with one object that nobody has. -/
def lonely : Engine.Store := (Engine.alloc Engine.empty n%"Object" []).2

/-- An implementation that gives the first object in the store, whoever asks. -/
example : ¬Own fun _ _ σ => some (.ok (.obj 0, σ)) := fun h => by
  have := (h.own .v8 (fun _ _ _ => none) (T := fun _ => False) (σ := lonely) 0 [] nofun (.obj 0) lonely rfl).2 0 (List.mem_cons_self ..)
  exact this.elim id fun h => h.1 h.2

/-- A host that does. -/
def finder : HostOps Engine := { State := Unit, Choice := Empty, op := fun _ _ _ σ _ => .value (.obj 0) σ () }

instance : Holds finder.State := ⟨fun _ h => h, fun _ => [], fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

example : ¬Reach.HostKeeps finder := fun h => by
  have := (h (.from (exact_cells _ _) (answers_inside _ _) (fun _ => False) lonely) 0 [] 0 lonely () (.refl nofun) nofun nofun).2.1 0 (List.mem_cons_self ..)
  exact this.elim id fun h => h.1 h.2

/-- A host that changes an object that it didn't get. -/
def meddler : HostOps Engine := { State := Unit, Choice := Empty, op := fun _ _ _ σ _ => .value .undefined (Engine.setField σ 0 n%"Extensible" (.bool false)) () }

instance : Holds meddler.State := ⟨fun _ h => h, fun _ => [], fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

example : ¬Reach.HostKeeps meddler := fun h => by
  have := (h (.from (exact_cells _ _) (answers_inside _ _) (fun _ => False) lonely) 0 [] 0 lonely () (.refl nofun) nofun nofun).1.1.others 0 (has_alloc (exact_cells _ _) Engine.empty n%"Object" []).2 id
  exact absurd (congrArg (fun c => c.map fun c => c.fields.length) this) (by decide)
