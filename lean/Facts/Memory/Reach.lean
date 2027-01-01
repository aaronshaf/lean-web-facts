import Facts.Memory.Touches

/-!
# What somebody can get to

An algorithm can only get to what it has, to what is in there, and to what it makes. `Reach` says of a model which objects these are after each operation of the store, and the lemmas here
say of each operation of the machine that it goes no further. They hold for any such notion, so there is one proof for all of them (`Facts/Memory/Inside.lean` has the one that matters).
-/

namespace Facts.Memory

open Ecma Ecma.Machine

/-- Which objects somebody can get to in a store, and in which stores that makes sense. -/
structure Reach (M : Model) where
  laws : CellLaws M
  Good : M.Store → Prop
  Has : M.Store → Ref → Prop
  /-- Nothing leads out. -/
  cell : ∀ {σ r x}, Good σ → Has σ r → cellAt σ r = some x → ∀ t ∈ Holds.refs x, Has σ t
  /-- What is made can be got to. -/
  alloc : ∀ {σ k fs}, Good σ → (∀ t ∈ Holds.refs (present fs), Has σ t) →
    Good (M.alloc σ k fs).2 ∧ Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 ∧ ∀ t, Has σ t → Has (M.alloc σ k fs).2 t
  /-- Such an object can have any of them in it, and nothing goes away. -/
  change : ∀ {σ τ r} {f : Cell M → Cell M}, Good σ → Has σ r → (∀ c, (∀ t ∈ Holds.refs c, Has σ t) → ∀ t ∈ Holds.refs (f c), Has σ t) →
    (∀ r', cellAt τ r' = if r' = r then (cellAt σ r').map f else cellAt σ r') → Good τ ∧ ∀ t, Has σ t → Has τ t
  /-- The implementation gets no further either. -/
  answers : ∀ {σ τ what args v}, Good σ → (∀ t ∈ Holds.refs args, Has σ t) → M.implementation what args σ = some (.ok (v, τ)) →
    Good τ ∧ (∀ t, Has σ t → Has τ t) ∧ ∀ t ∈ v.refs, Has τ t

namespace Reach

section
variable {M : Model} (G : Reach M)

/-- All objects in something can be got to. -/
def In {X : Type} [Holds X] (σ : M.Store) (x : X) : Prop := ∀ r ∈ Holds.refs x, G.Has σ r

/-- What can be got to in the first store can be in the second one. -/
def Later (σ τ : M.Store) : Prop := ∀ r, G.Has σ r → G.Has τ r

/-- What an evaluation gives goes no further. A program can go on after one that reaches a limit, so the store has to be good there, too. -/
def Gives {X : Type} [Holds X] (σ : M.Store) : Res M X → Prop
  | .ok x τ => G.Good τ ∧ G.Later σ τ ∧ G.In τ x
  | .fail _ τ => G.Good τ ∧ G.Later σ τ

/-- All of these can be got to. -/
def All (σ : M.Store) (rs : List Ref) : Prop := ∀ r ∈ rs, G.Has σ r

/-- The same of what it reads besides the locals. -/
structure Around (σ : M.Store) (E : Env M) : Prop where
  callers : G.In σ E.callers
  context : G.All σ E.context
  agent : G.Has σ E.agent

end

variable {M : Model} {G : Reach M} {σ τ υ : M.Store}

/-! ## Values -/

section
variable {X Y : Type} [Holds X] [Holds Y]

@[grind =] theorem gives_ok {x : X} : G.Gives σ (.ok x τ) = (G.Good τ ∧ G.Later σ τ ∧ G.In τ x) := rfl
@[grind =] theorem gives_fail {why : Fault} : G.Gives σ (.fail why τ : Res M X) = (G.Good τ ∧ G.Later σ τ) := rfl

/-- What comes later gives no more. -/
theorem Gives.before {r : Res M X} (h : G.Gives τ r) (hl : G.Later σ τ) : G.Gives σ r := by
  cases r with
  | ok x υ => exact ⟨h.1, fun r hr => h.2.1 r (hl r hr), h.2.2⟩
  | fail => exact ⟨h.1, fun r hr => h.2 r (hl r hr)⟩

@[grind .] theorem Later.refl (σ : M.Store) : G.Later σ σ := fun _ h => h
@[grind →] theorem Later.trans (h : G.Later σ τ) (h' : G.Later τ υ) : G.Later σ υ := fun r hr => h' r (h r hr)
@[grind →] theorem Later.has {r : Ref} (h : G.Later σ τ) (hr : G.Has σ r) : G.Has τ r := h r hr
@[grind →] theorem Later.in {x : X} (h : G.Later σ τ) (hx : G.In σ x) : G.In τ x := fun r hr => h r (hx r hr)
@[grind →] theorem Later.all {rs : List Ref} (h : G.Later σ τ) (hx : G.All σ rs) : G.All τ rs := fun r hr => h r (hx r hr)
@[grind →] theorem Later.around {E : Env M} (h : G.Later σ τ) (hx : G.Around σ E) : G.Around τ E := ⟨fun r hr => h r (hx.callers r hr), h.all hx.context, h _ hx.agent⟩
@[grind →] theorem Around.parts {E : Env M} (h : G.Around σ E) : G.In σ E.callers ∧ G.All σ E.context ∧ G.Has σ E.agent := ⟨h.callers, h.context, h.agent⟩
@[grind =] theorem all_nil : G.All σ [] = True := by simp [All]
@[grind =] theorem all_cons {r : Ref} {rs : List Ref} : G.All σ (r :: rs) = (G.Has σ r ∧ G.All σ rs) := by simp [All]
@[grind =] theorem all_append {rs ss : List Ref} : G.All σ (rs ++ ss) = (G.All σ rs ∧ G.All σ ss) := by simp only [All, List.mem_append, or_imp, forall_and]
@[grind =] theorem all_reverse {rs : List Ref} : G.All σ rs.reverse = G.All σ rs := by simp only [All, List.mem_reverse]
@[grind ←] theorem all_filter {rs : List Ref} {p : Ref → Bool} (h : G.All σ rs) : G.All σ (rs.filter p) := fun r hr => h r (List.mem_filter.1 hr).1
@[grind →] theorem all_mem {rs : List Ref} {r : Ref} (h : G.All σ rs) (hr : r ∈ rs) : G.Has σ r := h r hr

@[grind =] theorem in_nil : G.In σ ([] : List X) = True := by simp [In, Holds.refs]
@[grind =] theorem in_cons {x : X} {xs : List X} : G.In σ (x :: xs) = (G.In σ x ∧ G.In σ xs) := by
  simp only [In, Holds.refs, List.flatMap_cons, List.mem_append, or_imp, forall_and]
theorem in_list {xs : List X} : G.In σ xs ↔ ∀ x ∈ xs, G.In σ x := by
  simp only [In, Holds.refs, List.mem_flatMap]
  exact ⟨fun h x hx r hr => h r ⟨x, hx, hr⟩, fun h r ⟨x, hx, hr⟩ => h x hx r hr⟩
@[grind →] theorem in_mem {xs : List X} {x : X} (h : G.In σ xs) (hx : x ∈ xs) : G.In σ x := in_list.1 h x hx
@[grind =] theorem in_append {xs ys : List X} : G.In σ (xs ++ ys) = (G.In σ xs ∧ G.In σ ys) := by
  simp only [In, Holds.refs, List.flatMap_append, List.mem_append, or_imp, forall_and]
@[grind =] theorem in_reverse {xs : List X} : G.In σ xs.reverse = G.In σ xs := by simp only [in_list, List.mem_reverse]
@[grind =] theorem in_map {A : Type} {f : A → X} {as : List A} : G.In σ (as.map f) = ∀ a ∈ as, G.In σ (f a) := by simp only [in_list, List.forall_mem_map]
theorem in_sub {xs ys : List X} (h : G.In σ ys) (hs : ∀ x ∈ xs, x ∈ ys) : G.In σ xs := in_list.2 fun x hx => in_list.1 h x (hs x hx)
@[grind ←] theorem in_take {xs : List X} {n : Nat} (h : G.In σ xs) : G.In σ (xs.take n) := in_sub h fun _ => List.mem_of_mem_take
@[grind ←] theorem in_drop {xs : List X} {n : Nat} (h : G.In σ xs) : G.In σ (xs.drop n) := in_sub h fun _ => List.mem_of_mem_drop
@[grind ←] theorem in_dropLast {xs : List X} (h : G.In σ xs) : G.In σ xs.dropLast := in_sub h fun _ h => (List.dropLast_sublist xs).mem h
@[grind ←] theorem in_tail {xs : List X} (h : G.In σ xs) : G.In σ xs.tail := in_sub h fun _ => List.mem_of_mem_tail
@[grind ←] theorem in_replicate {x : X} {n : Nat} (h : G.In σ x) : G.In σ (List.replicate n x) := in_list.2 fun y hy => by rw [List.eq_of_mem_replicate hy]; exact h
@[grind ←] theorem in_set {xs : List X} {i : Nat} {x : X} (h : G.In σ xs) (hx : G.In σ x) : G.In σ (xs.set i x) := in_list.2 fun y hy => by
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact in_list.1 h y hy
  · exact hx
@[grind ←] theorem in_filter {xs : List X} {p : X → Bool} (h : G.In σ xs) : G.In σ (xs.filter p) := in_sub h fun _ h => (List.mem_filter.1 h).1
@[grind =] theorem in_pair {x : X} {y : Y} : G.In σ (x, y) = (G.In σ x ∧ G.In σ y) := by
  show (∀ r ∈ Holds.refs x ++ Holds.refs y, _) = _
  simp only [List.mem_append, or_imp, forall_and]; rfl

end

section
local macro "val" : tactic => `(tactic| simp [In, Holds.refs, Val.refs, Val.addRefs])

@[grind =] theorem in_field {f : Name} {v : Value M} : G.In σ (f, v) = G.In σ v := rfl
@[grind =] theorem in_undefined : G.In σ (.undefined : Value M) = True := by val
@[grind =] theorem in_null : G.In σ (.null : Value M) = True := by val
@[grind =] theorem in_bool {b : Bool} : G.In σ (.bool b : Value M) = True := by val
@[grind =] theorem in_str {s : M.Str} : G.In σ (.str s : Value M) = True := by val
@[grind =] theorem in_num {n : M.Number} : G.In σ (.num n : Value M) = True := by val
@[grind =] theorem in_big {n : M.BigInt} : G.In σ (.big n : Value M) = True := by val
@[grind =] theorem in_math {x : Math} : G.In σ (.math x : Value M) = True := by val
@[grind =] theorem in_enum {e : Name} : G.In σ (.enum e : Value M) = True := by val
@[grind =] theorem in_alg {a : AlgId} : G.In σ (.alg a : Value M) = True := by val
@[grind =] theorem in_text {s : M.Str} : G.In σ (.text s : Value M) = True := by val
@[grind =] theorem in_real {x : RealTerm} : G.In σ (.real x : Value M) = True := by val
@[grind =] theorem in_charSet {A : CharSet} : G.In σ (.charSet A : Value M) = True := by val
@[grind =] theorem in_interval {a : Int} {n : Nat} {d : Bool} : G.In σ (.interval a n d : Value M) = True := by val
@[grind =] theorem in_absent : G.In σ (.absent : Value M) = True := by val
@[grind =] theorem in_sym {r : Ref} : G.In σ (.sym r : Value M) = G.Has σ r := by val
@[grind =] theorem in_obj {r : Ref} : G.In σ (.obj r : Value M) = G.Has σ r := by val
@[grind =] theorem in_listRef {r : Ref} : G.In σ (.list r : Value M) = G.Has σ r := by val
@[grind =] theorem in_record {r : Ref} : G.In σ (.record r : Value M) = G.Has σ r := by val
@[grind =] theorem in_node {r : Ref} {n : ParseNode} : G.In σ (.node r n : Value M) = G.Has σ r := by val
@[grind =] theorem in_completion {t : Name} {v w : Value M} : G.In σ (.completion t v w : Value M) = (G.In σ v ∧ G.In σ w) := by
  simp only [In, Holds.refs, refs_completion, List.mem_append, or_imp, forall_and]
theorem in_vals {vs : List (Value M)} : (∀ r ∈ Val.refsOfList vs, G.Has σ r) = G.In σ vs := by simp only [In, mem_refs_vals]
@[grind =] theorem in_closure {a : AlgId} {vs : List (Value M)} : G.In σ (.closure a vs : Value M) = G.In σ vs := in_vals
@[grind =] theorem in_rest {vs : List (Value M)} : G.In σ (.rest vs : Value M) = G.In σ vs := in_vals
@[grind =] theorem in_prop {o : Ref} {k : Value M} : G.In σ (.prop o k : Value M) = (G.Has σ o ∧ G.In σ k) := by
  simp only [In, Holds.refs, refs_prop, List.mem_cons, forall_eq_or_imp]
@[grind =] theorem in_lang {v : LanguageValue M.toSorts} : G.In σ v = G.In σ v.val := rfl
@[grind =] theorem in_key {k : Key M.toSorts} : G.In σ k = G.In σ k.val := rfl
@[grind =] theorem in_data {v : LanguageValue M.toSorts} {w e c : Bool} : G.In σ (.data v w e c : Ecma.Property M.toSorts) = G.In σ v := rfl
@[grind =] theorem in_accessor {g s : LanguageValue M.toSorts} {e c : Bool} : G.In σ (.accessor g s e c : Ecma.Property M.toSorts) = (G.In σ g ∧ G.In σ s) := by
  show (∀ r ∈ g.val.refs ++ s.val.refs, _) = _
  simp only [List.mem_append, or_imp, forall_and]; rfl
@[grind =] theorem in_direct {v : LanguageValue M.toSorts} {m s d : Bool} : G.In σ (.direct v m s d : Binding M.toSorts) = G.In σ v := rfl
@[grind =] theorem in_uninitialized {m s d : Bool} : G.In σ (.uninitialized m s d : Binding M.toSorts) = True := by simp [In, Holds.refs, Binding.refs]
@[grind =] theorem in_indirect {m : Value M} {n : M.Str} : G.In σ (.indirect m n : Binding M.toSorts) = G.In σ m := rfl
@[grind =] theorem in_resumed {c : Ref} {d : Nat} : G.In σ (.resumed c d : Frame M.toSorts) = G.Has σ c := by simp [In, Holds.refs, Frame.refs]
@[grind =] theorem in_activation {a : AlgId} {pc : Nat} {L : Array (Value M)} {d : Nat} : G.In σ (.alg a pc L d : Frame M.toSorts) = G.In σ L.toList := in_vals

end

/-! ## What is read -/

section
variable {r : Ref}

theorem field_in {f : Name} (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.field σ r f) := fun _ ht => by
  obtain ⟨x, hx, ht⟩ := mem_cell_field ht
  exact G.cell hσ hr hx _ ht

theorem elems_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.elems σ r) := fun _ ht => by
  obtain ⟨x, hx, ht⟩ := mem_cell_elems ht
  exact G.cell hσ hr hx _ ht

@[grind →] theorem elem_in {i : Nat} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.elem σ r i = some v) : G.In σ v := by
  rw [M.laws.elem_eq] at h
  exact in_list.1 (elems_in hσ hr) v (List.mem_of_getElem? h)

/-- There is a cell where something can be read. -/
theorem cell_of {α : Type} {xs : List α} {x : α} (h : x ∈ xs) (hn : M.kind σ r = none → xs = []) : ∃ k, M.kind σ r = some k := by
  refine Option.ne_none_iff_exists'.1 fun hk => ?_
  rw [hn hk] at h; cases h

theorem fields_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.fields σ r) := fun t ht => by
  obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of hp fun hk => congrArg Contents.fields (M.laws.contents_none σ r hk)
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_left _ ht)

theorem props_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.props σ r) := fun t ht => by
  obtain ⟨p, hp, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of hp fun hk => by
    have := G.laws.keys σ r
    rw [show M.propKeys σ r = [] from congrArg Contents.propKeys (M.laws.contents_none σ r hk)] at this
    exact List.map_eq_nil_iff.1 this.symm
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht)))

theorem propKeys_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.propKeys σ r) := by
  rw [G.laws.keys, in_map]
  intro p hp
  have := in_list.1 (props_in hσ hr) p hp
  rw [in_pair] at this; exact this.1

@[grind →] theorem prop_in {k : Key M.toSorts} {p : Ecma.Property M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.prop σ r k = some p) : G.In σ p := by
  obtain ⟨k', hp⟩ := M.laws.props_spec σ r k p h
  have := in_list.1 (props_in hσ hr) _ hp
  rw [in_pair] at this; exact this.2

theorem bindings_in (hσ : G.Good σ) (hr : G.Has σ r) {n : M.Str} {b : Binding M.toSorts} (h : (n, b) ∈ M.bindings σ r) : G.In σ b := fun t ht => by
  obtain ⟨k, hk⟩ := cell_of h fun hk => G.laws.bindings_none σ r hk
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, h, ht⟩)))))

@[grind →] theorem binding_in {n : M.Str} {b : Binding M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (h : M.binding σ r n = some b) : G.In σ b := by
  obtain ⟨n', hb⟩ := M.laws.bindings_spec σ r n b h
  exact bindings_in hσ hr hb

theorem suspended_in (hσ : G.Good σ) (hr : G.Has σ r) : G.In σ (M.suspended σ r) := fun t ht => by
  obtain ⟨f, hf, _⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, hk⟩ := cell_of hf fun hk => congrArg Contents.suspended (M.laws.contents_none σ r hk)
  exact G.cell hσ hr (by rw [cellAt, hk]; rfl) t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ht))))

end

/-! ## What is written -/

section
variable {r : Ref}

theorem cell_in {c : Cell M} : (∀ t ∈ Holds.refs c, G.Has σ t) ↔ G.In σ c.fields ∧ G.In σ c.elems ∧ G.In σ c.props ∧ G.In σ c.bindings ∧ G.In σ c.suspended := by
  show (∀ t ∈ Holds.refs c.fields ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ Holds.refs c.suspended))), _) ↔ _
  simp only [List.mem_append, or_imp, forall_and]; rfl

theorem present_in {fs : List (Name × Value M)} (h : G.In σ fs) : G.In σ (present fs) := in_sub h fun p hp => by
  induction fs with
  | nil => exact hp
  | cons q fs ih =>
    obtain ⟨f, v⟩ := q
    rw [present] at hp
    split at hp
    · exact .tail _ (ih (by rw [in_cons] at h; exact h.2) hp)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact .head _
      · exact .tail _ (ih (by rw [in_cons] at h; exact h.2) hp)

theorem setIn_in {f : Name} {v : Value M} {fs : List (Name × Value M)} (h : G.In σ fs) (hv : G.In σ v) : G.In σ (setIn f v fs) := by
  have without : ∀ fs : List (Name × Value M), ∀ p ∈ Ecma.without f fs, p ∈ fs := by
    intro fs
    induction fs with
    | nil => exact fun _ h => h
    | cons q fs ih =>
      obtain ⟨g, w⟩ := q
      intro p hp
      rw [Ecma.without] at hp
      split at hp
      · exact .tail _ (ih p hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact .head _
        · exact .tail _ (ih p hp)
  have withField : ∀ fs : List (Name × Value M), G.In σ fs → G.In σ (Ecma.withField f v fs) := by
    intro fs
    induction fs with
    | nil => intro _; rw [Ecma.withField, in_cons]; exact ⟨hv, by rw [in_nil]; trivial⟩
    | cons q fs ih =>
      obtain ⟨g, w⟩ := q
      intro h
      rw [in_cons] at h
      rw [Ecma.withField]
      split
      · rw [in_cons]; exact ⟨hv, h.2⟩
      · rw [in_cons]; exact ⟨h.1, ih h.2⟩
  unfold setIn
  split
  · exact in_sub h (without fs)
  · exact withField fs h

/-- A change of the store that is no way out. -/
def Goes (G : Reach M) (σ τ : M.Store) : Prop := G.Good τ ∧ G.Later σ τ

@[grind =] theorem goes_eq : G.Goes σ τ = (G.Good τ ∧ G.Later σ τ) := rfl

theorem setField_goes {f : Name} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) : G.Goes σ (M.setField σ r f v) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨setIn_in hc.1 hv, hc.2⟩) (G.laws.setField σ r f v)
theorem setElems_goes {vs : List (Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ vs) : G.Goes σ (M.setElems σ r vs) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, hv, hc.2.2⟩) (G.laws.setElems σ r vs)
theorem extend_goes {o : Ref} {vs : List (Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (ho : G.Has σ o) (hv : G.In σ vs) : G.Goes σ (M.extend σ r o vs) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, by rw [in_append]; exact ⟨elems_in hσ ho, hv⟩, hc.2.2⟩) (G.laws.extend σ r o vs)
theorem setElem_goes {i : Nat} {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) : G.Goes σ (M.setElem σ r i v) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, in_set hc.2.1 hv, hc.2.2⟩) (G.laws.setElem σ r i v)
theorem push_goes {v : Value M} (hσ : G.Good σ) (hr : G.Has σ r) (hv : G.In σ v) : G.Goes σ (M.push σ r v) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, by rw [in_append, in_cons, in_nil]; exact ⟨hc.2.1, hv, trivial⟩, hc.2.2⟩) (G.laws.push σ r v)
theorem removeFirst_goes (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeFirst σ r) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, in_tail hc.2.1, hc.2.2⟩) (G.laws.removeFirst σ r)
theorem setProp_goes {k : Key M.toSorts} {p : Ecma.Property M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (hk : G.In σ k) (hp : G.In σ p) : G.Goes σ (M.setProp σ r k p) := by
  obtain ⟨f, hf, h⟩ : ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts), (∀ c, ∀ q ∈ f c, q ∈ c.props ∨ q.2 = p ∧ (q.1 = k ∨ ∃ p', (q.1, p') ∈ c.props)) ∧
      ∀ r', cellAt (M.setProp σ r k p) r' = if r' = r then (cellAt σ r').map fun c => { c with props := f c } else cellAt σ r' := by
    obtain ⟨f, hf, h⟩ := G.laws.setProp σ r k p r
    refine ⟨f, hf, fun r' => ?_⟩
    by_cases hr' : r' = r
    · rw [hr']; exact h
    · obtain ⟨_, _, h'⟩ := G.laws.setProp σ r k p r'
      rw [h', ite_eq_right hr', ite_eq_right hr']
  refine G.change hσ hr (fun c hc => ?_) h
  rw [cell_in] at hc ⊢
  refine ⟨hc.1, hc.2.1, in_list.2 fun q hq => ?_, hc.2.2.2⟩
  show G.In σ (q.1, q.2)
  rw [in_pair]
  rcases hf c q hq with hq | ⟨h₂, h₁⟩
  · have := in_list.1 hc.2.2.1 q hq
    exact (in_pair (G := G) (x := q.1) (y := q.2)).mp this
  · rw [h₂]
    refine ⟨?_, hp⟩
    rcases h₁ with h₁ | ⟨p', h₁⟩
    · rw [h₁]; exact hk
    · exact ((in_pair (G := G) (x := q.1) (y := p')).mp (in_list.1 hc.2.2.1 _ h₁)).1
theorem removeProp_goes {k : Key M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeProp σ r k) := by
  obtain ⟨f, hf, h⟩ : ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts), (∀ c, ∀ q ∈ f c, q ∈ c.props) ∧
      ∀ r', cellAt (M.removeProp σ r k) r' = if r' = r then (cellAt σ r').map fun c => { c with props := f c } else cellAt σ r' := by
    obtain ⟨f, hf, h⟩ := G.laws.removeProp σ r k r
    refine ⟨f, hf, fun r' => ?_⟩
    by_cases hr' : r' = r
    · rw [hr']; exact h
    · obtain ⟨_, _, h'⟩ := G.laws.removeProp σ r k r'
      rw [h', ite_eq_right hr', ite_eq_right hr']
  refine G.change hσ hr (fun c hc => ?_) h
  rw [cell_in] at hc ⊢
  exact ⟨hc.1, hc.2.1, in_sub hc.2.2.1 (hf c), hc.2.2.2⟩
theorem setBinding_goes {n : M.Str} {b : Binding M.toSorts} (hσ : G.Good σ) (hr : G.Has σ r) (hb : G.In σ b) : G.Goes σ (M.setBinding σ r n b) := by
  obtain ⟨f, hf, h⟩ : ∃ f : Cell M → List (M.Str × Binding M.toSorts), (∀ c, ∀ q ∈ f c, q ∈ c.bindings ∨ q.2 = b) ∧
      ∀ r', cellAt (M.setBinding σ r n b) r' = if r' = r then (cellAt σ r').map fun c => { c with bindings := f c } else cellAt σ r' := by
    obtain ⟨f, hf, h⟩ := G.laws.setBinding σ r n b r
    refine ⟨f, hf, fun r' => ?_⟩
    by_cases hr' : r' = r
    · rw [hr']; exact h
    · obtain ⟨_, _, h'⟩ := G.laws.setBinding σ r n b r'
      rw [h', ite_eq_right hr', ite_eq_right hr']
  refine G.change hσ hr (fun c hc => ?_) h
  rw [cell_in] at hc ⊢
  refine ⟨hc.1, hc.2.1, hc.2.2.1, in_list.2 fun q hq => ?_, hc.2.2.2.2⟩
  rcases hf c q hq with hq | h₂
  · exact in_list.1 hc.2.2.2.1 q hq
  · show G.In σ q.2
    rw [h₂]; exact hb
theorem removeBinding_goes {n : M.Str} (hσ : G.Good σ) (hr : G.Has σ r) : G.Goes σ (M.removeBinding σ r n) := by
  obtain ⟨f, hf, h⟩ : ∃ f : Cell M → List (M.Str × Binding M.toSorts), (∀ c, ∀ q ∈ f c, q ∈ c.bindings) ∧
      ∀ r', cellAt (M.removeBinding σ r n) r' = if r' = r then (cellAt σ r').map fun c => { c with bindings := f c } else cellAt σ r' := by
    obtain ⟨f, hf, h⟩ := G.laws.removeBinding σ r n r
    refine ⟨f, hf, fun r' => ?_⟩
    by_cases hr' : r' = r
    · rw [hr']; exact h
    · obtain ⟨_, _, h'⟩ := G.laws.removeBinding σ r n r'
      rw [h', ite_eq_right hr', ite_eq_right hr']
  refine G.change hσ hr (fun c hc => ?_) h
  rw [cell_in] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.1, in_sub hc.2.2.2.1 (hf c), hc.2.2.2.2⟩
theorem setSuspended_goes {fs : List (Frame M.toSorts)} (hσ : G.Good σ) (hr : G.Has σ r) (hf : G.In σ fs) : G.Goes σ (M.setSuspended σ r fs) :=
  G.change hσ hr (fun _ hc => by rw [cell_in] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hf⟩) (G.laws.setSuspended σ r fs)
theorem setFields_goes {fs : List (Name × Value M)} (hσ : G.Good σ) (hr : G.Has σ r) (hf : G.In σ fs) : G.Goes σ (M.setFields σ r fs) := by
  rw [M.laws.setFields_eq]
  induction fs generalizing σ with
  | nil => exact ⟨hσ, .refl σ⟩
  | cons p fs ih =>
    rw [in_cons] at hf
    have h₁ := setField_goes (f := p.1) hσ hr (show G.In σ p.2 from hf.1)
    have h₂ := ih h₁.1 (h₁.2.has hr) (h₁.2.in hf.2)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
theorem setProps_goes {ps : List (Key M.toSorts × Ecma.Property M.toSorts)} (hσ : G.Good σ) (hr : G.Has σ r) (hp : G.In σ ps) : G.Goes σ (M.setProps σ r ps) := by
  rw [M.laws.setProps_eq]
  induction ps generalizing σ with
  | nil => exact ⟨hσ, .refl σ⟩
  | cons p ps ih =>
    rw [in_cons] at hp
    have hp' := (in_pair (G := G) (x := p.1) (y := p.2)).mp hp.1
    have h₁ := setProp_goes hσ hr hp'.1 hp'.2
    have h₂ := ih h₁.1 (h₁.2.has hr) (h₁.2.in hp.2)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩
theorem alloc_goes {k : Name} {fs : List (Name × Value M)} (hσ : G.Good σ) (hf : G.In σ fs) :
    G.Goes σ (M.alloc σ k fs).2 ∧ G.Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 :=
  have h := G.alloc (k := k) hσ (present_in hf)
  ⟨⟨h.1, h.2.2⟩, h.2.1⟩

end

grind_pattern field_in => G.Good σ, M.field σ r f
grind_pattern elems_in => G.Good σ, M.elems σ r
grind_pattern fields_in => G.Good σ, M.fields σ r
grind_pattern props_in => G.Good σ, M.props σ r
grind_pattern propKeys_in => G.Good σ, M.propKeys σ r
grind_pattern suspended_in => G.Good σ, M.suspended σ r

/-! ## How it is shown

`gives` goes through the cases of a definition, and `grind` shows each from what is above. -/

grind_pattern setField_goes => G.Good σ, M.setField σ r f v
grind_pattern setElems_goes => G.Good σ, M.setElems σ r vs
grind_pattern extend_goes => G.Good σ, M.extend σ r o vs
grind_pattern setElem_goes => G.Good σ, M.setElem σ r i v
grind_pattern push_goes => G.Good σ, M.push σ r v
grind_pattern removeFirst_goes => G.Good σ, M.removeFirst σ r
grind_pattern setProp_goes => G.Good σ, M.setProp σ r k p
grind_pattern removeProp_goes => G.Good σ, M.removeProp σ r k
grind_pattern setBinding_goes => G.Good σ, M.setBinding σ r n b
grind_pattern removeBinding_goes => G.Good σ, M.removeBinding σ r n
grind_pattern setSuspended_goes => G.Good σ, M.setSuspended σ r fs
grind_pattern setFields_goes => G.Good σ, M.setFields σ r fs
grind_pattern setProps_goes => G.Good σ, M.setProps σ r ps
grind_pattern alloc_goes => G.Good σ, M.alloc σ k fs

end Reach

end Facts.Memory
