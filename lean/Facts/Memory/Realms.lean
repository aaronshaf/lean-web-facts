import Facts.Memory.Evals
import Facts.Realms

/-!
# The intrinsic objects of a realm

CreateIntrinsics makes about a thousand objects in one step. All that they have is in the tables of the program, in the realm, or new (spec 026 FR2).
-/

namespace Facts.Memory.Reach

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {G : Reach M} {σ τ υ : M.Store} {E : Env M}

theorem Gives.bind {X Y : Type} [Holds X] [Holds Y] {r : Res M X} {k : X → M.Store → Res M Y} (h : G.Gives σ r)
    (hk : ∀ x τ, G.Good τ → G.Later σ τ → G.In τ x → G.Gives τ (k x τ)) : G.Gives σ (Realm.bind k r) := by
  cases r with
  | ok x τ => exact (hk x τ h.1 h.2.1 h.2.2).before h.2.1
  | fail => trivial

theorem goes_trans (h : G.Goes σ τ) (h' : G.Goes τ υ) : G.Goes σ υ := ⟨h'.1, h.2.trans h'.2⟩

/-! ## The objects -/

theorem methodsOf_in {kind : Name} : G.In σ (Realm.methodsOf E kind) := by
  unfold Realm.methodsOf
  split
  · rw [in_map]; intro p _; rw [in_field, in_alg]; trivial
  · rw [in_nil]; trivial

theorem functionFields_in {realm : Ref} {proto : Value M} {extensible : Bool} {f : FunctionObject} (hr : G.Has σ realm) (hp : G.In σ proto) :
    G.In σ (Realm.functionFields E realm proto extensible f) := by
  have : G.In σ (Realm.functionMethods E f.constructor) := by
    unfold Realm.functionMethods
    split <;> simp only [in_cons, in_nil, in_field, methodOf_in, and_self]
  unfold Realm.functionFields
  simp only [in_append, in_cons, in_nil, in_field, in_bool, in_str, in_record, in_alg, and_true, true_and]
  exact ⟨⟨hp, hr⟩, this⟩

theorem functionProperties_in {f : FunctionObject} : G.In σ (Realm.functionProperties (M := M) f) := by
  simp only [Realm.functionProperties, in_cons, in_nil, in_pair, in_key, in_data, in_lang, and_true]
  exact ⟨⟨in_str.mpr trivial, in_num.mpr trivial⟩, in_str.mpr trivial, in_str.mpr trivial⟩

theorem newFunction_goes {realm : Ref} {proto : Value M} {extensible : Bool} {f : FunctionObject} (hσ : G.Good σ) (hr : G.Has σ realm) (hp : G.In σ proto) :
    G.Goes σ (Realm.newFunction E realm proto extensible f σ).2 ∧ G.Has (Realm.newFunction E realm proto extensible f σ).2 (Realm.newFunction E realm proto extensible f σ).1 := by
  have h₁ := createObject_goes hσ (functionFields_in (E := E) (extensible := extensible) (f := f) hr hp)
  have h₂ := setProps_goes h₁.1.1 h₁.2 (functionProperties_in (f := f))
  exact ⟨goes_trans h₁.1 h₂, h₂.2.has h₁.2⟩

theorem newIntrinsic_goes {realm : Ref} {i : Intrinsic} (hσ : G.Good σ) (hr : G.Has σ realm) :
    G.Goes σ (Realm.newIntrinsic E realm i σ).2 ∧ G.Has (Realm.newIntrinsic E realm i σ).2 (Realm.newIntrinsic E realm i σ).1 := by
  have plain : G.In σ [(n%"Prototype", (.null : Value M)), (n%"Extensible", .bool i.extensible)] := by simp only [in_cons, in_nil, in_field, in_null, in_bool, and_self]
  unfold Realm.newIntrinsic
  split
  · exact createObject_goes hσ plain
  · exact newFunction_goes hσ hr (by rw [in_null]; trivial)
  · exact createObject_goes hσ (by rw [in_append]; exact ⟨plain, methodsOf_in⟩)

theorem createObjects_goes {realm : Ref} : ∀ {is : List Intrinsic} {made : List (Name × Value M)} {σ : M.Store}, G.Good σ → G.Has σ realm → G.In σ made →
    G.Goes σ (Realm.createObjects E realm is made σ).2 ∧ G.In (Realm.createObjects E realm is made σ).2 (Realm.createObjects E realm is made σ).1
  | [], made, σ, hσ, _, hm => ⟨⟨hσ, .refl σ⟩, by rw [Realm.createObjects, in_reverse]; exact hm⟩
  | i :: is, made, σ, hσ, hr, hm => by
    have h₁ := newIntrinsic_goes (E := E) (i := i) hσ hr
    have h₂ := createObjects_goes (is := is) (made := (i.id, .obj (Realm.newIntrinsic E realm i σ).1) :: made) h₁.1.1 (h₁.1.2.has hr)
      (by rw [in_cons, in_field, in_obj]; exact ⟨h₁.2, h₁.1.2.in hm⟩)
    exact ⟨goes_trans h₁.1 h₂.1, h₂.2⟩

/-! ## Their properties -/

/-- What was made of a realm so far can be got to. -/
structure Made (G : Reach M) (σ : M.Store) (K : Realm.Making M) : Prop where
  env : G.Around σ K.env
  realm : G.Has σ K.realm
  objects : ∀ {x v}, K.objects.find? x = some v → G.In σ v
  proto : ∀ {v}, K.functionPrototype = some v → G.In σ v

theorem Later.made {K : Realm.Making M} (h : G.Later σ τ) (hK : G.Made σ K) : G.Made τ K :=
  ⟨h.around hK.env, h.has hK.realm, fun hx => h.in (hK.objects hx), fun hx => h.in (hK.proto hx)⟩

/-- What is found in a table of entries has what all of them have. -/
theorem find_entries {α : Type} {Q : α → Prop} {es : List (Name × α)} (h : ∀ p ∈ es, Q p.2) {x : Name} {v : α} (hf : (NameMap.ofEntries es).find? x = some v) : Q v := by
  let es' : List (Name × { v // Q v }) := es.attach.map fun p => (p.1.1, ⟨p.1.2, h p.1 p.2⟩)
  have he : eachValue Subtype.val es' = es := by
    simp only [eachValue, es', List.map_map]
    exact (List.map_congr_left fun p _ => rfl).trans (List.attach_map_subtype_val es)
  rw [← he, find?_ofEntries] at hf
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact w.2

section
variable {K : Realm.Making M}

theorem reference_gives {x : Name} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.reference K x σ) := by
  unfold Realm.reference
  split
  · next v hv => exact ⟨hσ, .refl σ, hK.objects hv⟩
  · exact ⟨hσ, .refl σ⟩

theorem tableLiteral_gives {l : Lit} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.tableLiteral K l σ) := by
  unfold Realm.tableLiteral
  split
  · exact reference_gives hσ hK
  · exact readLiteral_gives hσ hK.env

theorem propValue_gives {v : PropValue} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.tableValue K v σ) := by
  unfold Realm.tableValue
  split
  · exact tableLiteral_gives hσ hK
  · split
    · next f _ proto hp =>
      have h := newFunction_goes (E := K.env) (extensible := true) (f := f) hσ hK.realm (hK.proto hp)
      exact ⟨h.1.1, h.1.2, by rw [in_obj]; exact h.2⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

theorem accessorValue_gives {v : Option PropValue} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.accessorValue K v σ) := by
  unfold Realm.accessorValue
  split
  · exact propValue_gives hσ hK
  · exact ⟨hσ, .refl σ, by rw [in_undefined]; trivial⟩

theorem key_in {v : Value M} {k : Key M.toSorts} (hv : G.In σ v) (h : v.key? = some k) : G.In σ k := by
  cases v <;> first | (cases h; done) | (cases h; exact hv)

theorem language_in {v : Value M} {w : LanguageValue M.toSorts} (hv : G.In σ v) (h : v.language? = some w) : G.In σ w := by
  cases v <;> first | (cases h; done) | (cases h; exact hv)

theorem property_gives {k : PropKey} {p : Ecma.Property M.toSorts} (hσ : G.Good σ) (hK : G.Made σ K) (hp : G.In σ p) : G.Gives σ (Realm.property K k p σ) := by
  unfold Realm.property
  split
  · next key hk => exact ⟨hσ, .refl σ, by rw [in_pair]; exact ⟨key_in (keyOf_in hσ hK.env) hk, hp⟩⟩
  · exact ⟨hσ, .refl σ⟩

theorem language_gives {r : Res M (Value M)} (h : G.Gives σ r) : G.Gives σ (Realm.language r) := h.bind fun v τ hτ _ hv => by
  split
  · next w hw => exact ⟨hτ, .refl τ, language_in hv hw⟩
  · exact ⟨hτ, .refl τ⟩

theorem tableProperty_gives {p : PropertyDef} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.tableProperty K σ p) := by
  unfold Realm.tableProperty
  split
  · exact (language_gives (propValue_gives hσ hK)).bind fun v τ hτ hl hv => property_gives hτ (hl.made hK) (by rw [in_data]; exact hv)
  · exact (language_gives (accessorValue_gives hσ hK)).bind fun g τ hτ hl hg =>
      (language_gives (accessorValue_gives hτ (hl.made hK))).bind fun s υ hυ hl' hs => property_gives hυ ((hl.trans hl').made hK) (by rw [in_accessor]; exact ⟨hl'.in hg, hs⟩)
  · exact ⟨hσ, .refl σ⟩

theorem tableProperties_gives : ∀ {ps : List PropertyDef} {made : List (Key M.toSorts × Ecma.Property M.toSorts)} {σ : M.Store}, G.Good σ → G.Made σ K → G.In σ made →
    G.Gives σ (Realm.tableProperties K ps made σ)
  | [], made, σ, hσ, _, hm => ⟨hσ, .refl σ, by rw [in_reverse]; exact hm⟩
  | p :: ps, made, σ, hσ, hK, hm => by
    unfold Realm.tableProperties
    split
    · exact (tableProperty_gives hσ hK).bind fun q τ hτ hl hq => tableProperties_gives hτ (hl.made hK) (by rw [in_cons]; exact ⟨hq, hl.in hm⟩)
    · exact tableProperties_gives hσ hK hm

mutual

theorem slotValue_gives : ∀ (v : SlotValue) {σ : M.Store}, G.Good σ → G.Made σ K → G.Gives σ (Realm.slotValue K v σ)
  | .lit l, σ, hσ, hK => by unfold Realm.slotValue; exact tableLiteral_gives hσ hK
  | .list vs, σ, hσ, hK => by unfold Realm.slotValue; exact (slotValues_gives vs hσ hK).bind fun ws τ hτ _ hw => newList_gives hτ hw
  | .record fields vs, σ, hσ, hK => by unfold Realm.slotValue; exact makeRecord_gives (slotValues_gives vs hσ hK)
  | .newSymbol d, σ, hσ, hK => by unfold Realm.slotValue; exact newSymbol_gives hσ hK.env (by rw [in_cons, in_nil, in_str]; exact ⟨trivial, trivial⟩)
  | .implementation x, σ, hσ, hK => by
    unfold Realm.slotValue
    split
    · next v τ h => exact G.answers hσ (by simp [Holds.refs]) h
    · exact makeRecord_gives ⟨hσ, .refl σ, by rw [in_cons, in_nil, in_enum]; exact ⟨trivial, trivial⟩⟩

theorem slotValues_gives : ∀ (vs : List SlotValue) {σ : M.Store}, G.Good σ → G.Made σ K → G.Gives σ (Realm.slotValues K vs σ)
  | [], σ, hσ, _ => by unfold Realm.slotValues; exact nothing_gives hσ
  | v :: vs, σ, hσ, hK => by
    unfold Realm.slotValues
    exact (slotValue_gives v hσ hK).bind fun w τ hτ hl hw => (slotValues_gives vs hτ (hl.made hK)).bind fun ws υ hυ hl' hws => ⟨hυ, .refl υ, by rw [in_cons]; exact ⟨hl'.in hw, hws⟩⟩

end

theorem tableSlots_gives : ∀ {vs : List (Name × SlotValue)} {made : List (Name × Value M)} {σ : M.Store}, G.Good σ → G.Made σ K → G.In σ made → G.Gives σ (Realm.tableSlots K vs made σ)
  | [], made, σ, hσ, _, hm => ⟨hσ, .refl σ, by rw [in_reverse]; exact hm⟩
  | (f, v) :: vs, made, σ, hσ, hK, hm => by
    unfold Realm.tableSlots
    exact (slotValue_gives v hσ hK).bind fun w τ hτ hl hw => tableSlots_gives hτ (hl.made hK) (by rw [in_cons, in_field]; exact ⟨hw, hl.in hm⟩)

theorem prototypeSlot_gives {p : Option Name} (hσ : G.Good σ) (hK : G.Made σ K) : G.Gives σ (Realm.prototypeSlot K p σ) := by
  unfold Realm.prototypeSlot
  split
  · exact ⟨hσ, .refl σ, by rw [in_nil]; trivial⟩
  · exact (reference_gives hσ hK).bind fun v τ hτ _ hv => ⟨hτ, .refl τ, by rw [in_cons, in_nil, in_field]; exact ⟨hv, trivial⟩⟩

theorem fill_keeps {i : Intrinsic} {o : Ref} (hσ : G.Good σ) (hK : G.Made σ K) (ho : G.Has σ o) : G.Keeps σ (Realm.fill K i o σ) := by
  have h₁ := (prototypeSlot_gives (p := i.prototype) hσ hK).bind fun made τ hτ hl hm => tableSlots_gives (vs := i.slots) hτ (hl.made hK) hm
  unfold Realm.fill
  revert h₁
  cases Realm.bind (Realm.tableSlots K i.slots) (Realm.prototypeSlot K i.prototype σ) with
  | ok slots τ =>
    intro h₁
    have h₂ := tableProperties_gives (ps := i.properties) (made := []) h₁.1 (h₁.2.1.made hK) (by rw [in_nil]; trivial)
    show G.Keeps σ (Realm.bind _ (Realm.tableProperties K i.properties [] τ))
    revert h₂
    cases Realm.tableProperties K i.properties [] τ with
    | ok ps υ =>
      intro h₂
      have hl := h₁.2.1.trans h₂.2.1
      have h₃ := setFields_goes h₂.1 (hl.has ho) (h₂.2.1.in h₁.2.2)
      have h₄ := setProps_goes h₃.1 (h₃.2.has (hl.has ho)) (h₃.2.in h₂.2.2)
      exact ⟨h₄.1, (hl.trans h₃.2).trans h₄.2⟩
    | fail => intro h₂; exact ⟨h₂.1, h₁.2.1.trans h₂.2⟩
  | fail => intro _; trivial

theorem fillAll_keeps : ∀ {is : List Intrinsic} {σ : M.Store}, G.Good σ → G.Made σ K → G.Keeps σ (Realm.fillAll K is σ)
  | [], σ, hσ, _ => ⟨hσ, .refl σ⟩
  | i :: is, σ, hσ, hK => by
    unfold Realm.fillAll
    split
    · next o ho =>
      have h := fill_keeps (i := i) hσ hK (by have := hK.objects ho; rw [in_obj] at this; exact this)
      revert h
      cases Realm.fill K i o σ with
      | ok _ τ => intro h; exact (fillAll_keeps h.1 (h.2.made hK)).before h.2
      | fail => intro _; trivial
    · exact ⟨hσ, .refl σ⟩

end

theorem createIntrinsics_keeps {realm is : Ref} (hσ : G.Good σ) (hE : G.Around σ E) (hr : G.Has σ realm) (hi : G.Has σ is) : G.Keeps σ (Realm.createIntrinsics E realm is σ) := by
  have h₁ := createObjects_goes (E := E) (is := E.prog.intrinsics) (made := []) hσ hr (by rw [in_nil]; trivial)
  have h₂ := setFields_goes h₁.1.1 (h₁.1.2.has hi) h₁.2
  have hl := h₁.1.2.trans h₂.2
  have found : ∀ {x v}, (NameMap.ofEntries (Realm.createObjects E realm E.prog.intrinsics [] σ).1).find? x = some v → G.In _ v :=
    fun hf => find_entries (Q := G.In _) (fun p hp => by have := in_list.1 (h₂.2.in h₁.2) p hp; exact this) hf
  exact (fillAll_keeps h₂.1 ⟨hl.around hE, hl.has hr, found, found⟩).before hl

end Facts.Memory.Reach
