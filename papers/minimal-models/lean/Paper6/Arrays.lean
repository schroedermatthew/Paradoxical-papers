import Paper6.UniqueLifts

/-! # Legal independent rows as actual subspaces (§§7.2, 7.5)
A records the base, marks and labels. The predicate at index k is the
legality condition for the single retained row. -/
namespace Paper6.Array
open Set Function

variable {A : Type} {V : ℕ+ → Type} (legal : A → ∀ k, V k → Prop)

abbrev Model (J : Rows) :=
  {p : A × (∀ k : J, V k.val) // ∀ k : J, legal p.1 k.val (p.2 k)}
abbrev Full := Model legal univ

def project (J : Rows) (y : Full legal) : Model legal J :=
  ⟨(y.val.1,fun k => y.val.2 ⟨k.val,trivial⟩),fun k => y.property ⟨k.val,trivial⟩⟩

theorem project_eq (J : Rows) (y z : Full legal) :
    project legal J y = project legal J z ↔ y.val.1 = z.val.1 ∧
      ∀ k ∈ J, y.val.2 ⟨k,trivial⟩ = z.val.2 ⟨k,trivial⟩ := by
  constructor
  · intro h
    have e := Prod.mk.inj (congrArg Subtype.val h)
    exact ⟨e.1,fun k hk => congrFun e.2 ⟨k,hk⟩⟩
  · rintro ⟨b,e⟩
    exact Subtype.ext (Prod.ext b (funext fun k => e k.val k.property))

variable (fill : ∀ a k, ∃ v, legal a k v)
include fill in
theorem project_onto (J : Rows) : Surjective (project legal J) := by
  classical
  rintro ⟨⟨a,f⟩,ok⟩
  let v (k : ℕ+) := if h : k ∈ J then f ⟨k,h⟩ else (fill a k).choose
  have valid (k) : legal a k (v k) := by
    unfold v
    split
    next h => exact ok ⟨k,h⟩
    next => exact (fill a k).choose_spec
  refine ⟨⟨(a,fun k => v k.val),fun k => valid k.val⟩,Subtype.ext (Prod.ext rfl ?_)⟩
  funext k
  exact dite_eq_left k.property

variable [TopologicalSpace A] [∀ k, TopologicalSpace (V k)]

def diagram (fill : ∀ a k, ∃ v, legal a k v) : Diagram (Full legal) (Model legal) where
  q J := ⟨project legal J,by
    have p := continuous_subtypeVal (p := fun p : A × (∀ k : (univ : Rows), V k.val) =>
      ∀ k : (univ : Rows), legal p.1 k.val (p.2 k))
    exact (p.fst.prodMk (continuous_pi fun k : J =>
      (continuous_apply (⟨k.val,trivial⟩ : (univ : Rows))).comp p.snd)).subtype_mk _⟩
  onto := project_onto legal fill
  ker := by
    intro J y z
    change project legal J y = project legal J z ↔ project legal ∅ y = project legal ∅ z ∧
      ∀ k ∈ J, project legal {k} y = project legal {k} z
    simp only [project_eq]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨⟨b,by simp⟩,fun k hk => ⟨b,by simpa using h k hk⟩⟩
    · rintro ⟨⟨b,_⟩,h⟩
      exact ⟨b,fun k hk => (h k hk).2 k rfl⟩

theorem canSplice : (diagram legal fill).CanSplice := by
  classical
  intro I y z e
  have b := ((project_eq legal ∅ y z).mp e).1
  let t : Full legal :=
    ⟨(y.val.1,fun k => if k.val ∈ I then y.val.2 k else z.val.2 k),by
      intro k
      dsimp only
      split
      · exact y.property k
      · rw [b]; exact z.property k⟩
  refine ⟨t,(project_eq legal ∅ t y).mpr ⟨rfl,by simp⟩,?_,?_⟩
  · intro k hk
    exact (project_eq legal {k} t y).mpr ⟨rfl,by simp [t,hk]⟩
  · intro k hk
    exact (project_eq legal {k} t z).mpr ⟨b,by simp [t,hk]⟩

/-- §7.5. Two legal choices in one row, together with completions of the
others, provide the witnesses used to rule out additional maps. -/
theorem variableRows (a : A) (two : ∀ k, ∃ v w, legal a k v ∧ legal a k w ∧ v ≠ w) :
    (diagram legal fill).VariableRows := by
  classical
  intro k
  obtain ⟨v,w,hv,hw,ne⟩ := two k
  let edit (v : V k) (hv : legal a k v) : Full legal :=
    ⟨(a,fun i => Function.update (fun l => (fill a l).choose) k v i.val),by
      intro i
      dsimp only
      by_cases he : i.val = k
      · rw [he,Function.update_self]; exact hv
      · rw [Function.update_of_ne he]; exact (fill a _).choose_spec⟩
  refine ⟨edit v hv,edit w hw,(project_eq legal ∅ _ _).mpr ⟨rfl,by simp⟩,?_,?_⟩
  · intro l hl
    exact (project_eq legal {l} _ _).mpr ⟨rfl, by simp [edit,hl]⟩
  · intro he
    exact ne (by simpa [edit] using ((project_eq legal {k} _ _).mp he).2 k rfl)

end Paper6.Array
