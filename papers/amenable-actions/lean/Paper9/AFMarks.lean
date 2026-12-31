import Paper9.GermCompact
import Paper9.AFHomeomorphism

/-! Choosing clopen transversals in a tower. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}


def sat (R : X → X → Prop) (U : Set X) := {x | ∃ y ∈ U, R x y}
def Thin (R : X → X → Prop) (U : Set X) := ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → R x y → x = y
def Hits (R : X → X → Prop) (U : Set X) := ∀ x, x ∈ sat R U

structure Mark (R : X → X → Prop) (U : Set X) : Prop where
  cl : IsClopen U
  thin : Thin R U
  hit : Hits R U

theorem sat_move (t : AFTower R) {x y} (h : x ∈ sat R U) (r : R x y) : y ∈ sat R U := by
  obtain ⟨z,hz,k⟩ := h
  exact ⟨z,hz,t.equiv.trans (t.equiv.symm r) k⟩

theorem sat_self (t : AFTower R) {x} (h : x ∈ U) : x ∈ sat R U := ⟨x,h,t.equiv.refl _⟩

theorem sat_open (t : AFTower R) (ho : IsOpen U) : IsOpen (sat R U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y,hy,r⟩
  obtain ⟨f,rfl,m⟩ := t.moves _ _ r
  exact mem_of_superset (f.continuous.continuousAt (ho.mem_nhds hy)) fun z hz => ⟨_,hz,m z⟩

variable [T2Space X] [CompactSpace X]

theorem sat_cl (t : AFTower R) (h : IsClopen U) : IsClopen (sat R U) := by
  refine ⟨?_,sat_open t h.2⟩
  have e : sat R U = Prod.fst '' ({p : X × X | R p.1 p.2} ∩ Prod.snd ⁻¹' U) := by
    ext x
    exact ⟨fun ⟨y,hy,r⟩ => ⟨(x,y),⟨r,hy⟩,rfl⟩,
      fun ⟨⟨a,b⟩,⟨r,h⟩,e⟩ => ⟨b,h,by change a = x at e; subst x; exact r⟩⟩
  rw [e]
  exact ((t.closed.inter (h.1.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

variable [ZeroDimensionalSpace X]

omit [CompactSpace X] [T2Space X] in
theorem small (t : AFTower R) {x} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V, IsClopen V ∧ Thin R V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨W,hw,xw,sep⟩ := t.separated x
  obtain ⟨V,hv,xv,v⟩ := exists_isClopen_mem_of_isOpen (ho.inter hw) ⟨hx,xw⟩
  exact ⟨V,hv,fun _ h _ k => sep _ (v h).2 _ (v k).2,xv,fun _ h => (v h).1⟩

omit [T2Space X] in
theorem cover (t : AFTower R) :
    ∃ D : Finset (Set X), (∀ V ∈ D, IsClopen V ∧ Thin R V) ∧ ∀ x, ∃ V ∈ D, x ∈ V := by
  classical
  choose V hv thin hvx _ using fun x : X => small t isOpen_univ (mem_univ x)
  obtain ⟨K,hK⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hv x).2)
    fun x _ => mem_iUnion.mpr ⟨x,hvx x⟩
  refine ⟨K.image V,?_,?_⟩
  · intro W hw; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw; exact ⟨hv x,thin x⟩
  · intro x
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hK (mem_univ x))
    exact ⟨V i,Finset.mem_image_of_mem _ hi,h⟩

theorem mark (t : AFTower R) (hu : IsClopen U) (hit : Hits R U)
    (ha : IsClopen A) (thin : Thin R A) (sub : A ⊆ U) :
    ∃ M, Mark R M ∧ M ⊆ U ∧ A ⊆ M := by
  classical
  obtain ⟨D,hd,all⟩ := cover t
  suffices h : ∃ M, IsClopen M ∧ Thin R M ∧ M ⊆ U ∧ A ⊆ M ∧
      ∀ V ∈ D, U ∩ V ⊆ sat R M by
    obtain ⟨M,hm,th,mu,am,meet⟩ := h
    refine ⟨M,⟨hm,th,?_⟩,mu,am⟩
    intro x
    obtain ⟨y,hy,r⟩ := hit x
    obtain ⟨V,hv,yv⟩ := all y
    exact sat_move t (meet V hv ⟨hy,yv⟩) (t.equiv.symm r)
  clear all
  induction D using Finset.induction_on with
  | empty => exact ⟨A,ha,thin,sub,Subset.rfl,by simp⟩
  | @insert V D _ ih =>
    obtain ⟨M,hm,th,mu,am,meet⟩ := ih (fun W hw => hd W (Finset.mem_insert_of_mem hw))
    obtain ⟨hv,tv⟩ := hd V (Finset.mem_insert_self _ _)
    let W := (U ∩ V) \ sat R M
    have no {x y} (hx : x ∈ W) (hy : y ∈ M) (r : R x y) : False := hx.2 ⟨y,hy,r⟩
    refine ⟨M ∪ W,hm.union ((hu.inter hv).diff (sat_cl t hm)),?_,
      union_subset mu (fun _ h => h.1.1),fun _ h => .inl (am h),?_⟩
    · rintro x (hx|hx) y (hy|hy) r
      · exact th hx hy r
      · exact (no hy hx (t.equiv.symm r)).elim
      · exact (no hx hy r).elim
      · exact tv hx.1.2 hy.1.2 r
    · intro L hl x hx
      by_cases h : x ∈ sat R M
      · obtain ⟨z,hz,r⟩ := h
        exact ⟨z,.inl hz,r⟩
      rcases Finset.mem_insert.mp hl with rfl|h'
      · exact sat_self t (.inr ⟨hx,h⟩)
      · exact (h (meet _ h' hx)).elim

theorem select (t : AFTower R) (hu : IsClopen U) (hit : Hits R U) :
    ∃ M, Mark R M ∧ M ⊆ U := by
  obtain ⟨M,hm,sub,_⟩ := mark t hu hit isClopen_empty (fun _ h => h.elim) (empty_subset _)
  exact ⟨M,hm,sub⟩

end Paper9.AF
