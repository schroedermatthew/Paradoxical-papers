import Paper9.GTypeFinal
import Paper9.CoverPackPieces

/-! §3.2. The classical finite presentation by compact open bisections.
The source patches partition the input stack. The target patches are
disjoint, with equality of types when they cover the target as well. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

/-- A finite family of compact open bisections with fixed source and
target rows and sheets. Empty members are harmless. -/
structure Charts (E : Etale X D) (A B : Set (X × I)) (m n : ℕ) where
  K : Type
  [fin : Finite K]
  left : K → Fin m
  right : K → Fin n
  input : K → I
  output : K → I
  U : K → Set D
  nice : ∀ k, IsCompact (U k) ∧ IsOpen (U k) ∧ InjOn E.src (U k) ∧ InjOn E.dst (U k)
  dom : ∀ k d, d ∈ U k → (E.src d,input k) ∈ A
  cod : ∀ k d, d ∈ U k → (E.dst d,output k) ∈ B
  cover : ∀ i (x : A), ∃ k d, d ∈ U k ∧ left k = i ∧ (E.src d,input k) = x.val
  disjoint_dom : ∀ k l d e, d ∈ U k → e ∈ U l → left k = left l →
    (E.src d,input k) = (E.src e,input l) → k = l
  disjoint_cod : ∀ k l d e, d ∈ U k → e ∈ U l → right k = right l →
    (E.dst d,output k) = (E.dst e,output l) → k = l

attribute [instance] Charts.fin

def Charts.Onto (c : E.Charts A B m n) : Prop :=
  ∀ j (y : X × I), y ∈ B → ∃ k d, d ∈ c.U k ∧ c.right k = j ∧ (E.dst d,c.output k) = y

variable [TopologicalSpace I] [DiscreteTopology I]

/-- Restrict a bisection around the chosen arrow of each input.
Its source is open, which proves continuity of the arrow choice. -/
theorem Charts.to_arrow (c : E.Charts A B m n) :
    ∃ p : E.ArrowPacking A B m n, p.Onto ↔ c.Onto := by
  choose k d mem row src using c.cover
  have eq (i) (x : A) (l e) (u : e ∈ c.U l) (r : c.left l = i)
      (s : (E.src e,c.input l) = x.val) : k i x = l ∧ d i x = e := by
    have a := c.disjoint_dom _ _ _ _ (mem i x) u ((row i x).trans r.symm)
      ((src i x).trans s.symm)
    subst l
    exact ⟨rfl,(c.nice _).2.2.1 (mem i x) u (Prod.mk.inj ((src i x).trans s.symm)).1⟩
  have near (i) (x : A) (W : Set D) (o : IsOpen W) (m : d i x ∈ W) :
      ∀ᶠ y in 𝓝 x, k i y = k i x ∧ d i y ∈ W := by
    let V := c.U (k i x) ∩ W
    have openV := E.src_local.isOpenMap V ((c.nice _).2.1.inter o)
    have u : x.val.1 ∈ E.src '' V := ⟨d i x,⟨mem i x,m⟩,(Prod.mk.inj (src i x)).1⟩
    have v : x.val.2 ∈ ({c.input (k i x)} : Set I) := (Prod.mk.inj (src i x)).2.symm
    filter_upwards [(continuous_fst.comp continuous_subtypeVal).continuousAt (openV.mem_nhds u),
      (continuous_snd.comp continuous_subtypeVal).continuousAt
        ((isOpen_discrete _).mem_nhds v)] with y hy h
    obtain ⟨e,w,t⟩ := hy
    obtain ⟨a,b⟩ := eq i y _ e w.1 (row i x) (Prod.ext t (Eq.symm h))
    exact ⟨a,b.symm ▸ w.2⟩
  have lc (i) : IsLocallyConstant (k i) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun x => (near i x univ isOpen_univ (mem_univ _)).mono fun _ h => h.1
  refine ⟨⟨d,fun i x => c.output (k i x),fun i x => c.right (k i x),?_,
    fun i => (lc i).comp c.output,fun i => (lc i).comp c.right,
    fun i x => (Prod.mk.inj (src i x)).1,fun i x => c.cod _ _ (mem i x),?_⟩,?_⟩
  · intro i
    apply continuous_def.mpr
    intro W o
    exact isOpen_iff_mem_nhds.mpr fun x m => (near i x W o m).mono fun _ h => h.2
  · intro i j x y r sh ar
    have a := c.disjoint_cod _ _ _ _ (mem i x) (mem j y) r (Prod.ext ar sh)
    have b := (c.nice _).2.2.2 (mem i x) (a.symm ▸ mem j y) ar
    exact ⟨(row i x).symm.trans ((congrArg c.left a).trans (row j y)),Subtype.ext
      ((src i x).symm.trans ((Prod.ext (congrArg E.src b)
        (congrArg c.input a)).trans (src j y)))⟩
  constructor
  · intro h j y m
    obtain ⟨i,x,r,g⟩ := h j y m
    exact ⟨k i x,d i x,mem i x,r,g⟩
  intro h j y m
  obtain ⟨l,e,u,r,g⟩ := h j y m
  let x : A := ⟨(E.src e,c.input l),c.dom _ _ u⟩
  obtain ⟨a,b⟩ := eq (c.left l) x l e u rfl rfl
  refine ⟨c.left l,x,?_,?_⟩
  · exact (congrArg c.right a).trans r
  exact (Prod.ext (congrArg E.dst b) (congrArg c.output a)).trans g

variable [Finite I] [CompactSpace X]

/-- Split a packing by its two rows and its two sheets. -/
theorem ArrowPacking.to_charts (p : E.ArrowPacking A B m n) (a : IsClopen A) :
    ∃ c : E.Charts A B m n, p.Onto ↔ c.Onto := by
  refine ⟨⟨(Fin m × Fin n) × I × I,fun k => k.1.1,fun k => k.1.2,fun k => k.2.1,
    fun k => k.2.2,fun k => p.piece k.1.1 k.1.2 k.2.1 k.2.2,
    fun _ => p.bisection a _ _ _ _,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro k _ ⟨x,⟨hx,_,_⟩,rfl⟩
    rw [p.src,← hx]
    exact x.property
  · rintro k _ ⟨x,⟨_,hx,_⟩,rfl⟩
    rw [← hx]
    exact p.into _ _
  · intro i x
    exact ⟨((i,p.row i x),x.val.2,p.sheet i x),p.arrow i x,⟨x,⟨rfl,rfl,rfl⟩,rfl⟩,
      rfl,Prod.ext (p.src _ _) rfl⟩
  · rintro ⟨⟨i,j⟩,s,t⟩ ⟨⟨i',j'⟩,s',t'⟩ _ _ ⟨x,⟨hx,sx,rx⟩,rfl⟩ ⟨y,⟨hy,sy,ry⟩,rfl⟩ h e
    change i = i' at h
    subst i'
    rw [p.src,p.src,← hx,← hy] at e
    have : x = y := Subtype.ext e
    subst y
    exact Prod.ext (Prod.ext rfl (rx.symm.trans ry))
      (Prod.ext (hx.symm.trans hy) (sx.symm.trans sy))
  · rintro k l _ _ ⟨x,⟨hx,sx,rx⟩,rfl⟩ ⟨y,⟨hy,sy,ry⟩,rfl⟩ h e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨i,rfl⟩ := p.inj _ _ _ _ (rx.trans (h.trans ry.symm)) (sx.trans (v.trans sy.symm)) u
    exact Prod.ext (Prod.ext i h) (Prod.ext (hx.symm.trans hy) v)
  constructor
  · intro h j y m
    obtain ⟨i,x,r,g⟩ := h j y m
    exact ⟨((i,j),x.val.2,p.sheet i x),p.arrow i x,⟨x,⟨rfl,rfl,r⟩,rfl⟩,rfl,g⟩
  intro h j y m
  obtain ⟨k,_,⟨x,⟨_,s,t⟩,rfl⟩,r,g⟩ := h j y m
  refine ⟨k.1.1,x,t.trans r,?_⟩
  rw [s]
  exact g

variable [T2Space X] [ZeroDimensionalSpace X] (E)

/-- §3.2. Type equality is exactly equidecomposition by a finite
family of compact open bisections. -/
theorem units_eq_charts (a : IsClopen A) (b : IsClopen B) :
    E.ofUnits A a = E.ofUnits B b ↔ ∃ c : E.Charts A B 1 1, c.Onto := by
  rw [E.units_eq]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨c,e⟩ := p.to_charts a
    exact ⟨c,e.mp h⟩
  rintro ⟨c,h⟩
  obtain ⟨p,e⟩ := c.to_arrow
  exact ⟨p,e.mpr h⟩

/-- §3.2. With any numbers of rows, comparison is precisely
packing by a finite family of compact open bisections. -/
theorem units_le_charts (a : IsClopen A) (b : IsClopen B) (m n : ℕ) :
    m • E.ofUnits A a ≤ n • E.ofUnits B b ↔ Nonempty (E.Charts A B m n) := by
  rw [E.units_le]
  exact ⟨fun ⟨p⟩ => ⟨(p.to_charts a).choose⟩,fun ⟨c⟩ => ⟨c.to_arrow.choose⟩⟩

end Paper9.Cut.Etale
