import Paper9.AbsorbTransfer
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular

/-! §6.2. Build an embedding by refining a common clopen base.
The finite levels are translates of the base. At step n choose
two new subbases in an old transversal, avoiding the old saturation
of the sparse set. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {Y : Set X}

structure Exhaustion (R : X → X → Prop) where
  T : ℕ → X → X → Prop
  tower : ∀ n, AFTower (T n)
  mono : ∀ ⦃m n⦄, m ≤ n → ∀ ⦃x y⦄, T m x y → T n x y
  union : ∀ x y, R x y ↔ ∃ n, T n x y

lemma exhaustion (hr : IsAF R) : Nonempty (Exhaustion R) := by
  obtain ⟨T,ht,inc,exh⟩ := hr
  refine ⟨T,ht,?_,exh⟩
  intro m n le x y h
  induction le with
  | refl => exact h
  | step _ ih => exact inc _ _ _ ih

variable (A : Exhaustion R)

lemma Exhaustion.sub (n : ℕ) {x y : X} (h : A.T n x y) : R x y :=
  (A.union x y).mpr ⟨n,h⟩

lemma closed_sat [CompactSpace X] (ht : AFTower R) (hy : IsClosed Y) : IsClosed (sat R Y) := by
  have eq : sat R Y = Prod.fst '' ({p : X × X | R p.1 p.2} ∩ Prod.snd ⁻¹' Y) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨(x,y),⟨h,hy⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨h,hb⟩,rfl⟩
      exact ⟨b,hb,h⟩
  rw [eq]
  exact ((ht.closed.inter (hy.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

variable [PerfectSpace X]

lemma other (hr : MinimalAF R) {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ y ∈ U, R x y ∧ y ≠ x := by
  have h : U \ {x} ∈ 𝓝[≠] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)) self_mem_nhdsWithin
  obtain ⟨y,r,hy,n⟩ := (hr.dense x).exists_mem_open (ho.sdiff isClosed_singleton)
    (nonempty_of_mem h)
  exact ⟨y,hy,r,n⟩

lemma outside (hr : MinimalAF R) (sp : Sparse R Y) (k : ℕ)
    {U : Set X} (ho : IsOpen U) (ne : U.Nonempty) : ∃ x ∈ U, x ∉ sat (A.T k) Y := by
  obtain ⟨x,hx⟩ := ne
  by_cases e : x ∈ sat (A.T k) Y
  · obtain ⟨a,ha,hxa⟩ := e
    obtain ⟨V,hv,vx,sep⟩ := (A.tower k).separated x
    obtain ⟨y,⟨uy,vy⟩,r,n⟩ := other hr (ho.inter hv) ⟨hx,vx⟩
    refine ⟨y,uy,?_⟩
    rintro ⟨b,hb,hyb⟩
    have eq := sp ha hb (hr.eqv.trans (hr.eqv.symm (A.sub k hxa))
      (hr.eqv.trans r (A.sub k hyb)))
    subst b
    exact n (sep y vy x vx ((A.tower k).equiv.trans hyb ((A.tower k).equiv.symm hxa)))
  · exact ⟨x,hx,e⟩

structure Stage (A : Exhaustion R) where
  k : ℕ
  U : Set X
  cl : IsClopen U
  ne : U.Nonempty
  f : Bits → X ≃ₜ X
  fin : (range f).Finite
  move : ∀ u z, A.T k z (f u z)

variable [CompactSpace X]

/-- Shrink into an old transversal on which all the finitely many
images have diameter below the prescribed size. -/
lemma patch (hr : MinimalAF R) (hy : IsClosed Y) (sp : Sparse R Y) (a : Stage A)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ a.U ∧
      (∀ x ∈ V, x ∉ sat (A.T a.k) Y) ∧
      (∀ x ∈ V, ∀ y ∈ V, A.T a.k x y → x = y) ∧
      ∀ u, ∀ x ∈ V, ∀ y ∈ V, dist (a.f u x) (a.f u y) < δ := by
  obtain ⟨x,hx,n⟩ := outside A hr sp a.k a.cl.isOpen a.ne
  obtain ⟨D,hd,dx,sep⟩ := (A.tower a.k).separated x
  have ev : ∀ᶠ z in 𝓝 x, ∀ f ∈ range a.f, dist (f z) (f x) < δ / 2 := by
    apply a.fin.eventually_all.mpr
    intro f _
    exact f.continuous.continuousAt (Metric.ball_mem_nhds _ (half_pos pos))
  obtain ⟨B,b,ob,bx⟩ := mem_nhds_iff.mp ev
  let V := a.U ∩ (sat (A.T a.k) Y)ᶜ ∩ D ∩ B
  have ov : IsOpen V := ((a.cl.isOpen.inter
    (closed_sat (A.tower a.k) hy).isOpen_compl).inter hd).inter ob
  refine ⟨V,ov,⟨x,⟨⟨hx,n⟩,dx⟩,bx⟩,fun _ h => h.1.1.1,fun _ h => h.1.1.2,
    fun _ h _ g => sep _ h.1.2 _ g.1.2,?_⟩
  intro u y h z g
  apply lt_of_le_of_lt (dist_triangle_right _ _ (a.f u x))
  exact (add_lt_add (b h.2 _ (mem_range_self u)) (b g.2 _ (mem_range_self u))).trans_eq
    (add_halves δ)

end Paper9.Absorb
