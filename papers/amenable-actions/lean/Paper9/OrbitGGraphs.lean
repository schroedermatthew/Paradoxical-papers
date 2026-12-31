import Paper9.OrbitGControl
import Paper9.AbsorbInvariant

/-! Disjoint Borel graphs of the finite family of moves in (C1).
The first occurrence of a target is selected separately at each source. -/

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {D N : Subgroup G} {R : X → X → Prop} [MeasurableSpace X] [BorelSpace X]

structure Graphs (R : X → X → Prop) (I : Type) where
  J : Finset I
  f : I → X ≃ₜ X
  U : I → Set X
  meas : ∀ i, MeasurableSet (U i)
  mov : ∀ i, ∀ x ∈ U i, R x (f i x)
  sep : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ U i, x ∈ U j → f i x = f j x → i = j
  cover : ∀ x y, R x y → ∃ i ∈ J, x ∈ U i ∧ f i x = y

theorem graphs [Countable G] (c : Control D N R) : Nonempty (Graphs R G) := by
  obtain ⟨J,_,h⟩ := c.bound
  obtain ⟨n,inj⟩ := exists_injective_nat G
  let f (g : G) : X ≃ₜ X := Homeomorph.smul g
  let L (i) := J.filter fun j => n j < n i
  let U (i) := {x | R x (f i x)} ∩ ⋂ j ∈ L i, {x | f i x ≠ f j x}
  have first {x i j} (hj : j ∈ J) (u : x ∈ U i) (e : f i x = f j x) : n i ≤ n j :=
    le_of_not_gt fun lt => mem_iInter₂.mp u.2 j (Finset.mem_filter.mpr ⟨hj,lt⟩) e
  refine ⟨⟨J,f,U,?_,fun _ _ h => h.1,?_,?_⟩⟩
  · intro i
    exact (c.closed.preimage (continuous_id.prodMk (f i).continuous)).measurableSet.inter
      ((L i).measurableSet_biInter fun j _ =>
        (isOpen_ne_fun (f i).continuous (f j).continuous).measurableSet)
  · intro i hi j hj x u v e
    exact inj (le_antisymm (first hj u e) (first hi v e.symm))
  · intro x y r
    obtain ⟨a,ha,e⟩ := h _ _ r
    obtain ⟨i,hi,m⟩ := Finset.exists_min_image (J.filter fun g => f g x = y) n
      ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩
    obtain ⟨ji,ie⟩ := Finset.mem_filter.mp hi
    refine ⟨i,ji,⟨show R x (f i x) by rwa [ie],mem_iInter₂.mpr ?_⟩,ie⟩
    intro j hj eq
    obtain ⟨jj,lt⟩ := Finset.mem_filter.mp hj
    exact lt.not_ge (m j (Finset.mem_filter.mpr ⟨jj,eq.symm.trans ie⟩))

variable {I : Type}

namespace Graphs
variable (L : Graphs R I)

def out (A : Set X) (i : I) := L.U i ∩ A
def into (A : Set X) (i : I) := L.f i '' (L.out A i)
def count (V : I → Set X) (x : X) := (L.J.filter (fun i => x ∈ V i)).card

omit [BorelSpace X] in
theorem out_count (A : Set X) {x} (hx : x ∈ A) :
    L.count (L.out A) x = {y | R x y}.ncard := by
  unfold count
  rw [← Set.ncard_coe_finset]
  refine ncard_congr (fun i _ => L.f i x) ?_ ?_ ?_
  · intro i hi
    exact L.mov i _ (Finset.mem_filter.mp hi).2.1
  · intro i j hi hj e
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hj
    exact L.sep _ a _ c x b.1 d.1 e
  · intro y r
    obtain ⟨i,hi,u,e⟩ := L.cover _ _ r
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,u,hx⟩,e⟩

omit [BorelSpace X] in
theorem into_count (A : Set X) (y) :
    L.count (L.into A) y = {x | R x y ∧ x ∈ A}.ncard := by
  unfold count
  rw [← Set.ncard_coe_finset]
  refine ncard_congr (fun i _ => (L.f i).symm y) ?_ ?_ ?_
  · intro i hi
    obtain ⟨x,⟨u,a⟩,rfl⟩ := (Finset.mem_filter.mp hi).2
    rw [Homeomorph.symm_apply_apply]; exact ⟨L.mov _ _ u,a⟩
  · intro i j hi hj e
    obtain ⟨a,x,⟨u,_⟩,rfl⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,z,⟨v,_⟩,k⟩ := Finset.mem_filter.mp hj
    rw [Homeomorph.symm_apply_apply,← k,Homeomorph.symm_apply_apply] at e
    subst z
    exact L.sep _ a _ c x u v k.symm
  · rintro x ⟨r,a⟩
    obtain ⟨i,hi,u,e⟩ := L.cover _ _ r
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,x,⟨u,a⟩,e⟩,by rw [← e,Homeomorph.symm_apply_apply]⟩

end Graphs
end Paper9.OrbitG
