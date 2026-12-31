import Paper8.Subgroup
import Paper8.TowerFamilies

/-! §§7.1 and 7.3. Take the tower levels before choosing the finite
difference set. After that choice, test every difference at once. -/

open Finset Paper8.Tower
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G Q J X : Type} [Group G] [Group Q] [Fintype J] {p : ℕ}

/-- Transport the families for H to the whole quotient by right cosets. -/
theorem levels (π : G →* Q) (hs : Function.Surjective π)
    (H : Subgroup Q) [Infinite H] (tw : Towers H p) (J : Type) [Fintype J] :
    ∃ (u : J × Fin p → G) (B : J × Fin p → Set Q),
      (∀ j z, ∃ i, π (u (j,i)) * z ∈ B (j,i)) ∧
      ∀ i j z, z ∈ B i → z ∈ B j → i = j := by
  obtain ⟨A,q,sep,cover⟩ := tw.families {1} J
  obtain ⟨r,hr⟩ := SubgroupCase.coordinate H
  choose u hu using fun i => hs ((q i)⁻¹).val
  refine ⟨u,fun i => r ⁻¹' A i,?_,?_⟩
  · intro j z
    obtain ⟨i,h⟩ := cover j (r z)
    refine ⟨i,?_⟩
    change r (π (u (j,i)) * z) ∈ A (j,i)
    rwa [hu,hr]
  · intro i j z hi hj
    let e : (↑({1} : Finset H) : Set H) := ⟨1,mem_singleton_self _⟩
    exact (sep i j e e (r z) (r z) hi hj rfl).1

variable [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A point and a quotient label select at most p source indices.
This estimate is uniform in the number of charts and in the sizes of the
fibers of the quotient map on the tested differences. -/
theorem sources (π : G →* Q) (ha : TopologicallyAmenable G X) (hp : 0 < p)
    (u : J × Fin p → G) (B : J × Fin p → Set Q)
    (cov : ∀ j z, ∃ i, π (u (j,i)) * z ∈ B (j,i))
    (sep : ∀ i j z, z ∈ B i → z ∈ B j → i = j)
    (U : J → Set X) (ho : ∀ j, IsOpen (U j)) (hc : ∀ x, ∃ j, x ∈ U j)
    (L : Finset G) :
    ∃ (W : J × Fin p → Set X) (active : X → Q → Finset (J × Fin p)),
      (∀ i, IsOpen (W i)) ∧ (∀ x, ∃ i, u i • x ∈ W i) ∧
      (∀ i, W i ⊆ (fun x => u i • x) '' U i.1) ∧
      (∀ x q, (active x q).card ≤ p) ∧
      ∀ x i g, g ∈ L → g • x ∈ W i → i ∈ active x (π g) := by
  let δ := (1 / (p:ℝ) - 1 / ((p:ℝ)+1)) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))) (by norm_num)
  let test := L ∪ univ.image u
  obtain ⟨μ,hμ,hn,ht,he⟩ := ha test δ hδ
  let A (i : J × Fin p) (q : Q) := {z : G | q * π z ∈ B i}
  let W (i : J × Fin p) := ((fun x : X => u i • x) '' U i.1) ∩
    {y : X | 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' B i) (μ y)}
  let active (x : X) (q : Q) := univ.filter fun i => 1 / ((p:ℝ)+1) < mass (A i q) (μ x)
  have approx (x : X) (i : J × Fin p) (g : G) (hg : g ∈ test) :
      |mass (π ⁻¹' B i) (μ (g • x)) - mass (A i (π g)) (μ x)| < δ := by
    apply lt_of_le_of_lt _ (he g hg x)
    apply move_estimate
    intro z
    simp only [A,Set.mem_ofPred_eq,Set.mem_preimage,map_mul]
  refine ⟨W,active,?_,?_,fun _ _ h => h.1,?_,?_⟩
  · exact fun i => (isOpenMap_smul (u i) _ (ho i.1)).inter
      (isOpen_lt continuous_const ((continuous_mass _).comp hμ))
  · intro x
    obtain ⟨j,hj⟩ := hc x
    obtain ⟨i,hi⟩ := large_member hp (μ x) (hn x) (ht x)
      (fun i => A (j,i) (π (u (j,i)))) (fun z => cov j (π z))
    have hh := (abs_lt.mp (approx x (j,i) _ (mem_union_right _ (mem_image_of_mem u
      (mem_univ (j,i)))))).1
    refine ⟨(j,i),⟨x,hj,rfl⟩,?_⟩
    change 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' B (j,i)) (μ (u (j,i) • x))
    unfold δ at *
    linarith only [hi,hh,hδ]
  · intro x q
    rw [← Fintype.card_coe]
    exact SubgroupCase.count_heavy (μ x) (hn x) (ht x) (fun i : active x q => A i.val q)
      (fun _ _ z a b => Subtype.ext (sep _ _ (q * π z) a b))
      (fun i => (mem_filter.mp i.property).2)
  · intro x i g hg h
    have hx : 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' B i) (μ (g • x)) := h.2
    have hh := (abs_lt.mp (approx x i g (mem_union_left _ hg))).2
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hx,hh]⟩

end Paper8.Layer
