import FOne.PatchCost

/-! # A common finite index type for all center fibers

For a center `w`, the index `i : ↥F` names `i⁻¹ • w`. Each point has one
selected index in its own fiber. Every other index forms an isolated
singleton, so all local problems use the same type in the universe of `G`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace FOne.Patch
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {m : ℕ}

structure Labels (F : Finset G) (z : X → X) where
  tag : X → ↥F
  obs : FinObs tag
  spec : ∀ x, (tag x).val • x = z x

/-- Take the first valid displacement in a fixed enumeration of `F`. -/
theorem exists_labels [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hz : Measurable z)
    (hf : ∀ x, Adj F x (z x)) : Nonempty (Labels F z) := by
  let valid (x : X) (i : ↥F) := i.val • x = z x
  have hv : FinObs valid :=
    obs_pi fun i => obs_prop (measurableSet_eq_fun (hm i.val) hz)
  let first (r : ↥F → Prop) (i : ↥F) := r i ∧ ∀ j, r j → F.equivFin i ≤ F.equivFin j
  have hex (x : X) : ∃ i, first (valid x) i := by
    obtain ⟨g, hg, he⟩ := hf x
    have hne : (univ.filter (valid x)).Nonempty :=
      ⟨⟨g, hg⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image _ F.equivFin hne
    exact ⟨i, (mem_filter.mp hi).2, fun j hj => hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  obtain ⟨tag, ho, ht⟩ := obs_choose (obs_map first hv) hex
  exact ⟨⟨tag, ho, fun x => (ht x).1⟩⟩

def point (w : X) (i : ↥F) : X := i.val⁻¹ • w

namespace Labels
variable (t : Labels F z) {w : X} {i j : ↥F}

def active (w : X) (i : ↥F) : Prop := t.tag (point w i) = i

theorem at_tag (x : X) : point (z x) (t.tag x) = x := by
  unfold point
  rw [← t.spec x, inv_smul_smul]

theorem tag_active (x : X) : t.active (z x) (t.tag x) := by
  unfold active
  rw [t.at_tag]

theorem at_center (hi : t.active w i) : z (point w i) = w := by
  rw [← t.spec (point w i), show t.tag (point w i) = i from hi]
  exact smul_inv_smul _ _

def neighbors (S : Finset G) (w : X) (i : ↥F) : Finset ↥F :=
  univ.filter fun j =>
    i = j ∨ (t.active w i ∧ t.active w j ∧ Adj S (point w i) (point w j))

theorem mem_neighbors :
    j ∈ t.neighbors S w i ↔
      i = j ∨ (t.active w i ∧ t.active w j ∧ Adj S (point w i) (point w j)) := by
  simp only [neighbors, mem_filter, mem_univ, true_and]

theorem neighbor_refl (S : Finset G) (w : X) (i : ↥F) : i ∈ t.neighbors S w i :=
  t.mem_neighbors.mpr (.inl rfl)

theorem neighbor_symm (hs : SymmMoves S) (hj : j ∈ t.neighbors S w i) :
    i ∈ t.neighbors S w j := by
  apply t.mem_neighbors.mpr
  rcases t.mem_neighbors.mp hj with he | ⟨hi, hj, hadj⟩
  · exact .inl he.symm
  · exact .inr ⟨hj, hi, adj_rev hs hadj⟩

theorem neighbor_active (hi : t.active w i) (hj : j ∈ t.neighbors S w i) : t.active w j := by
  rcases t.mem_neighbors.mp hj with rfl | h
  · exact hi
  · exact h.2.1

theorem neighbor_adj (hs : SymmMoves S) (hj : j ∈ t.neighbors S w i) :
    Adj S (point w i) (point w j) := by
  rcases t.mem_neighbors.mp hj with rfl | h
  · exact adj_self hs _
  · exact h.2.2

/-- No point is counted twice in any neighborhood, including at an unused index. -/
theorem neighbor_inj (S : Finset G) (w : X) (i : ↥F) :
    Set.InjOn (point (F := F) w) ↑(t.neighbors S w i) := by
  intro j hj k hk he
  by_cases hi : t.active w i
  · exact (show t.tag (point w j) = j from t.neighbor_active hi hj).symm.trans
      ((congrArg t.tag he).trans (t.neighbor_active hi hk))
  · have hj' := (t.mem_neighbors.mp hj).resolve_right (fun h => hi h.1)
    have hk' := (t.mem_neighbors.mp hk).resolve_right (fun h => hi h.1)
    exact hj'.symm.trans hk'

theorem image_subset (hs : SymmMoves S) (w : X) (i : ↥F) :
    (t.neighbors S w i).image (point w) ⊆ interior S z (point w i) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  refine mem_interior.mpr ⟨t.neighbor_adj hs hj, ?_⟩
  rcases t.mem_neighbors.mp hj with rfl | ⟨hi, hj, _⟩
  · rfl
  · exact (t.at_center hi).trans (t.at_center hj).symm

/-- For selected indices the entire interior neighborhood is represented. -/
theorem image_eq (hs : SymmMoves S) (hi : t.active w i) :
    (t.neighbors S w i).image (point w) = interior S z (point w i) := by
  refine Finset.Subset.antisymm (t.image_subset hs w i) ?_
  intro y hy
  obtain ⟨hadj, hsame⟩ := mem_interior.mp hy
  have hw : w = z y := (t.at_center hi).symm.trans hsame
  have he : point w (t.tag y) = y := by rw [hw, t.at_tag]
  refine mem_image.mpr ⟨t.tag y, t.mem_neighbors.mpr (.inr ⟨hi, ?_, ?_⟩), he⟩
  · rw [hw]
    exact t.tag_active y
  · rw [he]
    exact hadj

theorem obs_neighbors [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G) :
    FinObs (t.neighbors S) := by
  have ha (i : ↥F) : MeasurableSet {w | t.active w i} :=
    (t.obs.2 i).preimage (hm i.val⁻¹)
  apply obs_pi
  intro i
  let link (w : X) (j : ↥F) :=
    i = j ∨ (t.active w i ∧ t.active w j ∧ Adj S (point w i) (point w j))
  have hlink : FinObs link := by
    apply obs_pi
    intro j
    apply obs_prop
    by_cases h : i = j
    · simp [link, h]
    · simp only [link, h, false_or]
      exact (ha i).inter ((ha j).inter (measurable_adj hm S (hm i.val⁻¹) (hm j.val⁻¹)))
  let mask (r : ↥F → Prop) := univ.filter r
  have he : (fun w => t.neighbors S w i) = fun w => mask (link w) := by
    funext w
    ext j
    simp only [t.mem_neighbors, mask, mem_filter, mem_univ, true_and, link]
  rw [he]
  exact obs_map mask hlink

theorem cell (hs : SymmMoves S) {P : ℝ} (hd : (S.card : ℝ) ≤ Real.exp P)
    (U : X → Vec m) (a : X → X → Vec m) (w : X) :
    Cell P (t.neighbors S w) (fun i => exterior S z P U a (point w i))
      (fun i => border S z (point w i)) := by
  refine ⟨t.neighbor_refl S w, fun _ _ => t.neighbor_symm hs, ?_,
    fun i => exterior_nonneg S z P U a (point w i), fun _ h => exterior_inside P U a h⟩
  intro i
  apply le_trans _ hd
  apply Nat.cast_le.mpr
  rw [← card_image_of_injOn (t.neighbor_inj S w i)]
  exact (card_le_card (t.image_subset hs w i)).trans
    ((card_le_card (filter_subset _ _)).trans card_image_le)

/-- Outside the local graph the input skew field is set to zero on
nonedges of the original graph, where observability is not assumed. -/
def coeff (S : Finset G) (a : X → X → Vec m) (w : X) (i j : ↥F) : Vec m :=
  cut S a (point w i) (point w j)

theorem obs_coeff [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) {a : X → X → Vec m}
    (ha : ∀ g ∈ S, FinObs (fun x => a x (g • x))) :
    FinObs (coeff (F := F) S a) :=
  obs_pi fun i => obs_pi fun j => obs_cut hm (hm i.val⁻¹) (hm j.val⁻¹) ha

omit [MeasurableSpace X] in
theorem coeff_skew (hs : SymmMoves S) {a : X → X → Vec m} (ha : Skew a) (w : X) :
    Skew (coeff (F := F) S a w) :=
  fun i j k => cut_skew hs ha (point w i) (point w j) k

/-- For the inputs the relabeled cost is exact on selected indices and a
lower bound on isolated spare indices. -/
theorem old_cost (hs : SymmMoves S) (n : ℕ) (P : ℝ) (A : X → Tests m)
    (U R : X → Vec m) (a : X → X → Vec m) (w : X) (i : ↥F) :
    let C := cost n P (t.neighbors S w) (fun j => exterior S z P U a (point w j))
      (fun j => A (point w j)) (fun j => U (point w j)) (fun j => R (point w j)) (coeff S a w) i
    C ≤ total n P S A U R a (point w i) ∧
      (t.active w i → C = total n P S A U R a (point w i)) := by
  dsimp only
  have h := cost_image n P (t.neighbors S w) (point w) (exterior S z P U a) A U R a
    (fun j => U (point w j)) (fun j => R (point w j)) (coeff S a w) i
    (t.neighbor_inj S w i) rfl rfl (fun _ _ => rfl)
    (fun _ hj => cut_of_adj a (t.neighbor_adj hs hj))
  rw [h, total_split n P S z]
  exact ⟨cost_mono n P _ _ _ _ _ _ (t.image_subset hs w i),
    fun hi => cost_congr n P _ _ _ _ _ _ (t.image_eq hs hi)⟩

end Labels
end FOne.Patch
