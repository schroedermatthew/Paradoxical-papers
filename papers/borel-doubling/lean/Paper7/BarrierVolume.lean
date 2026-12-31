import Paper7.BarrierReceipts

/-! # Paper 7 §13.2. Upper bound for rooted orbit growth -/

open Paper7.Growth Paper7.Threshold Classical

namespace Paper7.TreeGame

variable {n : ℕ} (x : X n)

noncomputable local instance : DecidableEq (X n) := fun x y => Classical.propDecidable (x = y)

noncomputable def orbit (k : ℕ) := reach turn {x} k

noncomputable def layer (k : ℕ) := orbit x (k+1) \ orbit x k

theorem prev {y : X n} {k : ℕ} (hy : y ∈ layer x k) :
    ∃ i ∈ (star y).activeSet, turn i y ∈ orbit x k := by
  obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp hy
  unfold orbit at h
  rw [reach] at h
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp h).resolve_left ne)
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨i,Finset.mem_union.mpr (active.mp ?_),by rw [invol]; exact hz⟩
  rw [invol]
  exact fun e => ne (e ▸ hz)

variable [NeZero n]

theorem layers (k : ℕ) : (layer x k).card ≤ 2*(2*n)^(k+1) := by
  have card (y : X n) : (star y).activeSet.card = 2*n+1 := by
    rw [Star.activeSet,Finset.card_union_of_disjoint (star y).sep,
      (star y).sizeIn,(star y).sizeOut]
    omega
  induction k with
  | zero =>
    have sub : layer x 0 ⊆ (star x).activeSet.image (fun i => turn i x) := by
      intro y hy
      obtain ⟨i,_,hi⟩ := prev x hy
      have e : turn i y = x := by simpa [orbit,reach] using hi
      have e' : turn i x = y := by rw [← e,invol]
      refine Finset.mem_image.mpr ⟨i,Finset.mem_union.mpr (active.mp ?_),e'⟩
      rw [e']
      exact fun he => (Finset.mem_sdiff.mp hy).2 (by simp [orbit,reach,he])
    have hn : 0 < n := by
      exact Nat.pos_of_ne_zero (NeZero.ne n)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_image_le.trans
    rw [card,pow_one]
    omega
  | succ k ih =>
    let S (y : X n) := (star y).activeSet.filter (fun i => turn i y ∉ orbit x k)
    let F (y : X n) := (S y).image fun i => turn i y
    have sub : layer x (k+1) ⊆ (layer x k).biUnion F := by
      intro y hy
      obtain ⟨i,_,hi⟩ := prev x hy
      have ne := (Finset.mem_sdiff.mp hy).2
      have small : y ∉ orbit x k := by
        intro h
        apply ne
        unfold orbit
        rw [reach]
        exact Finset.mem_union_left _ h
      have out : turn i y ∉ orbit x k := by
        intro h
        apply ne
        unfold orbit
        rw [reach]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,h,invol i _⟩⟩)
      refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hi,out⟩,
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
          (active.mp ?_),by rw [invol]; exact small⟩,invol i _⟩⟩
      rw [invol]
      exact fun e => ne (e.symm ▸ hi)
    have le (y) (hy : y ∈ layer x k) : (F y).card ≤ 2*n := by
      obtain ⟨i,hi,h⟩ := prev x hy
      have sub' : S y ⊆ (star y).activeSet.erase i := by
        intro j hj
        obtain ⟨hmem,hne⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hmem⟩
      apply Finset.card_image_le.trans
      apply (Finset.card_le_card sub').trans
      rw [Finset.card_erase_of_mem hi,card]
      omega
    apply (Finset.card_le_card sub).trans
    apply le_trans Finset.card_biUnion_le
    apply (Finset.sum_le_sum le).trans
    rw [Finset.sum_const,smul_eq_mul,pow_succ _ (k+1),← mul_assoc 2 ((2*n)^(k+1))]
    exact Nat.mul_le_mul_right _ ih

theorem orbit_card (k : ℕ) : (orbit x k).card ≤ 4*(2*n)^k := by
  induction k with
  | zero => simp [orbit,reach]
  | succ k ih =>
    have h := layers x k
    unfold layer at h
    rw [Finset.card_sdiff,Finset.inter_comm] at h
    have inter : (orbit x (k+1) ∩ orbit x k).card ≤ (orbit x k).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hn := Nat.mul_le_mul_left ((2*n)^k) (show 2 ≤ 2*n by
      have := Nat.pos_of_ne_zero (NeZero.ne n)
      omega)
    rw [← pow_succ] at hn
    omega

open Filter Topology

noncomputable def counts (A : Set (X n)) (x : X n) (r : ℕ) : ℝ :=
  ((orbit x r).filter (· ∈ A)).card

theorem growth_of_pieces (K : ℕ) {A : Set (X n)} (h : Barrier.Complete turn A)
    {w : ℕ → ℝ} (hw : ∀ r, 0 ≤ w r) (hs : Summable w)
    (realize : ∀ (N : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (words : ℕ → ℕ → ℕ → Fin (2*n)),
      StrictMono N → (∀ j, 2*j+K+2 ≤ N j) →
      (∀ j, PrefixCode (Finset.Ico (N j) (N (j+2))) (d j) (words j)) →
      ∃ x : X n, ∀ j, Odd j → ∀ r ∈ Finset.Ico (N j) (N (j+2)), d j r ≤ r-j-K-2 →
        ∃ t : (Fin (r-j-K-2-d j r) → Fin (2*n)) → X n, Function.Injective t ∧
          (∀ i, ∃ u : List (Palette n), u.length ≤ r-(K+1) ∧ u.foldr turn x = t i) ∧
          ∀ i, h.dist (t i) ≤ K+1) :
    ∃ x : X n, (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, c*w r*(2*n:ℝ)^r ≤ counts A x r) ∧
      Tendsto (fun r => counts A x r ^ ((r:ℝ)⁻¹)) atTop (𝓝 (2*n:ℝ)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq : 1 < ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 2*n)
  obtain ⟨N,d,p,hm,hn',hp,_,est⟩ := prescription hq K hw hs
  obtain ⟨x,hit⟩ := realize N d p hm hn' hp
  let B := (Fintype.card (Palette n)+1)^(K+1)
  have M : 0 < B := by unfold B; positivity
  have up (r : ℕ) : counts A x r ≤ 4 * ((2*n:ℕ):ℝ)^r := by
    unfold counts
    exact_mod_cast (Finset.card_filter_le (orbit x r) (· ∈ A)).trans (orbit_card x r)
  refine ⟨x,?_⟩
  have goal := est (counts A x) 4 B (by exact_mod_cast M)
    (by intro r; unfold counts; positivity) (Eventually.of_forall up)
  push_cast at goal
  apply goal
  intro j hj r hr fit
  obtain ⟨t,inj,path,near⟩ := hit j hj r hr fit
  have rk := (hn' j).trans (Finset.mem_Ico.mp hr).1
  have recd := receipts turn invol h x r (r-(K+1)) (K+1) (2*n)
    (r-j-K-2-d j r) (by omega) t inj path near
  unfold B counts orbit
  exact_mod_cast recd

end Paper7.TreeGame

