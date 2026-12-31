import Paper6.MarkGood

/-! # Lemma 1(b), §5.1. Controlling the components added to a good set. -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction

variable {Γ : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {G : EdgeCounts D} {l δ η : ℝ} {Δ a m : ℕ} {A R W : Finset Γ}

namespace EdgeCounts

/-- Closure under the edges of the induced graph. -/
def ClosedIn (G : EdgeCounts D) (T W : Finset Γ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ T, G.mult x y ≠ 0 → y ∈ W

/-- A component can be reached from any one of its vertices. -/
theorem component (G : EdgeCounts D) {x : Γ} (hx : x ∈ R) :
    ∃ W : Finset Γ, x ∈ W ∧ W ⊆ R ∧ G.ClosedIn R W ∧
      ∀ B : Finset Γ, G.ClosedIn R B → ∀ p ∈ W, p ∈ B → W ⊆ B := by
  let W := R.filter fun y => ∀ B, x ∈ B → G.ClosedIn R B → y ∈ B
  have cl : G.ClosedIn R W := by
    intro y hy z hz e
    refine mem_filter.mpr ⟨hz,fun B hb h => h y ((mem_filter.mp hy).2 B hb h) z hz e⟩
  refine ⟨W,mem_filter.mpr ⟨hx,fun _ h _ => h⟩,filter_subset _ _,cl,?_⟩
  intro B hB p hp hb
  have hxB : x ∈ B := by
    by_contra h
    have hc : G.ClosedIn R (R \ B) := by
      intro y hy z hz e
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hz,fun h' => hn (hB z h' y hr (by rwa [G.symm]))⟩
    exact (mem_sdiff.mp ((mem_filter.mp hp).2 _ (mem_sdiff.mpr ⟨hx,h⟩) hc)).2 hb
  exact fun _ hy => (mem_filter.mp hy).2 _ hxB hB

/-- Distances take every integer value from zero to a along the component. -/
theorem ball_size (hc : G.ClosedIn R W)
    (hc' : ∀ B : Finset Γ, G.ClosedIn R B → ∀ p ∈ W, p ∈ B → W ⊆ B)
    {p q : Γ} (hp : p ∈ W) (hq : q ∈ W) (h : a < D.d p q) :
    a + 1 ≤ (W.filter fun z => D.d p z ≤ a).card := by
  let T := W.filter fun z => D.d p z ≤ a
  have hs : range (a+1) ⊆ T.image (D.d p) := by
    intro r hr
    have hr' := mem_range.mp hr
    by_cases e : r = 0
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by simp [D.self]⟩,by rw [e,D.self]⟩
    by_contra hn
    let B := W.filter fun y => D.d p y < r
    have cb : G.ClosedIn R B := by
      intro y hy z hz ey
      obtain ⟨hw,lt⟩ := mem_filter.mp hy
      have hw' := hc y hw z hz ey
      have le := D.triangle p y z
      have := G.short ey
      refine mem_filter.mpr ⟨hw',?_⟩
      by_contra h'
      exact hn (mem_image.mpr ⟨z,mem_filter.mpr ⟨hw',by omega⟩,by omega⟩)
    have := (mem_filter.mp (hc' B cb p hp (mem_filter.mpr ⟨hp,by rw [D.self]; omega⟩) hq)).2
    omega
  simpa using (card_le_card hs).trans card_image_le


/-- Restoring just the prescribed vertices of a component costs at most
the degree bound times their number. -/
theorem component_bound (hd : G.Bounded Δ) (hl : δ < l) (ha : G.Good l A)
    {B : Finset Γ} (hs : A ∪ B ⊆ R)
    (hm : ∀ U : Finset Γ, A ∪ B ⊆ U → G.energy (l-δ) R ≤ G.energy (l-δ) U)
    (hw : W ⊆ R \ A) (hc : G.ClosedIn (R \ A) W) :
    δ * W.card ≤ (Δ : ℝ) * (W ∩ B).card := by
  let V := R \ W
  let T := W ∩ B
  have av : A ⊆ V := fun _ h => mem_sdiff.mpr
    ⟨hs (mem_union_left _ h),fun e => (mem_sdiff.mp (hw e)).2 h⟩
  have dis : Disjoint W V := Finset.disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 h
  have same : G.edges W V = G.edges W A := by
    apply sum_congr rfl
    intro x hx
    refine G.into_congr _ fun y e => ⟨fun hy => ?_,fun h => av h⟩
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
    by_contra no
    exact hn (hc x hx y (mem_sdiff.mpr ⟨hr,no⟩) e)
  have eq : W ∪ V = R := by
    ext x
    have : x ∈ W → x ∈ R := fun h => (mem_sdiff.mp (hw h)).1
    simp only [V,mem_union,mem_sdiff]
    tauto
  have lo := energy_union (G := G) (l := l-δ) dis
  rw [eq,same] at lo
  have up := hm (T ∪ V) (by
    intro x h
    rcases mem_union.mp h with e|e
    · exact mem_union_right _ (av e)
    by_cases f : x ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨f,e⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs h,f⟩))
  rw [energy_union (dis.mono_left inter_subset_left)] at up
  have bound : (G.boundary T : ℝ) ≤ Δ * (T.card : ℝ) := by exact_mod_cast hd.boundary_le T
  change δ * W.card ≤ (Δ : ℝ) * T.card
  linarith [ha W (fun _ h => (mem_sdiff.mp (hw h)).2),
    mul_nonneg (sub_nonneg.mpr hl.le) (Nat.cast_nonneg (α := ℝ) T.card),
    Nat.cast_nonneg (α := ℝ) (G.edges T V)]


/-- Separated prescribed sets cannot meet the same component. -/
theorem packing {ι : Type} {J : Finset ι} (p : J → Γ) (hp : ∀ i, p i ∈ W)
    (hsep : ∀ i j, i ≠ j → 2*a < D.d (p i) (p j))
    (hc : G.ClosedIn R W)
    (hc' : ∀ B : Finset Γ, G.ClosedIn R B → ∀ p ∈ W, p ∈ B → W ⊆ B)
    (hu : W.card ≤ J.card * a) (hne : W.Nonempty) :
    J.card = 1 ∧ ∀ i, ∀ x ∈ W, D.d x (p i) ≤ a := by
  have pos := card_pos.mpr hne
  have jp := Nat.pos_of_mul_pos_right (pos.trans_le hu)
  have one : J.card = 1 := by
    by_contra ne
    let B := fun i : J => W.filter fun y => D.d (p i) y ≤ a
    have lb (i : J) : a+1 ≤ (B i).card := by
      have ht : 1 < Fintype.card J := by rw [Fintype.card_coe]; omega
      let := Fintype.one_lt_card_iff_nontrivial.mp ht
      obtain ⟨j,hj⟩ := exists_ne i
      exact ball_size hc hc' (hp i) (hp j) (by have := hsep i j hj.symm; omega)
    have dis : (↑(univ : Finset J) : Set J).PairwiseDisjoint B := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun z hi hj => ?_
      have he := D.triangle (p i) z (p j)
      rw [D.symm z (p j)] at he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have := hsep i j hij
      omega
    have sub : univ.biUnion B ⊆ W := by
      intro x hx
      obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp h).1
    have low : J.card * (a+1) ≤ W.card := calc
      _ = ∑ _ : J, (a+1) := by simp
      _ ≤ ∑ i : J, (B i).card := sum_le_sum fun i _ => lb i
      _ = (univ.biUnion B).card := (card_biUnion dis).symm
      _ ≤ W.card := card_le_card sub
    rw [Nat.mul_succ] at low
    omega
  refine ⟨one,fun i x hx => ?_⟩
  rw [one,one_mul] at hu
  by_contra! he
  rw [D.symm] at he
  exact (Nat.not_succ_le_self a) ((ball_size hc hc' (hp i) hx he).trans
    ((card_filter_le _ _).trans hu))

end EdgeCounts


/-- Lemma 1(b). Cover every prescribed set, with a buffer of radius a.
The bound on a is multiplied through by the positive loss δ. -/
theorem lemma1b (hd : G.Bounded Δ) (he : G.Expands η) (_hp : 0 < l) (hl : l < η)
    (ha : G.Good l A) (hδ : 0 < δ) (hlt : δ < l) {ι : Type} (I : Finset ι)
    (F : ι → Finset Γ) (hm : ∀ i ∈ I, (F i).card ≤ m)
    (hb : (Δ : ℝ) * m ≤ δ * a)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, 2*a < D.d x y) :
    ∃ A' : Finset Γ, A ∪ I.biUnion F ⊆ A' ∧ G.Good (l-δ) A' ∧
      ∀ x ∈ A' \ A, ∃ i ∈ I, ∃ y ∈ F i, D.d x y ≤ a := by
  let B := I.biUnion F
  obtain ⟨V,hs,hg,hmin⟩ := EdgeCounts.minimize hd he (show l-δ < η by linarith) (A ∪ B)
  refine ⟨V,hs,hg,fun x hx => ?_⟩
  obtain ⟨W,hxw,hw,hc,hc'⟩ := G.component hx
  have hu := EdgeCounts.component_bound hd hlt ha hs hmin hw hc
  let J := I.filter fun i => ∃ y ∈ W, y ∈ F i
  have sub : J ⊆ I := filter_subset _ _
  have inc : W ∩ B ⊆ J.biUnion F := by
    intro z hz
    obtain ⟨hw',hb'⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hb'
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,z,hw',hy⟩,hy⟩
  have size : (W ∩ B).card ≤ J.card * m := calc
    _ ≤ (J.biUnion F).card := card_le_card inc
    _ ≤ ∑ i ∈ J, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ J, m := sum_le_sum fun i hi => hm i (sub hi)
    _ = _ := by simp
  have up : W.card ≤ J.card * a := by
    have sh : ((W ∩ B).card : ℝ) ≤ J.card * (m : ℝ) := by exact_mod_cast size
    have t : δ * W.card ≤ δ * (J.card * (a : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left sh (Nat.cast_nonneg Δ),
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) J.card)]
    exact_mod_cast le_of_mul_le_mul_left t hδ
  have picks : ∀ i : J, ∃ p ∈ W, p ∈ F i := fun i => (mem_filter.mp i.2).2
  choose p hp hp' using picks
  obtain ⟨one,near⟩ := EdgeCounts.packing p hp (a := a)
    (fun i j ne => hsep i (sub i.2) j (sub j.2) (fun e => ne (Subtype.ext e))
      _ (hp' i) _ (hp' j)) hc hc' up ⟨x,hxw⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  let t : J := ⟨i,hi⟩
  exact ⟨i,sub hi,p t,hp' t,near t x hxw⟩

end Paper6
