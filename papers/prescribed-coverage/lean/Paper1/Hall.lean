import Paper1.TutteLF

/-!
# Paper 1: Hall's inequality for arbitrary finite sets, inside a set of remaining vertices

These are the forms of Lemma 3.1 used in Section 4.6. As the paper remarks there, in a bipartite
graph the one-sided inequality gives the same inequality for arbitrary finite sets.
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- Hall's inequality with margin `η` for the finite subsets of `W`: a finite set that contains all
neighbors in `W` of a finite set `E ⊆ W` has at least `(1 + η) * |E|` elements. -/
def HallOn (G : SimpleGraph V) (W : Set V) (η : ℝ) : Prop :=
  ∀ E Y : Finset V, (∀ x ∈ E, x ∈ W) → (∀ x ∈ E, ∀ y ∈ W, G.Adj x y → y ∈ Y) →
    (1 + η) * (E.card : ℝ) ≤ Y.card

theorem HallOn.mono {η η' : ℝ} (h : HallOn G W η) (hη : η' ≤ η) : HallOn G W η' :=
  fun E Y hE hY => (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (h E Y hE hY)

/-- **Lemma 3.1, from Tutte to Hall**, inside `W`. The sides can be arbitrary sets. -/
theorem hallOn_of_tutteMargin {A : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ A ↔ y ∉ A)) {e : ℝ} (he : 0 ≤ e)
    (hT : TutteMargin G W e) : HallOn G W (2 * e) := by
  classical
  -- one side
  have key : ∀ E Y : Finset V, (∀ x ∈ E, x ∈ W) → (∀ x ∈ E, ∀ y ∈ E, ¬G.Adj x y) →
      (∀ x ∈ E, ∀ y ∈ W, G.Adj x y → y ∈ Y) → (1 + 2 * e) * (E.card : ℝ) ≤ Y.card := by
    intro E Y hE hind hY
    let S := Y.filter fun y => y ∈ W ∧ ∃ x ∈ E, G.Adj x y
    have hS : ∀ y, y ∈ S ↔ y ∈ Y ∧ y ∈ W ∧ ∃ x ∈ E, G.Adj x y := fun y => Finset.mem_filter
    have h1 := hT S (E.image fun x => {x}) (fun y hy => ((hS y).1 hy).2.1) (by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      refine ⟨by simp, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hE x hx, ?_, ?_, ?_⟩
      · intro y hy hyS
        rw [Finset.mem_singleton.1 hy] at hyS
        obtain ⟨_, _, z, hz, hzx⟩ := (hS x).1 hyS
        exact hind z hz x hx hzx
      · refine connected_of_spread ⟨x, Finset.mem_singleton_self x⟩ ?_
        rintro p ⟨a, ha, hpa⟩ _ y hy
        rw [Finset.mem_singleton.1 hy, ← Finset.mem_singleton.1 ha]
        exact hpa
      · intro y hy z hz hyz
        rw [Finset.mem_singleton.1 hy] at hyz
        exact Or.inr ((hS z).2 ⟨hY x hx z hz hyz, hz, x, hx, hyz⟩))
    rw [Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)] at h1
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (S.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_filter_le _ _
    have h3 : 0 ≤ e * ((S.card : ℝ) + E.card) := by positivity
    have h4 : e * (2 * (E.card : ℝ)) ≤ e * ((S.card : ℝ) + E.card) :=
      mul_le_mul_of_nonneg_left (by linarith) he
    linarith
  intro E Y hE hY
  have hsum : ∀ T : Finset V, (T.card : ℝ) =
      (T.filter fun x => x ∈ A).card + (T.filter fun x => x ∉ A).card := fun T => by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) fun x => x ∈ A).symm
  have h1 := key (E.filter fun x => x ∈ A) (Y.filter fun x => x ∉ A)
    (fun x hx => hE x (Finset.mem_filter.1 hx).1)
    (fun x hx y hy h => by
      obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, hyA⟩ := Finset.mem_filter.1 hy
      exact (hbip x (hE x hx) y (hE y hy) h).1 hxA hyA)
    (fun x hx y hy h => by
      obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hY x hx y hy h, (hbip x (hE x hx) y hy h).1 hxA⟩)
  have h2 := key (E.filter fun x => x ∉ A) (Y.filter fun x => x ∈ A)
    (fun x hx => hE x (Finset.mem_filter.1 hx).1)
    (fun x hx y hy h => by
      obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, hyA⟩ := Finset.mem_filter.1 hy
      exact hxA ((hbip x (hE x hx) y (hE y hy) h).2 hyA))
    (fun x hx y hy h => by
      obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hY x hx y hy h, ?_⟩
      by_contra hyA
      exact hxA ((hbip x (hE x hx) y hy h).2 hyA))
  rw [hsum E, hsum Y]
  linarith

/-- **Lemma 3.1, from Hall to Tutte**, inside `W`. -/
theorem tutteMargin_of_hallOn {A : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hη : 0 ≤ η)
    (hH : HallOn G W η) : TutteMargin G W (η / (2 + η)) := by
  classical
  intro S C hS hC
  -- the larger and the smaller side of each component
  let big : Finset V → Finset V := fun c =>
    if (c.filter fun x => x ∉ A).card < (c.filter fun x => x ∈ A).card then c.filter fun x => x ∈ A
    else c.filter fun x => x ∉ A
  let small : Finset V → Finset V := fun c =>
    if (c.filter fun x => x ∉ A).card < (c.filter fun x => x ∈ A).card then c.filter fun x => x ∉ A
    else c.filter fun x => x ∈ A
  have hbig : ∀ c, big c ⊆ c := fun c => by
    dsimp only [big]
    split_ifs <;> exact Finset.filter_subset _ _
  have hsum : ∀ c ∈ C, (big c).card + (small c).card = c.card := by
    intro c _
    have h := Finset.card_filter_add_card_filter_not (s := c) fun x => x ∈ A
    dsimp only [big, small]
    split_ifs <;> omega
  have hlt : ∀ c ∈ C, (small c).card + 1 ≤ (big c).card := by
    intro c hc
    have h := Finset.card_filter_add_card_filter_not (s := c) fun x => x ∈ A
    obtain ⟨r, hr⟩ := (hC c hc).odd
    dsimp only [big, small]
    split_ifs <;> omega
  have hopp : ∀ c ∈ C, ∀ x ∈ big c, ∀ y ∈ c, G.Adj x y → y ∈ small c := by
    intro c hc x hx y hy hxy
    have hxc := hbig c hx
    have h := hbip x ((hC c hc).sub x hxc) y ((hC c hc).sub y hy) hxy
    dsimp only [big, small] at hx ⊢
    split_ifs at hx ⊢ with hcase
    · exact Finset.mem_filter.2 ⟨hy, h.1 (Finset.mem_filter.1 hx).2⟩
    · refine Finset.mem_filter.2 ⟨hy, ?_⟩
      by_contra hyA
      exact (Finset.mem_filter.1 hx).2 (h.2 hyA)
  have hE : (C.biUnion big).card = ∑ c ∈ C, (big c).card :=
    Finset.card_biUnion fun c hc d hd hcd => Finset.disjoint_left.2 fun x hxc hxd =>
      hcd ((hC c hc).eq_of_mem (hC d hd) (hbig c hxc) (hbig d hxd))
  have hY : (S ∪ C.biUnion small).card ≤ S.card + ∑ c ∈ C, (small c).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have h1 := hH (C.biUnion big) (S ∪ C.biUnion small)
    (fun x hx => by
      obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.1 hx
      exact (hC c hc).sub x (hbig c hx))
    (fun x hx y hy hxy => by
      obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.1 hx
      rcases (hC c hc).closed x (hbig c hx) y hy hxy with h | h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, hopp c hc x hx y h hxy⟩)
      · exact Finset.mem_union_left _ h)
  have h2 : ∑ c ∈ C, c.card = ∑ c ∈ C, (big c).card + ∑ c ∈ C, (small c).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc => (hsum c hc).symm
  have h3 : ∑ c ∈ C, (small c).card + C.card ≤ ∑ c ∈ C, (big c).card := by
    have h := Finset.sum_le_sum hlt
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
  obtain ⟨f, hf⟩ : ∃ f, f = ∑ c ∈ C, (big c).card := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ c ∈ C, (small c).card := ⟨_, rfl⟩
  rw [← hf] at hE h2 h3
  rw [← hg] at hY h2 h3
  rw [hE] at h1
  have h2' : ∑ c ∈ C, (c.card : ℝ) = f + g := by exact_mod_cast h2
  have h3' : (g : ℝ) + C.card ≤ f := by exact_mod_cast h3
  have hY' : ((S ∪ C.biUnion small).card : ℝ) ≤ S.card + g := by exact_mod_cast hY
  rw [h2', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have h4 : 0 ≤ η * ((f : ℝ) - g - C.card) := mul_nonneg hη (by linarith)
  nlinarith

/-- **Hall's inequality with multiplicities** (Section 4.6). Give each vertex `v ∈ E` a multiplicity
`f v`, and let `g w` be at least `f v` for all neighbors `w` of `v`. Then the total of `g` exceeds the
total of `f` by the factor `1 + a`. -/
theorem HallOn.weighted {a : ℝ} (h : HallOn G W a) {E Y : Finset V} (hE : ∀ v ∈ E, v ∈ W)
    {f g : V → ℕ}
    (hfg : ∀ v ∈ E, 0 < f v → ∀ w ∈ W, G.Adj v w → w ∈ Y ∧ f v ≤ g w) :
    (1 + a) * ((∑ v ∈ E, f v : ℕ) : ℝ) ≤ ((∑ w ∈ Y, g w : ℕ) : ℝ) := by
  classical
  let J := E.sup f
  have hf : ∑ v ∈ E, f v = ∑ j ∈ Finset.range J, (E.filter fun v => j < f v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h1 : f v ≤ J := Finset.le_sup hv
    rw [← Finset.card_filter]
    have h2 : (Finset.range J).filter (fun j => j < f v) = Finset.range (f v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h2, Finset.card_range]
  have hg : ∑ j ∈ Finset.range J, (Y.filter fun w => j < g w).card ≤ ∑ w ∈ Y, g w := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.card_filter]
    calc ((Finset.range J).filter fun j => j < g w).card ≤ (Finset.range (g w)).card :=
          Finset.card_le_card fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      _ = g w := Finset.card_range _
  have h1 : ∀ j ∈ Finset.range J, (1 + a) * ((E.filter fun v => j < f v).card : ℝ) ≤
      (Y.filter fun w => j < g w).card := by
    intro j _
    refine h _ _ (fun v hv => hE v (Finset.mem_filter.1 hv).1) fun v hv w hw hvw => ?_
    obtain ⟨hv, hj⟩ := Finset.mem_filter.1 hv
    obtain ⟨h2, h3⟩ := hfg v hv (by omega) w hw hvw
    exact Finset.mem_filter.2 ⟨h2, by omega⟩
  calc (1 + a) * ((∑ v ∈ E, f v : ℕ) : ℝ)
      = ∑ j ∈ Finset.range J, (1 + a) * ((E.filter fun v => j < f v).card : ℝ) := by
        rw [hf, Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J, ((Y.filter fun w => j < g w).card : ℝ) := Finset.sum_le_sum h1
    _ ≤ ((∑ w ∈ Y, g w : ℕ) : ℝ) := by exact_mod_cast hg

end Paper1
