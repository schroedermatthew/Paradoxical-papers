import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Paper 4: counting the edges of an orbit graph (Lemmas 4 and 5)

A free group acts on `X`. Join `x` to `of i • x` by an edge with the label `i`. If the points lie in one
orbit and `r` elements generate the stabilizer, then every finite subgraph has at most `r - 1` more edges
than vertices. For the proof give each edge a bit. The sums of the bits along the `r` generators and along
one chosen walk to each other vertex determine all the bits.
-/

namespace Paper4

open MulAction

variable {I X : Type*} [MulAction (FreeGroup I) X]

/-- The step along the label `i`, adding the bit of the edge. -/
def bitStep (c : X → I → ZMod 2) (i : I) : Equiv.Perm (X × ZMod 2) where
  toFun p := (FreeGroup.of i • p.1, p.2 + c p.1 i)
  invFun p := ((FreeGroup.of i)⁻¹ • p.1, p.2 - c ((FreeGroup.of i)⁻¹ • p.1) i)
  left_inv p := by simp
  right_inv p := by simp

/-- The walk of a group element, adding the bits. -/
def bitWalk (c : X → I → ZMod 2) : FreeGroup I →* Equiv.Perm (X × ZMod 2) := FreeGroup.lift (bitStep c)

/-- The sum of the bits along the walk of `g` from `x`. -/
def bitSum (c : X → I → ZMod 2) (g : FreeGroup I) (x : X) : ZMod 2 := (bitWalk c g (x, 0)).2

theorem bitWalk_apply (c : X → I → ZMod 2) (g : FreeGroup I) (x : X) (t : ZMod 2) :
    bitWalk c g (x, t) = (g • x, t + bitSum c g x) := by
  have key : ∀ g : FreeGroup I, ∀ x t, (bitWalk c g (x, t)).1 = g • x ∧
      (bitWalk c g (x, t)).2 = t + (bitWalk c g (x, 0)).2 := by
    intro g
    induction g using FreeGroup.induction_on with
    | one => intro x t; simp
    | of i => intro x t; simp [bitWalk, bitStep]
    | inv_of i _ => intro x t; simp [bitWalk, bitStep, sub_eq_add_neg]
    | mul g h hg hh =>
      intro x t
      have e : ∀ t, bitWalk c h (x, t) = (h • x, t + (bitWalk c h (x, 0)).2) := fun t =>
        Prod.ext (hh x t).1 (hh x t).2
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e t, e 0]
      refine ⟨by rw [(hg _ _).1, mul_smul], ?_⟩
      rw [(hg _ _).2, (hg _ (0 + _)).2]
      ring
  exact Prod.ext (key g x t).1 (key g x t).2

theorem bitSum_mul (c : X → I → ZMod 2) (g h : FreeGroup I) (x : X) :
    bitSum c (g * h) x = bitSum c g (h • x) + bitSum c h x := by
  have h1 : bitWalk c (g * h) (x, 0) = bitWalk c g (bitWalk c h (x, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  rw [bitWalk_apply, bitWalk_apply, bitWalk_apply] at h1
  have h2 := congrArg Prod.snd h1
  simp only [zero_add] at h2
  rw [h2, add_comm]

@[simp] theorem bitSum_one (c : X → I → ZMod 2) (x : X) : bitSum c 1 x = 0 := by
  simp [bitSum]

@[simp] theorem bitSum_of (c : X → I → ZMod 2) (i : I) (x : X) : bitSum c (FreeGroup.of i) x = c x i := by
  simp [bitSum, bitWalk, bitStep]

theorem bitSum_inv (c : X → I → ZMod 2) (g : FreeGroup I) (x : X) :
    bitSum c g⁻¹ (g • x) = - bitSum c g x := by
  have h := bitSum_mul c g⁻¹ g x
  rw [inv_mul_cancel, bitSum_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **The edge count in one orbit.** Let `Y` be a finite set of points in the orbit of `x₀ ∈ Y`, and `K` a
finite set of edges between points of `Y`. If `r` elements generate the stabilizer of `x₀` in the free
group, then `|K| + 1 ≤ |Y| + r`. -/
theorem card_edges_le_of_generators {Y : Finset X} {K : Finset (X × I)}
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ FreeGroup.of e.2 • e.1 ∈ Y) {x₀ : X} (hx₀ : x₀ ∈ Y)
    (horb : ∀ y ∈ Y, ∃ g : FreeGroup I, g • x₀ = y) {r : ℕ} (h : Fin r → FreeGroup I)
    (hgen : stabilizer (FreeGroup I) x₀ ≤ Subgroup.closure (Set.range h))
    (hfix : ∀ k, h k • x₀ = x₀) : K.card + 1 ≤ Y.card + r := by
  classical
  choose! γ hγ using horb
  -- the bits, zero outside `K`
  let ext : (K → ZMod 2) → X → I → ZMod 2 := fun c x i => if e : (x, i) ∈ K then c ⟨(x, i), e⟩ else 0
  let Θ : (K → ZMod 2) → (Fin r → ZMod 2) × ({y // y ∈ Y.erase x₀} → ZMod 2) := fun c =>
    (fun k => bitSum (ext c) (h k) x₀, fun y => bitSum (ext c) (γ y) x₀)
  have hΘ : Function.Injective Θ := by
    intro c c' hcc
    have h1 : ∀ k, bitSum (ext c) (h k) x₀ = bitSum (ext c') (h k) x₀ := fun k =>
      congrFun (congrArg Prod.fst hcc) k
    have h2 : ∀ y (hy : y ∈ Y.erase x₀), bitSum (ext c) (γ y) x₀ = bitSum (ext c') (γ y) x₀ := fun y hy =>
      congrFun (congrArg Prod.snd hcc) ⟨y, hy⟩
    -- the sums agree on the stabilizer
    have h3 : ∀ g ∈ Subgroup.closure (Set.range h), g • x₀ = x₀ ∧
        bitSum (ext c) g x₀ = bitSum (ext c') g x₀ := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨k, rfl⟩ := hg
        exact ⟨hfix k, h1 k⟩
      | one => simp
      | mul g g' _ _ hg hg' =>
        refine ⟨by rw [mul_smul, hg'.1, hg.1], ?_⟩
        rw [bitSum_mul, bitSum_mul, hg'.1, hg.2, hg'.2]
      | inv g _ hg =>
        refine ⟨inv_smul_eq_iff.2 hg.1.symm, ?_⟩
        have e1 := bitSum_inv (ext c) g x₀
        have e2 := bitSum_inv (ext c') g x₀
        rw [hg.1] at e1 e2
        rw [e1, e2, hg.2]
    -- walks from `x₀` to the points of `Y`
    let δ : X → FreeGroup I := fun y => if y = x₀ then 1 else γ y
    have hδ : ∀ y ∈ Y, δ y • x₀ = y ∧ bitSum (ext c) (δ y) x₀ = bitSum (ext c') (δ y) x₀ := by
      intro y hy
      by_cases e : y = x₀
      · simp [δ, e]
      · simp only [δ, if_neg e]
        exact ⟨hγ y hy, h2 y (Finset.mem_erase.2 ⟨e, hy⟩)⟩
    funext ⟨⟨x, i⟩, he⟩
    obtain ⟨hx, hy⟩ := hK _ he
    set y := FreeGroup.of i • x with hydef
    have h4 : (δ y)⁻¹ * (FreeGroup.of i * δ x) ∈ stabilizer (FreeGroup I) x₀ := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, (hδ x hx).1, inv_smul_eq_iff]
      exact (hδ y hy).1.symm
    have h5 := (h3 _ (hgen h4)).2
    have h6 : ∀ c : X → I → ZMod 2, bitSum c ((δ y)⁻¹ * (FreeGroup.of i * δ x)) x₀ =
        - bitSum c (δ y) x₀ + (c x i + bitSum c (δ x) x₀) := by
      intro c
      rw [bitSum_mul, bitSum_mul, mul_smul, (hδ x hx).1, bitSum_of, ← bitSum_inv, (hδ y hy).1]
    rw [h6, h6, (hδ x hx).2, (hδ y hy).2] at h5
    have h7 : ext c x i = ext c' x i := by
      have := add_left_cancel h5
      exact add_right_cancel this
    simpa [ext, he] using h7
  have hcard := Fintype.card_le_of_injective Θ hΘ
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe,
    ← pow_add] at hcard
  have h8 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard
  rw [Finset.card_erase_of_mem hx₀] at h8
  have h9 : 1 ≤ Y.card := Finset.card_pos.2 ⟨x₀, hx₀⟩
  omega

/-- **Lemma 4 and the count (8).** If every stabilizer in the free group is cyclic, then every finite
subgraph of the orbit graph has at most as many edges as vertices. -/
theorem card_edges_le_of_mem {Y : Finset X} (hcyc : ∀ x ∈ Y, IsCyclic (stabilizer (FreeGroup I) x))
    {K : Finset (X × I)} (hK : ∀ e ∈ K, e.1 ∈ Y ∧ FreeGroup.of e.2 • e.1 ∈ Y) : K.card ≤ Y.card := by
  classical
  let q : X → Quotient (orbitRel (FreeGroup I) X) := fun x => Quotient.mk _ x
  have hq : ∀ (g : FreeGroup I) x, q (g • x) = q x := fun g x => Quotient.sound ⟨g, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise (s := K) (t := Y.image q) (f := fun e => q e.1)
      fun e he => Finset.mem_image_of_mem q (hK e he).1,
    Finset.card_eq_sum_card_fiberwise (s := Y) (t := Y.image q) (f := q)
      fun y hy => Finset.mem_image_of_mem q hy]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨⟨h, hh⟩, hgen⟩ := (hcyc x₀ hx₀).exists_generator
  have key := card_edges_le_of_generators (Y := Y.filter fun y => q y = q x₀)
    (K := K.filter fun e => q e.1 = q x₀) (fun e he => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      exact ⟨Finset.mem_filter.2 ⟨(hK e h1).1, h2⟩, Finset.mem_filter.2 ⟨(hK e h1).2, by rw [hq, h2]⟩⟩)
    (Finset.mem_filter.2 ⟨hx₀, rfl⟩) (fun y hy => by
      obtain ⟨g, hg⟩ := Quotient.exact (Finset.mem_filter.1 hy).2
      exact ⟨g, hg⟩) (r := 1) (fun _ => h) (fun g hg => by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨g, hg⟩)
      have hn' : h ^ n = g := congrArg Subtype.val hn
      rw [← hn']
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) n) fun _ => hh
  omega

theorem card_edges_le (hcyc : ∀ x : X, IsCyclic (stabilizer (FreeGroup I) x)) {Y : Finset X}
    {K : Finset (X × I)} (hK : ∀ e ∈ K, e.1 ∈ Y ∧ FreeGroup.of e.2 • e.1 ∈ Y) : K.card ≤ Y.card :=
  card_edges_le_of_mem (fun x _ => hcyc x) hK

/-- The count (8) for motions `s i` in a group: if the elements of the free group on the labels that fix a
vertex always form a cyclic group, then every finite set of edges `x — s i • x` has at most as many edges as
vertices. -/
theorem card_edges_le_of_motions_of_mem {Γ X I : Type*} [Group Γ] [MulAction Γ X] {s : I → Γ} {Y : Finset X}
    (hcyc : ∀ x ∈ Y, IsCyclic ((stabilizer Γ x).comap (FreeGroup.lift s)))
    {K : Finset (X × I)} (hK : ∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y) : K.card ≤ Y.card := by
  letI : MulAction (FreeGroup I) X := MulAction.compHom X (FreeGroup.lift s)
  have hsmul : ∀ (g : FreeGroup I) (x : X), g • x = FreeGroup.lift s g • x := fun _ _ => rfl
  refine card_edges_le_of_mem (I := I) (fun x hx => ?_) fun e he => ?_
  · have e : stabilizer (FreeGroup I) x = (stabilizer Γ x).comap (FreeGroup.lift s) := by
      ext g
      rw [mem_stabilizer_iff, hsmul, Subgroup.mem_comap, mem_stabilizer_iff]
    rw [e]
    exact hcyc x hx
  · rw [hsmul, FreeGroup.lift_apply_of]
    exact hK e he

/-! ### Lemma 5 -/

open Classical in
/-- **Lemma 5 (two directions)**, where only the points of the two sets need cyclic stabilizers. In Section 6.3 the text applies
Lemma 5 to the space without the point `c`. Here the sets `Y₁` and `Y₂` do not contain `c`. -/
theorem lemma5_of_mem {Γ X : Type*} [Group Γ] [MulAction Γ X] {g₁ g₂ : Γ} (Y₁ Y₂ : Finset X)
    (hcyc : ∀ x ∈ Y₁ ∪ Y₂, IsCyclic ((stabilizer Γ x).comap (FreeGroup.lift fun b : Bool => cond b g₁ g₂))) :
    (Y₁ ∩ Y₂).card ≤ (Y₁.filter fun x => g₁ • x ∉ Y₁).card + (Y₂.filter fun x => g₂ • x ∉ Y₂).card := by
  let K₁ : Finset (X × Bool) := (Y₁.filter fun x => g₁ • x ∈ Y₁).image fun x => (x, true)
  let K₂ : Finset (X × Bool) := (Y₂.filter fun x => g₂ • x ∈ Y₂).image fun x => (x, false)
  have h1 : (K₁ ∪ K₂).card ≤ (Y₁ ∪ Y₂).card := by
    refine card_edges_le_of_motions_of_mem hcyc fun e he => ?_
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
      exact ⟨Finset.mem_union_left _ h2, Finset.mem_union_left _ h3⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
      exact ⟨Finset.mem_union_right _ h2, Finset.mem_union_right _ h3⟩
  have h2 : (K₁ ∪ K₂).card = K₁.card + K₂.card := by
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun e h3 h4 => ?_)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h3
    obtain ⟨y, -, h5⟩ := Finset.mem_image.1 h4
    exact Bool.noConfusion (Prod.mk.inj h5).2
  have h3 : K₁.card = (Y₁.filter fun x => g₁ • x ∈ Y₁).card := Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have h4 : K₂.card = (Y₂.filter fun x => g₂ • x ∈ Y₂).card := Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  have h5 := Finset.card_filter_add_card_filter_not (s := Y₁) fun x => g₁ • x ∈ Y₁
  have h6 := Finset.card_filter_add_card_filter_not (s := Y₂) fun x => g₂ • x ∈ Y₂
  have h7 := Finset.card_union_add_card_inter Y₁ Y₂
  omega

/-- **Lemma 5 (two directions).** -/
theorem lemma5 {Γ X : Type*} [Group Γ] [MulAction Γ X] {g₁ g₂ : Γ}
    (hcyc : ∀ x : X, IsCyclic ((stabilizer Γ x).comap (FreeGroup.lift fun b : Bool => cond b g₁ g₂))) (Y₁ Y₂ : Finset X)
    [DecidableEq X] [DecidablePred fun x => g₁ • x ∉ Y₁] [DecidablePred fun x => g₂ • x ∉ Y₂] :
    (Y₁ ∩ Y₂).card ≤ (Y₁.filter fun x => g₁ • x ∉ Y₁).card + (Y₂.filter fun x => g₂ • x ∉ Y₂).card := by
  convert lemma5_of_mem Y₁ Y₂ fun x _ => hcyc x

/-! ### Lemma 4 in the form of the text -/

/-- **Lemma 4 (edges in an orbit).** Let `Y` be a finite nonempty set of points in one orbit of a free group, and let `K` be a
finite set of edges with both ends in `Y`. If `r` elements generate the stabilizer of a point of `Y`, then `|K| + 1 ≤ |Y| + r`. -/
theorem lemma4 {Y : Finset X} (horb : ∀ x ∈ Y, ∀ y ∈ Y, ∃ g : FreeGroup I, g • x = y) {K : Finset (X × I)}
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ FreeGroup.of e.2 • e.1 ∈ Y) {x₀ : X} (hx₀ : x₀ ∈ Y) {r : ℕ} {h : Fin r → FreeGroup I}
    (hgen : Subgroup.closure (Set.range h) = stabilizer (FreeGroup I) x₀) : K.card + 1 ≤ Y.card + r :=
  card_edges_le_of_generators hK hx₀ (horb x₀ hx₀) h hgen.ge fun k =>
    mem_stabilizer_iff.1 (hgen.le (Subgroup.subset_closure (Set.mem_range_self k)))

/-- **Lemma 4, the count (8).** If the stabilizers of the points of a finite set `Y` are cyclic, then a finite set of edges with
both ends in `Y` has at most as many elements as `Y`. -/
theorem lemma4_cyclic {Y : Finset X} (hcyc : ∀ x ∈ Y, IsCyclic (stabilizer (FreeGroup I) x)) {K : Finset (X × I)}
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ FreeGroup.of e.2 • e.1 ∈ Y) : K.card ≤ Y.card := card_edges_le_of_mem hcyc hK

/-- **Lemma 4 with trivial stabilizers.** Suppose that different points of `Y` get different elements `γ y` of the free group, and
that a step with the label `i` multiplies this element by the letter `i`. Then `Y` has more points than edges. The points are
compared with the free group, which acts on itself without fixed points. -/
theorem card_edges_lt_of_words {Z : Type*} {Y : Finset Z} (hne : Y.Nonempty) {step : I → Z → Z} {γ : Z → FreeGroup I}
    (hinj : Set.InjOn γ Y) {K : Finset (Z × I)}
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ step e.2 e.1 ∈ Y ∧ γ (step e.2 e.1) = FreeGroup.of e.2 * γ e.1) : K.card < Y.card := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have h1 := lemma4 (I := I) (X := FreeGroup I) (Y := Y.image γ) (K := K.image fun e => (γ e.1, e.2))
    (fun x _ y _ => ⟨y * x⁻¹, by rw [smul_eq_mul, inv_mul_cancel_right]⟩) (fun e he => by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h1, h2, h3⟩ := hK e' he'
      refine ⟨Finset.mem_image_of_mem _ h1, ?_⟩
      change FreeGroup.of e'.2 * γ e'.1 ∈ Y.image γ
      rw [← h3]
      exact Finset.mem_image_of_mem _ h2) (Finset.mem_image_of_mem γ hz₀) (r := 0) (h := Fin.elim0) (by
      rw [Set.range_eq_empty, Subgroup.closure_empty]
      refine le_antisymm bot_le fun g hg => ?_
      rw [mem_stabilizer_iff, smul_eq_mul] at hg
      exact mul_eq_right.1 hg)
  rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn, Nat.add_zero] at h1
  · exact h1
  · rintro e he e' he' h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (hinj (hK e he).1 (hK e' he').1 h3) h4

end Paper4
