import Paper8.LayerAbelian

/-! §7.4 when the entire kernel has finite orbits. Use the coset
argument of §4.1 on quotient labels and multiply the source budget by
the common orbit size. All open sets remain on the original space. -/

open Finset Paper8.Tower
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G Q X : Type} [Group G] [Group Q] [MulAction G X] {p b : ℕ}

lemma projected_moves [Nonempty X] (π : G →* Q) (hs : Function.Surjective π)
    (h : SubgroupTowers Q) {F : Finset G} {C : Set X} (hf : ReturnCover F C) (b : ℕ) :
    ∃ (H : Subgroup Q) (p : ℕ) (S : Finset Q) (D : Finset G), 0 < p ∧ Towers H p ∧
      (∀ x : X, b * (p * S.card) < (readings π D C x).card) ∧
      ∀ z ∈ (D⁻¹ * D).image π, ∃ (a : H) (s : S), z = a.val * s.val := by
  let E := F.image π
  let S := E⁻¹ * E
  have h1 : 1 ∈ S := by
    obtain ⟨f,hf'⟩ := hf.nonempty.image π
    exact mem_mul.mpr ⟨_,mem_inv.mpr ⟨f,hf',rfl⟩,f,hf',inv_mul_cancel _⟩
  obtain ⟨H,p,hp,tower,hinf⟩ := h S ⟨1,h1⟩
  let n := b * (p * S.card) + 1
  obtain ⟨t,ht,sep⟩ := SubgroupCase.pack E hinf n
  choose u hu using fun i => hs (t i)
  let make (k : F × Fin n) := k.1.val * u k.2
  let D := univ.image make
  refine ⟨H,p,S,D,hp,tower,?_,?_⟩
  · intro x
    choose f hm hx using fun i => hf (u i • x)
    let d (i : Fin n) := f i * u i
    let r (i : Fin n) : readings π D C x := ⟨(π (d i),d i • x),mem_readings.mpr
      ⟨⟨_,mem_image_of_mem make (mem_univ (⟨f i,hm i⟩,i)),rfl⟩,
        by change (f i * u i) • x ∈ C; rw [mul_smul]; exact hx i⟩⟩
    have hi : Function.Injective r := by
      intro i j eq
      have e : π (d i) = π (d j) := congrArg (fun z => z.val.1) eq
      simp only [d,map_mul,hu] at e
      exact sep _ _ ⟨_,mem_image_of_mem π (hm i)⟩ ⟨_,mem_image_of_mem π (hm j)⟩ e
    have hn := Fintype.card_le_of_injective r hi
    rw [Fintype.card_fin, Fintype.card_coe] at hn
    exact Nat.lt_of_succ_le hn
  · intro z hz
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
    obtain ⟨e,he,f,hf',rfl⟩ := mem_mul.mp hg
    obtain ⟨w,hw,rfl⟩ := mem_inv.mp he
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨c,j⟩,_,rfl⟩ := mem_image.mp hf'
    let s := (π a.val)⁻¹ * π c.val
    have hS : s ∈ S := mem_mul.mpr
      ⟨_,mem_inv.mpr ⟨_,mem_image_of_mem π a.property,rfl⟩,_,mem_image_of_mem π c.property,rfl⟩
    have hi : t i ∈ H := by simpa using ht i 1 h1
    refine ⟨⟨_,H.mul_mem (H.inv_mem hi) (ht j s hS)⟩,⟨s,hS⟩,?_⟩
    change π ((a.val * u i)⁻¹ * (c.val * u j)) = (t i)⁻¹ * (s * t j * s⁻¹) * s
    simp only [s,map_mul,map_inv,hu]
    group

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

omit [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X] in
lemma selected_bound (π : G →* Q) (base : OrbitSize π.ker X b)
    (L : Finset G) (U : Set X) (x : X) :
    (readings π L U x).card ≤ ((L.filter fun g => g • x ∈ U).image π).card * b := by
  apply le_trans _ (reading_bound π base (L.filter fun g => g • x ∈ U) x)
  apply card_le_card
  intro z hz
  obtain ⟨⟨g,hg,rfl⟩,hy⟩ := mem_readings.mp hz
  exact mem_readings.mpr ⟨⟨_,mem_filter.mpr ⟨hg,hy⟩,rfl⟩,trivial⟩

omit [CompactSpace X] [ContinuousConstSMul G X] in
theorem projected_sources (π : G →* Q) (hs : Function.Surjective π)
    (ha : TopologicallyAmenable G X) (base : OrbitSize π.ker X b) (hp : 0 < p)
    (S : Finset Q) (L : Finset G) (A : Fin p → Set Q) (q : Fin p → Q)
    (color : ↥(L.image π) → S) (cover : ∀ z : Q, ∃ i, (q i)⁻¹ * z ∈ A i)
    (sep : ∀ (l m : ↥(L.image π)) i j z, color l = color m →
      l.val * z ∈ A i → m.val * z ∈ A j → l = m ∧ i = j) :
    ∃ (u : Fin p → G) (U : Fin p → Set X), (∀ i, IsOpen (U i)) ∧
      (∀ x, ∃ i, u i • x ∈ U i) ∧
      ∀ x, (∑ i, (readings π L (U i) x).card) ≤ b * (p * S.card) := by
  choose u hu using fun i => hs (q i)⁻¹
  let δ := (1 / (p:ℝ) - 1 / ((p:ℝ)+1)) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))) (by norm_num)
  let test := L ∪ univ.image u
  obtain ⟨μ,hμ,hn,ht,he⟩ := ha test δ hδ
  let U (i : Fin p) := {y : X | 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' A i) (μ y)}
  let shifted (i : Fin p) (t : Q) := {z : G | t * π z ∈ A i}
  have approx (x : X) (i : Fin p) (g : G) (hg : g ∈ test) :
      |mass (π ⁻¹' A i) (μ (g • x)) - mass (shifted i (π g)) (μ x)| < δ := by
    apply lt_of_le_of_lt _ (he g hg x)
    apply move_estimate
    intro z
    simp only [shifted,Set.mem_ofPred_eq,Set.mem_preimage,map_mul]
  refine ⟨u,U,fun i => isOpen_lt continuous_const ((continuous_mass _).comp hμ),?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := large_member hp (μ x) (hn x) (ht x)
      (fun i => shifted i (q i)⁻¹) (fun z => cover (π z))
    have hh := (abs_lt.mp (approx x i _ (mem_union_right _ (mem_image_of_mem u (mem_univ i))))).1
    rw [hu] at hh
    refine ⟨i,?_⟩
    change 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' A i) (μ (u i • x))
    unfold δ at *
    linarith only [hi,hh,hδ]
  · intro x
    let J (i : Fin p) := (L.filter fun g => g • x ∈ U i).image π
    let T := Σ i, ↥(J i)
    have witness (z : T) : ∃ g ∈ L, g • x ∈ U z.1 ∧ π g = z.2.val := by
      obtain ⟨g,hg,hq⟩ := mem_image.mp z.2.property
      exact ⟨_,(mem_filter.mp hg).1,(mem_filter.mp hg).2,hq⟩
    choose g hg hy hq using witness
    let move (z : T) : ↥(L.image π) := ⟨z.2.val,mem_image.mpr ⟨_,hg z,hq z⟩⟩
    have bound : Fintype.card T ≤ p * Fintype.card S := by
      refine SubgroupCase.count_colors (fun s => color (move s)) (μ x) (hn x) (ht x)
        (fun s => shifted s.1 (move s).val) ?_ ?_
      · rintro ⟨i,l⟩ ⟨j,m⟩ z h hl hm
        obtain ⟨e,rfl⟩ := sep _ _ i j (π z) h hl hm
        exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun r : ↥(L.image π) => r.val) e))
      · intro s
        have hx : 1 / ((p:ℝ)+1) + δ < mass (π ⁻¹' A s.1) (μ (g s • x)) := hy s
        have hh := (abs_lt.mp (approx x s.1 _ (mem_union_left _ (hg s)))).2
        rw [hq] at hh
        exact lt_of_not_ge fun h => by change mass (shifted s.1 s.2.val) (μ x) ≤ _ at h; linarith only [hx,hh,h]
    simp only [T,Fintype.card_sigma,Fintype.card_coe] at bound
    refine (sum_le_sum (fun i _ => selected_bound π base L (U i) x)).trans ?_
    rw [← sum_mul,mul_comm b]
    exact Nat.mul_le_mul_right _ bound

theorem finite_quotient [Nonempty X] (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (base : OrbitSize π.ker X b)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨C,F,hc,sub,hf⟩ := compact_return hm hv hne
  obtain ⟨H,p,S,D,hp,tw,lo,rep⟩ := projected_moves π hs hq hf b
  obtain ⟨A,q,color,cov,sep⟩ := SubgroupCase.cosets tw S ((D⁻¹ * D).image π) rep
  obtain ⟨u,U,ho,cover,hi⟩ := projected_sources π hs ha base hp S _ A q color cov sep
  exact finish π D U u ho cover hc hv sub (fun x => (hi x).trans_lt (lo x))
end Paper8.Layer
