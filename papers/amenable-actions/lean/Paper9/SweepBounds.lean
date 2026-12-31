import Paper9.SweepLayer
import Paper9.SweepAll

/-! Charge an exposed level to a new point of the enlarged layer
and the label of the motion exposing it. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Tower.Sweep
variable {G X : Type} [Group G] [MulAction G X] {T F H : Finset G} {η : ℝ}
    {P : Set X} {x : X}

lemma layer_bound (done : Settled T F η P x) (j : ℕ) :
    η * ((layer F x j).filter fun y => y ∉ P).card ≤
      (T.card : ℝ) * ((layer (T*F) x j \ layer F x j).card : ℝ) := by
  let C := layer F x j
  let Z := layer (T*F) x j \ C
  have witness (y : X) : ∃ g : G, y ∈ C → g ∈ F ∧ g • x = y := by
    by_cases h : y ∈ C
    · obtain ⟨g,hg⟩ := mem_image.mp (mem_filter.mp h).1
      exact ⟨g,fun _ => hg⟩
    exact ⟨1,fun u => (h u).elim⟩
  choose r hr using witness
  let S := C.image r
  have sub : S ⊆ F := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact (hr _ hy).1
  have rep (g) (hg : g ∈ S) : g • x ∈ C ∧ r (g • x) = g := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    rw [(hr y hy).2]
    exact ⟨hy,rfl⟩
  have inj : Set.InjOn (fun g : G => g • x) S := by
    intro g hg h hh e
    exact (rep _ hg).2.symm.trans ((congrArg r e).trans (rep _ hh).2)
  let D := S.filter (fun g => ∃ t ∈ T, (t*g) • x ∉ C)
  have shape : Shape T S D x := by
    refine ⟨inj,fun g hg n t ht => ?_⟩
    have m : (t*g) • x ∈ C := by
      by_contra bad
      exact n (mem_filter.mpr ⟨hg,t,ht,bad⟩)
    exact ⟨_,mem_image_of_mem r m,(hr _ m).2.symm⟩
  have eq : (live S P x).card = (C.filter fun y => y ∉ P).card := by
    have h : (live S P x).image (fun g => g • x) = C.filter (fun y => y ∉ P) := by
      ext y
      constructor
      · intro u
        obtain ⟨g,hg,rfl⟩ := mem_image.mp u
        obtain ⟨m,n⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨(rep _ m).1,n⟩
      intro u
      obtain ⟨m,n⟩ := mem_filter.mp u
      exact mem_image.mpr ⟨r y,mem_filter.mpr
        ⟨mem_image_of_mem r m,by rwa [(hr y m).2]⟩,(hr y m).2⟩
    rw [← h]
    exact (card_image_iff.mpr (inj.mono (filter_subset _ _))).symm
  have d : D.card ≤ T.card * Z.card := by
    rw [← card_product]
    have m (g) (hg : g ∈ D) : ∃ t ∈ T, (t*g) • x ∈ Z := by
      obtain ⟨s,t,ht,n⟩ := mem_filter.mp hg
      refine ⟨t,ht,mem_sdiff.mpr ⟨?_,n⟩⟩
      rw [mul_smul]
      exact transfer t (fun u hu => mem_mul.mpr ⟨_,ht,_,hu,rfl⟩) _ _ (rep g s).1
    choose! k hk using m
    apply card_le_card_of_injOn (fun g => (k g,(k g*g) • x))
    · exact fun g hg => mem_product.mpr (hk _ hg)
    intro g hg h hh e
    have u : k g = k h := congrArg Prod.fst e
    have v : (k g*g) • x = (k h*h) • x := congrArg Prod.snd e
    rw [u,mul_smul,mul_smul] at v
    exact inj (mem_filter.mp hg).1 (mem_filter.mp hh).1 (MulAction.injective _ v)
  have l := done S sub D ((filter_subset _ _).trans sub) shape
  unfold Thin at l
  rw [eq] at l
  exact l.trans (by exact_mod_cast d)

theorem density (done : Settled T F η P x) (one : 1 ∈ T) :
    η * (live F P x).card ≤ (T.card : ℝ) * ((T*F).card - (F.card : ℝ)) := by
  have s : F ⊆ T*F := fun g hg => mem_mul.mpr ⟨1,one,g,hg,one_mul _⟩
  let n := (T*F).card
  have b : F.card ≤ n := card_le_card s
  have h := sum_le_sum (s := range n) (fun j _ => layer_bound done j)
  have add (j : ℕ) : layer F x j ⊆ layer (T*F) x j := by
    intro y hy
    simpa using transfer (H := T*F) 1
      (fun g hg => mem_mul.mpr ⟨1,one,g,hg,rfl⟩) x j hy
  have eq : (∑ j ∈ range n, ((layer (T*F) x j \ layer F x j).card : ℝ)) =
      (T*F).card - (F.card : ℝ) := by
    simp_rw [card_sdiff_of_subset (add _), Nat.cast_sub (card_le_card (add _))]
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,all_count x (le_refl n),all_count x b]
  rw [← mul_sum,← mul_sum,← Nat.cast_sum,layer_count _ _ b,eq] at h
  exact h

end Paper9.Tower.Sweep
