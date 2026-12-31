import Paper8.LayerSuccessor
import Paper8.FiniteSets

/-! Lemma 3 over a finite-orbit subgroup. A conjugate lifted modulo the
subgroup can introduce an error on the right. The error acts on y, so
it costs at most one extra index in the finite orbit of y. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8
namespace FiniteMoves

variable {G Q R X : Type} [Group G] [Group Q] [Group R] [MulAction G X]
  {F T Z : Finset G} {U : Set X} {u : G} {π : G →* Q}

lemma modulo (ρ : G →* R) (ht : ∀ t ∈ T, π t = 1)
    (hz : ∀ s ∈ kernelDiff π F, ∀ t ∈ T,
      ρ ((u⁻¹ * s * u) * t * (u⁻¹ * s * u)⁻¹) ∈ Z.image ρ)
    {g : G} (hg : g ∈ kernelDiff π (moves F T u)) :
    ∃ s ∈ kernelDiff π F, ∃ b ∈ T⁻¹ * Z, ∃ k ∈ ρ.ker,
      g * u = u * b * (u⁻¹ * s * u) * k := by
  obtain ⟨d,hd,e,he,hl,rfl⟩ := mem_kernelDiff.mp hg
  obtain ⟨f,hf,t,hmem,rfl⟩ := mem_moves.mp hd
  obtain ⟨f',hf',t',hmem',rfl⟩ := mem_moves.mp he
  rw [move_label ht hmem,move_label ht hmem'] at hl
  have hs : f⁻¹ * f' ∈ kernelDiff π F := mem_kernelDiff.mpr ⟨f,hf,f',hf',hl,rfl⟩
  obtain ⟨z,hm,eq⟩ := mem_image.mp (hz _ hs _ hmem')
  let a := u⁻¹ * (f⁻¹ * f') * u
  refine ⟨_,hs,_,mem_mul.mpr ⟨t⁻¹,by simpa using hmem,z,hm,rfl⟩,
    (z * a)⁻¹ * (a * t'),?_,?_⟩
  · change ρ ((z * a)⁻¹ * (a * t')) = 1
    rw [map_mul,map_inv,map_mul,eq]
    unfold a
    simp only [map_mul,map_inv]
    group
  · unfold a
    group

lemma sources_over (ρ : G →* R) {m : ℕ} (base : Layer.OrbitSize ρ.ker X m)
    (ht : ∀ t ∈ T, π t = 1)
    (hz : ∀ s ∈ kernelDiff π F, ∀ t ∈ T,
      ρ ((u⁻¹ * s * u) * t * (u⁻¹ * s * u)⁻¹) ∈ Z.image ρ)
    (uniq : ∀ z : X, ∀ b ∈ T⁻¹ * Z, ∀ b' ∈ T⁻¹ * Z,
      b • z ∈ U → b' • z ∈ U → b • z = b' • z) (y : X) :
    (sourcePoints π (moves F T u) ((fun x => u • x) '' U) (u • y)).card ≤
      (kernelDiff π F).card * m := by
  obtain ⟨E,hE,card⟩ := base y
  let D := sourcePoints π (moves F T u) ((fun x => u • x) '' U) (u • y)
  let z (s : ↥(kernelDiff π F) × E) := (u⁻¹ * s.1.val * u) • s.2.val
  have code (a : D) : ∃ s, ∃ b ∈ T⁻¹ * Z,
      b • z s ∈ U ∧ u • b • z s = a.val := by
    obtain ⟨hg,x,hx,he⟩ := mem_filter.mp a.property
    obtain ⟨g,hm,heq⟩ := mem_image.mp hg
    obtain ⟨s,hs,b,hb,k,hk,eq⟩ := modulo ρ ht hz hm
    have hy : k • y ∈ E := by
      change _ ∈ (↑E : Set X)
      rw [hE]
      exact MulAction.mem_orbit_iff.mpr ⟨⟨k,hk⟩,rfl⟩
    have hv : u • b • (u⁻¹ * s * u) • k • y = a.val := by
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← eq,mul_smul]
      exact heq
    exact ⟨(⟨s,hs⟩,⟨_,hy⟩),b,hb,(smul_left_cancel u (he.trans hv.symm)) ▸ hx,hv⟩
  choose s b hb hin eq using code
  have inj : Function.Injective s := by
    intro a a' he
    have ha := hin a
    have ea := eq a
    rw [he] at ha ea
    rw [uniq _ _ (hb a) _ (hb a') ha (hin a')] at ea
    exact Subtype.ext (ea.symm.trans (eq a'))
  simpa only [Fintype.card_prod,Fintype.card_coe,card] using Fintype.card_le_of_injective s inj

end FiniteMoves

open FiniteMoves
variable {G Q R X : Type} [Group G] [Group Q] [Group R] [Infinite Q] [Countable G]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]

theorem lemma3_over (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    {m : ℕ} (base : Layer.OrbitSize ρ.ker X m)
    (A : Subgroup R) (hA : A ≤ ψ.ker) (conj : FiniteConjugation ψ A)
    (horb : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let π := ψ.comp ρ
  let : Infinite X := ⟨fun _ => horb hne.choose (Set.toFinite _)⟩
  obtain ⟨p,hp,t⟩ := ht
  have hits := (minimal_iff_hits G X).mp hm
  obtain ⟨O,v,ho,hn,inside,disjoint⟩ := disjoint_translates hits p hv hne
  obtain ⟨C,F,hc,hco,hf⟩ := compact_return hm ho hn
  obtain ⟨T,hT,size,shrink⟩ := finite_neighborhood (A.comap ρ) horb (F.card ^ 3 * m)
  obtain ⟨Z,_,lifts⟩ := conj ((kernelDiff π F).image ρ) (T.image ρ)
    (by rintro _ he; obtain ⟨s,h,rfl⟩ := mem_image.mp he; exact kernelDiff_ker π F s h)
    (by rintro _ he; obtain ⟨s,h,rfl⟩ := mem_image.mp he; exact hT _ h)
  obtain ⟨B,he,_⟩ := Layer.lift_moves (X := X) ρ hρ Z
  obtain ⟨U,P,hu,hP,sub,hint,sep,uniq⟩ := shrink (T⁻¹ * B)
  refine proposition2b π (hs.comp hρ) hp t ha v inside disjoint (F.image π) hits P hint ?_
  intro h
  obtain ⟨r,w,good⟩ := lifts p (ρ ∘ h)
  choose u eq using fun i => hρ (w i)
  have ker (a) (ha : a ∈ T) : π a = 1 := hA (hT a ha)
  refine ⟨r,u,fun i => ⟨by change ψ (ρ (u i)) = _; rw [eq]; exact (good i).1,?_⟩⟩
  have hz (s) (hs' : s ∈ kernelDiff π F) (a) (ht' : a ∈ T) :
      ρ (((u i)⁻¹ * s * u i) * a * ((u i)⁻¹ * s * u i)⁻¹) ∈ B.image ρ := by
    simp only [map_mul,map_inv,eq,he]
    exact (good i).2 _ (mem_image_of_mem ρ hs') _ (mem_image_of_mem ρ ht')
  refine point_quotient_cover π (D := moves F T (u i)) (hP.image (continuous_const_smul _))
    (isOpenMap_smul _ _ hu) (Set.image_mono sub) hc ho hco ?_ ?_
  · intro d hd
    obtain ⟨f,hmem,a,hmem',rfl⟩ := mem_moves.mp hd
    rw [move_label ker hmem']
    exact mem_image_of_mem _ hmem
  · rintro _ ⟨y,hy,rfl⟩
    refine ((sources_over ρ base ker hz uniq y).trans
      (Nat.mul_le_mul_right m (Growth.diff_card π F))).trans_lt ?_
    apply Nat.lt_of_mul_lt_mul_left (a := F.card)
    rw [← mul_assoc,← pow_succ']
    exact size.trans_le (targets π hf _ y (sep y (sub hy)))

end Paper8
