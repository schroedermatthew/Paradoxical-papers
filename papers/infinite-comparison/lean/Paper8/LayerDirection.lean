import Paper8.LayerLabel

/-! §6. The two alternatives use the same comparison test. Choose a
separated list before the lift u, then take the finite set B after u. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G Q R X : Type} [Group G] [Group Q] [Group R]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

theorem direction [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (ρ : G →* R) (hρ : Function.Surjective ρ)
    {m : ℕ} (base : OrbitSize ρ.ker X m)
    {p : ℕ} (hp : 0 < p) (t : Towers Q p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {O V : Set X} (v : Fin p → G) (inside : ∀ i x, x ∈ O → v i • x ∈ V)
    (dis : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    {C : Set X} (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    {F : Finset G} (hf : ReturnCover F C)
    {l J : ℕ} (big : F.card * ((kernelDiff π F).card * (J * m)) < l)
    (w : Fin l → G) {x₀ : X} (hi : Function.Injective (fun j => w j • x₀))
    (supply : ∀ u : G, ∃ B : Finset R, B.Nonempty ∧ (∀ g, ρ g ∈ B → π g = 1) ∧
      ∀ s ∈ kernelDiff π F,
        ((univ.image (fun j => ρ (MulAut.conj u (w j)))) * B⁻¹ * {ρ s} * B).card ≤ J * B.card) :
    Compares G V := by
  obtain ⟨U,hx,hu,sep⟩ := separate_orbit w hi
  obtain ⟨P,hp',hP,sub⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
  have hint : (interior P).Nonempty := ⟨_,mem_interior_iff_mem_nhds.mpr hp'⟩
  refine proposition2b π hs hp t ha v inside dis (F.image π) ((minimal_iff_hits G X).mp hm)
    P hint (fun h => ⟨1,h,fun i => ⟨(mul_one _).symm,?_⟩⟩)
  let u := h i
  let W := (fun x => u • x) '' U
  let c (j : Fin l) := MulAut.conj u (w j)
  let Z := univ.image c
  obtain ⟨B,hb,ker,upper⟩ := supply u
  obtain ⟨T,ht,lower⟩ := lift_moves (X := X) ρ hρ B
  have hT (g) (hg : g ∈ T) : π g = 1 := ker _ (ht ▸ mem_image_of_mem ρ hg)
  refine labeled_cover π ρ (D := F*T) (hP.isCompact.image (continuous_const_smul _))
    (isOpenMap_smul _ _ hu) (Set.image_mono sub) hc ho hco ?_ ?_
  · intro d hd
    obtain ⟨f,hf',a,ha',rfl⟩ := mem_mul.mp hd
    rw [map_mul,hT _ ha',mul_one]
    exact mem_image_of_mem _ hf'
  intro x _
  have bound (s) (he : s ∈ kernelDiff π F) :
      l * (readings ρ (T⁻¹ * {s} * T) W x).card ≤ J * B.card * m := by
    refine (packing ρ x W _ Z c (fun k => mem_image_of_mem c (mem_univ k)) ?_).trans
      (lift_bound ρ base ht ?_ x)
    · rintro j k _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ e
      simp only [c,MulAut.conj_apply,mul_smul,inv_smul_smul] at e
      exact sep j k y hy z hz (smul_left_cancel _ e)
    · simp only [Z,c,image_image,Function.comp_def]
      exact upper _ he
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  apply Nat.lt_of_mul_lt_mul_left (a := F.card)
  apply (Nat.mul_le_mul_left F.card (labeled_cost π ρ hT W x bound)).trans_lt
  rw [mul_left_comm F.card l]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left l ((lower x).trans (destinations hf ρ T x)))
  apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_right big (card_pos.mpr hb))
  ac_rfl

end Paper8.Layer
