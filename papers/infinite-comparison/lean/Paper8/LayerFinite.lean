import Paper8.LayerCriterion

/-! §§7.2 and 7.3. On a finite normal orbit a list of b distinct
translates already enumerates the orbit. Compactness makes one finite
set of moves suffice for all orbits. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X] {A : Subgroup G} {b : ℕ}

/-- A list of group elements with pairwise distinct values at x. -/
lemma orbit_list (A : Subgroup G) (x : X) (n : ℕ)
    (h : (n : ENat) ≤ (MulAction.orbit A x).encard) :
    ∃ w : Fin n → G, (∀ i, w i ∈ A) ∧ Function.Injective (fun i => w i • x) := by
  obtain ⟨f,hf,hi⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp h
  choose v hv using fun i => MulAction.mem_orbit_iff.mp (hf i)
  refine ⟨fun i => (v i).val,fun i => (v i).property,?_⟩
  exact fun i j he => hi ((hv i).symm.trans (he.trans (hv j)))

lemma OrbitSize.list (h : OrbitSize A X b) (x : X) :
    ∃ w : Fin b → G, (∀ i, w i ∈ A) ∧ Function.Injective (fun i => w i • x) := by
  obtain ⟨R,he,hc⟩ := h x
  apply orbit_list
  rw [← he,Set.encard_coe_eq_coe_finsetCard,hc]

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

lemma OrbitSize.enumerate (h : OrbitSize A X b) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ A) ∧
      ∀ x : X, b ≤ (readings (1 : G →* G) T Set.univ x).card := by
  choose w hw hi using h.list
  choose U mem op sep using fun x : X => separate_orbit (w x) (hi x)
  have cov : Set.univ ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U op cov
  let T := univ.image fun z : F × Fin b => w z.1.val z.2
  refine ⟨T,?_,fun x => ?_⟩
  · intro t ht
    obtain ⟨⟨y,i⟩,_,rfl⟩ := mem_image.mp ht
    exact hw y.val i
  obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  let f (i : Fin b) := ((1 : G), w y i • x)
  have hinj : Function.Injective f :=
    fun i j he => sep y i j x hx x hx (congrArg Prod.snd he)
  have sub : univ.image f ⊆ readings (1 : G →* G) T Set.univ x := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_readings.mpr ⟨⟨_,mem_image_of_mem _ (mem_univ (⟨y,hy⟩,i)),rfl⟩,trivial⟩
  simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] using card_le_card sub

omit [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X] in
lemma OrbitSize.bound [hA : A.Normal] (h : OrbitSize A X b) (x : X) {Z T : Finset G}
    (hz : ∀ z ∈ Z, z ∈ A) (ht : ∀ t ∈ T, t ∈ A) (s : G) :
    (readings (1 : G →* G) (Z * (T⁻¹ * {s} * T)) Set.univ x).card ≤ b := by
  obtain ⟨R,he,hc⟩ := h (s • x)
  apply le_trans _ hc.le
  apply le_trans _ (card_image_le (s := R) (f := fun t => ((1:G),t)))
  apply card_le_card
  intro z hh
  obtain ⟨⟨g,hg,rfl⟩,_⟩ := mem_readings.mp hh
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hg
  obtain ⟨t,ha,t',ha',rfl⟩ := present.mp hw
  apply mem_image_of_mem (fun y : X => ((1:G),y))
  change _ ∈ (↑R : Set X)
  rw [he]
  refine MulAction.mem_orbit_iff.mpr ⟨⟨_, A.mul_mem (hz v hv)
    (A.mul_mem (A.inv_mem (ht t ha)) (hA.conj_mem _ (ht t' ha') s))⟩,?_⟩
  change (v * (t⁻¹ * (s * t' * s⁻¹))) • s • x = _
  simp only [mul_smul,inv_smul_smul]

/-- §7.3, the large finite orbit case. The size needed may depend
on the target. There is no requirement on the number of source charts. -/
theorem large_finite (π : G →* Q) (hs : Function.Surjective π)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V C : Set X} (hc : IsCompact C) (hv : IsOpen V) (sub : C ⊆ V)
    {F : Finset G} (hf : ReturnCover F C) (x₀ : X)
    (A : Subgroup G) [A.Normal] (ker : A ≤ π.ker)
    (h : OrbitSize A X b) (big : F.card * ((F⁻¹ * F).card * p) < b) : Compares G V := by
  obtain ⟨w,hw,hi⟩ := h.list x₀
  refine apply_count π hs H hp tw hm ha hc hv sub hf A w hw hi (1 : G →* G) ?_
  intro Z hZ
  obtain ⟨T,hT,lower⟩ := h.enumerate
  refine ⟨T,b,b,fun _ he => ker (hT _ he),lower,fun x s _ => h.bound x hZ hT s,?_⟩
  rw [← mul_assoc (F⁻¹ * F).card,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right big (Nat.zero_lt_of_lt big)

end Paper8.Layer
