import Paper8.GreedyApply

/-! §§7.1–7.3. Count a point together with the class of its move.
This permits finite normal orbits to be handled before taking a quotient
of the compact space. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G R X I : Type} [Group G] [Group R] [MulAction G X]

def readings (ρ : G →* R) (D : Finset G) (V : Set X) (x : X) : Finset (R × X) :=
  (D.image fun g => (ρ g,g • x)).filter fun z => z.2 ∈ V

lemma mem_readings {ρ : G →* R} {D : Finset G} {V : Set X} {x : X} {z : R × X} :
    z ∈ readings ρ D V x ↔ (∃ g ∈ D, (ρ g,g • x) = z) ∧ z.2 ∈ V := by
  simp only [readings,mem_filter,mem_image]

variable [Fintype I]

lemma recorded_advantage (ρ : G →* R) (D : Finset G) (U : I → Set X) (C : Set X) (x : X)
    (cnt : (∑ i, (readings ρ (D⁻¹ * D) (U i) x).card) < (readings ρ D C x).card)
    (j : I) : Greedy.Advantage (fun _ => D) (fun _ _ => ()) U (fun _ => C) j x := by
  let : MulAction G (R × X) :=
    { smul := fun g z => (ρ g * z.1, g • z.2)
      one_smul := fun z => Prod.ext (by change ρ 1 * z.1 = _; simp) (one_smul _ _)
      mul_smul := fun g h z => Prod.ext (by change ρ (g*h) * z.1 = ρ g * (ρ h * z.1); rw [map_mul,mul_assoc]) (mul_smul _ _ _) }
  refine ⟨R × X,inferInstance,Prod.snd,(1,x),fun _ _ => rfl,rfl,?_⟩
  have he (g : G) : g • ((1:R),x) = (ρ g,g • x) := Prod.ext (mul_one _) rfl
  let tag (z : R × X) := ((),z)
  have inj : Function.Injective tag := fun _ _ h => congrArg Prod.snd h
  have ht : Greedy.targets (fun _ : I => D) (fun _ _ => ()) Prod.snd ((1:R),x)
      (fun _ => C) j = (readings ρ D C x).image tag := by
    ext z
    rcases z with ⟨⟨⟩,w⟩
    simp [Greedy.targets,he,tag,readings]
  rw [ht,card_image_of_injective _ inj,Greedy.sources,card_sigma]
  apply lt_of_eq_of_lt _ cnt
  apply sum_congr rfl
  intro i _
  congr 1
  ext z
  simp only [same_label_diffs,mem_filter,mem_image,he,mem_readings]

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

/-- Shrink the pullbacks of the open sources, apply Lemma 1 in the
auxiliary action, then compose the resulting moves with the lifts. -/
theorem finish (ρ : G →* R) (D : Finset G) (U : I → Set X) (u : I → G)
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, u i • x ∈ U i)
    {C V : Set X} (hc : IsCompact C) (hv : IsOpen V) (sub : C ⊆ V)
    (cnt : ∀ x : X, (∑ i, (readings ρ (D⁻¹ * D) (U i) x).card) <
      (readings ρ D C x).card) : Compares G V := by
  let W (i : I) := (fun x : X => u i • x) ⁻¹' U i
  have hw (i) : IsOpen (W i) := (ho i).preimage (continuous_const_smul _)
  have cov : Set.univ ⊆ ⋃ i, W i := fun x _ => Set.mem_iUnion.mpr (cover x)
  obtain ⟨P,hp,closed,inside⟩ := exists_subset_iUnion_closed_subset isClosed_univ hw
    (fun _ _ => Set.toFinite _) cov
  let A (i : I) := (fun x : X => u i • x) '' P i
  have hA (i) : IsCompact (A i) := (closed i).isCompact.image (continuous_const_smul _)
  have hU (i) : A i ⊆ U i := by
    rintro _ ⟨x,hx,rfl⟩
    exact inside i hx
  obtain ⟨B,hb,hit,sep⟩ := lemma1_general (fun _ : I => D) (fun _ _ => ())
    hA ho hU hc hv sub (fun j x _ => recorded_advantage ρ D U C x (cnt x) j)
  refine ⟨I × D,inferInstance,fun i => (fun x : X => u i.1 • x) ⁻¹' B i.1 i.2.val,
    fun i => i.2.val * u i.1,fun i => (hb _ _ i.2.property).1.preimage (continuous_const_smul _),
    ?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hp (Set.mem_univ x))
    obtain ⟨d,hd,hx⟩ := hit i _ ⟨x,hi,rfl⟩
    exact ⟨(i,⟨d,hd⟩),hx⟩
  · intro i x hx
    rw [mul_smul]
    exact (hb _ _ i.2.property).2.2 _ hx
  · intro i j x y hx hy h
    rw [mul_smul,mul_smul] at h
    obtain ⟨e,f⟩ := sep i.1 _ i.2.property j.1 _ j.2.property rfl _ hx _ hy h
    exact Prod.ext e (Subtype.ext f)

end Paper8.Layer
