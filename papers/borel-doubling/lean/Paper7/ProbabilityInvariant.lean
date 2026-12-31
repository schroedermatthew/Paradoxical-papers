import Paper7.Probability

/-! # Paper 7, §§2.3 and 4.4. Invariance under factors and the obstruction to compression -/

open MeasureTheory Set Function

namespace Paper7.Flow

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]

/-- §§1.2 and 4.4. A self-injection obtained by translations cannot omit a
complete section when an invariant probability exists. The proof works
for countably many pieces, hence in particular for finite compressions. -/
theorem HasProbability.no_compression [Countable G] (prob : HasProbability G X)
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (w : X → G) (hm : ∀ g, MeasurableSet {x | w x = g})
    (hi : Injective (fun x => w x • x))
    (miss : ∀ x : X, ∃ g : G, g • x ∉ range (fun y => w y • y)) : False := by
  obtain ⟨μ,hμ,inv⟩ := prob
  have preserve (g : G) (S : Set X) (hS : MeasurableSet S) :
      μ ((fun x => g • x) ⁻¹' S) = μ S := by
    rw [← Measure.map_apply (hg g) hS, inv]
  let A := fun g => {x | w x = g}
  let B := fun g : G => (fun x => g⁻¹ • x) ⁻¹' (A g)
  have mb (g : G) : MeasurableSet (B g) :=
    (hm g).preimage (hg _)
  have cover : (⋃ g, A g) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨w x,rfl⟩
  have pa : Pairwise (Disjoint on A) := by
    intro g k h
    exact Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)
  have hit (g : G) (y : X) (hy : y ∈ B g) :
      w (g⁻¹ • y) • (g⁻¹ • y) = y := by
    rw [show w (g⁻¹ • y) = g from hy, smul_inv_smul]
  have pb : Pairwise (Disjoint on B) := by
    intro g k h
    apply Set.disjoint_left.mpr
    intro y hy hz
    have eq := hi ((hit g y hy).trans (hit k y hz).symm)
    exact h ((Eq.symm hy).trans ((congrArg w eq).trans hz))
  have mass : μ (⋃ g, B g) = μ univ := by
    calc
      μ (⋃ g, B g) = ∑' g, μ (B g) := measure_iUnion pb mb
      _ = ∑' g, μ (A g) := tsum_congr fun g => preserve g⁻¹ _ (hm g)
      _ = μ (⋃ g, A g) := (measure_iUnion pa hm).symm
      _ = μ univ := by rw [cover]
  let D := (⋃ g, B g)ᶜ
  have null : μ D = 0 := by
    rw [show D = (⋃ g, B g)ᶜ from rfl, measure_compl (MeasurableSet.iUnion mb)
      (measure_ne_top _ _), mass, tsub_self]
  have all : (⋃ g : G, (fun x => g • x) ⁻¹' D) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨g,hmiss⟩ := miss x
    refine mem_iUnion.mpr ⟨g,?_⟩
    intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact hmiss ⟨_, hit k _ hk⟩
  have zero : μ univ = 0 := by
    rw [← all, measure_iUnion_null_iff]
    exact fun g => (preserve g _ (MeasurableSet.iUnion mb).compl).trans null
  rw [measure_univ] at zero
  exact one_ne_zero zero

/-- §2.3. A measurable equivariant map sends an invariant probability to
an invariant probability on the factor. -/
theorem HasProbability.pushforward {Y : Type} [MeasurableSpace Y] [MulAction G Y]
    (prob : HasProbability G X) (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (f : X → Y) (hf : Measurable f)
    (eqv : ∀ (g : G) x, f (g • x) = g • f x)
    (act : ∀ g : G, Measurable (fun y : Y => g • y)) : HasProbability G Y := by
  obtain ⟨μ,hμ,inv⟩ := prob
  refine ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hμ, ?_⟩
  intro g
  have commute : (fun y : Y => g • y) ∘ f = f ∘ (fun x : X => g • x) :=
    funext fun x => (eqv g x).symm
  rw [Measure.map_map (act g) hf, commute, ← Measure.map_map hf
    (hg g), inv]

end Paper7.Flow
