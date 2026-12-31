import FiniteDeadlines.Translation
import FiniteDeadlines.Labels

/-! §4. Pointwise sampling. Borel coordinates suffice for every test, including
equality of samples, the right translation error and the first maximizing address. -/
noncomputable section
open scoped Classical
open Set Filter MulAction
namespace FiniteDeadlines
variable {G X : Type*}

theorem Sample.in_support (μ : Sample G) (g : G) :
    g ∈ μ.support ↔ 0 < μ.weight g := by
  refine ⟨μ.pos g,fun h => ?_⟩
  by_contra absent
  rw [μ.outside g absent] at h
  exact lt_irrefl _ h

theorem Sample.ext_weights {μ ν : Sample G} (h : ∀ g, μ.weight g = ν.weight g) :
    μ = ν := by
  have e : μ.support = ν.support := Finset.ext fun g => by
    rw [μ.in_support,ν.in_support,h]
  have w : μ.weight = ν.weight := funext h
  cases μ
  cases ν
  congr

variable [Group G]

/-- On a finitely supported sample all subsets in the uniform error test
can be replaced by finite ones, without any weakening of the strict bound. -/
theorem Sample.small_finite (μ : Sample G) (g : G) (ε : ℝ) :
    μ.small g ε ↔ ∀ s : Finset G, |μ.mass g s - μ.mass (1:G) s| < ε := by
  refine ⟨fun h s => h s,fun h A => ?_⟩
  let s := ((μ.support.image (· * g)) ∪ μ.support).filter (· ∈ A)
  have eq (a : G) (ha : a = g ∨ a = 1) : μ.mass a A = μ.mass a s := by
    apply Finset.sum_congr rfl
    intro b hb
    have mem : b • a ∈ μ.support.image (· * g) ∪ μ.support := by
      rcases ha with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
      · rw [smul_eq_mul,mul_one]
        exact Finset.mem_union_right _ hb
    simp only [s,Finset.mem_coe,Finset.mem_filter,mem,true_and]
  rw [eq g (.inl rfl),eq 1 (.inr rfl)]
  exact h s

variable [MeasurableSpace X] [Countable G] {μ : X → Sample G}
def Coordinates (μ : X → Sample G) := ∀ g, Measurable fun x => (μ x).weight g

namespace Coordinates
variable (m : Coordinates μ)
include m

omit [Group G] in
theorem equal : Measurable fun z : X × X => μ z.1 = μ z.2 := by
  have h (x y : X) : μ x = μ y ↔ ∀ g, (μ x).weight g = (μ y).weight g :=
    ⟨fun e => by rw [e]; simp,Sample.ext_weights⟩
  simp_rw [h]
  exact Measurable.forall fun g => ((m g).comp measurable_fst).eq ((m g).comp measurable_snd)

omit [Group G] in
theorem by_support {Y : Type*} [MeasurableSpace Y] (f : Finset G → X → Y)
    (mf : ∀ s, Measurable (f s)) : Measurable (fun x => f (μ x).support x) := by
  let _ : MeasurableSpace (Finset G) := ⊤
  have : MeasurableSingletonClass (Finset G) := ⟨fun _ => trivial⟩
  have ms : Measurable (fun x => (μ x).support) := by
    apply measurable_to_countable
    intro y
    change MeasurableSet {x | (μ x).support = (μ y).support}
    simp_rw [Finset.ext_iff,Sample.in_support]
    exact (Measurable.forall fun g => (measurable_const.lt (m g)).iff measurable_const).setOf
  exact vary ms mf

omit [Group G] in
theorem card : Measurable fun x => (μ x).support.card :=
  m.by_support (fun s _ => s.card) fun _ => measurable_const

theorem mass (h : G) (s : Set G) : Measurable fun x => (μ x).mass h s :=
  m.by_support (fun S x => ∑ g ∈ S, if g • h ∈ s then (μ x).weight g else 0)
    (fun _ => Finset.measurable_sum _ fun g _ => Measurable.ite (MeasurableSet.const _)
      (m g) measurable_const)

theorem small (h : G) (ε : ℝ) : Measurable fun x => (μ x).small h ε := by
  simp_rw [Sample.small_finite,← Real.norm_eq_abs]
  exact Measurable.forall fun s : Finset G =>
    ((m.mass h s).sub (m.mass 1 s)).norm.lt measurable_const

variable [MulAction G X] [MeasurableConstSMul G X] {R : Setoid X}
    (mr : Measurable fun z : X × X => R z.1 z.2)
    {f : X → X} (mf : Measurable f)
include mr mf

theorem at_cell {u : X → X} (mu : Measurable u) :
    Measurable fun x => (μ x).mass (f x) (cell R (u x)) := by
  apply m.by_support (fun S x => ∑ g ∈ S,
    if g • f x ∈ cell R (u x) then (μ x).weight g else 0)
  intro S
  exact Finset.measurable_sum _ fun g _ =>
    Measurable.ite (mr.comp (mu.prodMk (mf.const_smul g))).setOf (m g) measurable_const

theorem maximum : Measurable fun x => (μ x).M R (f x) := by
  apply measurable_of_Ioi
  intro t
  have e : {x | t < (μ x).M R (f x)} =
      ⋃ g : G, {x | t < (μ x).mass (f x) (cell R (g • f x))} := by
    ext x
    constructor
    · intro h
      obtain ⟨g,_,eg⟩ := (μ x).pick_mem R (f x)
      exact mem_iUnion.mpr ⟨g,by rw [mem_ofPred_eq,← eg,(μ x).pick_mass]; exact h⟩
    · intro h
      obtain ⟨g,hg⟩ := mem_iUnion.mp h
      exact lt_of_lt_of_le hg ((μ x).mass_le _ _ _)
  change MeasurableSet {x | t < (μ x).M R (f x)}
  rw [e]
  exact MeasurableSet.iUnion fun g =>
    (measurable_const.lt (m.at_cell mr mf (mf.const_smul g))).setOf

theorem picked : Measurable fun x => (μ x).pick R (f x) := by
  have ma (i : ℕ) : Measurable fun x => ((μ x).address i).val • f x := by
    let F (s : Finset G) := if h : s.Nonempty then (Sample.addresses s h i).val else 1
    have eq (x) : F (μ x).support = ((μ x).address i).val :=
      dite_eq_left (μ x).support_nonempty
    simp_rw [← eq]
    exact m.by_support (fun s x => F s • f x) (fun s => mf.const_smul _)
  exact Measurable.find ma (fun i =>
    ((m.at_cell mr mf (ma i)).eq (m.maximum mr mf)).setOf)
    (fun x => (μ x).attains R (f x))

end Coordinates
end FiniteDeadlines
