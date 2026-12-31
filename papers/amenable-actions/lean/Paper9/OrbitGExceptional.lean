import Paper9.OrbitGInvariant
import Paper9.TowerCriterion

/-! Exceptional sets in Proposition 31. For the final argument
only full-group invariant probabilities need to be tested. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Absorb Embed
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X]
  {p : Chain G}


def NullFix (p : Chain G) (X : Type) [MetricSpace X] [MeasurableSpace X] [MulAction G X] :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    ∀ n, ∀ u ∈ p.D n, u ∉ p.N n → μ {x : X | u • x = x} = 0

namespace Plan
variable (A : Plan X p) [ContinuousConstSMul G X]

def Y (g : G) := (interior (A.P g))ᶜ

omit [MeasurableSpace X] in
theorem captured {n : ℕ} (g : G) (hg : g ∈ p.D n) {x : X} (h : A.T n x (g • x))
    (ok : ∀ u ∈ p.D n, u • x = x → u ∈ p.N n) : x ∈ interior (A.P g) := by
  let c := A.controlled n
  obtain ⟨d,hd,e,loc⟩ := c.loc _ _ h
  let u := d⁻¹ * g
  have hu : u • x = x := by rw [show u = d⁻¹ * g from rfl,mul_smul,← e,inv_smul_smul]
  have hn := ok u ((p.D n).mul_mem ((p.D n).inv_mem hd) hg) hu
  have loc' : ∀ᶠ z in 𝓝 (u • x), A.T n z (d • z) := by rwa [hu]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c.fix u hn x hu,(continuous_const_smul u).continuousAt.eventually loc']
    with z hz k
  have eq : d • u • z = g • z := by simp [u,mul_smul]
  rw [eq] at k
  exact ⟨n,c.eqv.trans hz k⟩

variable [Countable G] [BorelSpace X]

theorem thin (h : NullFix p X) (g : G) : Thin A.union (A.Y g) := by
  intro μ hp inv
  have null := h μ hp (A.invariant inv)
  let B (n : ℕ) := ⋃ u ∈ ((p.D n : Set G) \ (p.N n : Set G)), {x : X | u • x = x}
  have z (n) : μ (B n) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).mpr (fun _ hd => null n _ hd.1 hd.2)
  refine measure_mono_null ?_ (measure_union_null (A.conull inv g) (measure_iUnion_null z))
  intro x hx
  by_cases f : x ∈ A.P g
  · obtain ⟨i,hi⟩ := f
    obtain ⟨j,hj⟩ := p.exhaust g
    let n := max i j
    have bad : ¬ ∀ u ∈ p.D n, u • x = x → u ∈ p.N n :=
      fun ok => hx (A.captured g (p.dm (le_max_right _ _) hj)
        (A.mono (le_max_left _ _) _ _ hi) ok)
    push Not at bad
    obtain ⟨u,hu,e,hn⟩ := bad
    exact .inr (mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨u,⟨hu,hn⟩,e⟩⟩)
  exact .inl f

end Plan

variable [Countable G] [BorelSpace X] [ContinuousConstSMul G X]
  [CompactSpace X] [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]

theorem proposition31 (hm : MulAction.IsMinimal G X) (h : NullFix p X)
    (approx : ∀ i, Approx X (p.D (i+1)) (p.N (i+1))) :
    ∃ R : X → X → Prop, MinimalAF R ∧ R ≤ Orbit G ∧
      ∃ C, IsClosed C ∧ Thin R C ∧ Supported (Orbit G) R C := by
  obtain ⟨A⟩ := plan p approx
  have hr : MinimalAF A.union := ⟨A.af,A.dense hm⟩
  obtain ⟨f,e⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  obtain ⟨C,hc,ht,sub⟩ := lemma16 hr (fun n => A.Y (f n))
    (fun _ => isOpen_interior.isClosed_compl) (fun _ => A.thin h _)
  have miss (x) (g : G) (n : ¬ A.union x (g • x)) : x ∈ sat A.union C := by
    obtain ⟨j,rfl⟩ := (show g ∈ range f by rw [← e]; exact mem_univ _)
    exact sub j (fun a => n (interior_subset a))
  refine ⟨A.union,hr,A.sub,C,hc,ht,?_⟩
  rintro x _ ⟨g,rfl⟩ n
  refine ⟨miss x g n,miss _ g⁻¹ ?_⟩
  rw [inv_smul_smul]
  exact fun r => n (A.eqv.symm r)

theorem corollary32 (hm : MulAction.IsMinimal G X) (h : NullFix p X)
    (approx : ∀ i, Approx X (p.D (i+1)) (p.N (i+1))) :
    SingleHomeomorphism (Orbit G (X := X)) ↔ EmbedsE0 (Orbit G (X := X)) := by
  refine ⟨theoremE_forward hm,?_⟩
  rintro ⟨f,cf,fi,red⟩
  obtain ⟨R,hr,sub,C,c,t,s⟩ := proposition31 hm h approx
  apply proposition14 hr (Tower.orbit_eqv G) (fun _ _ => sub _ _) c t s
  exact ⟨fun z : C => f z,cf.comp continuous_subtypeVal,fi.comp Subtype.val_injective,
    fun _ _ => red _ _⟩

end Paper9.OrbitG
