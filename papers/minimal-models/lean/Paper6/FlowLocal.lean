import Paper6.FlowInsert

/-! # §9.3. Least successful correction on a compact parameter space

Traversals keep their names as the base varies. The source of a backward
arrow, for instance, is locally constant, and reversal still pairs the same
two formal traversals. We enumerate finitely supported functions on slots
and reject any that violate skew symmetry.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset Filter Topology Paper5.Reduction

/-- The local data of the tentative flow over a compact set of inputs.
All initial defects are confined to the same finite set. -/
structure Tentative (Z V E : Type) [TopologicalSpace Z] where
  G : Z → Network V E
  P : Z → Set V
  C : ℤ
  k : ℤ
  f : Z → E → ℤ
  T : Finset V
  rev : ∀ z t, (G z).rev = (G t).rev
  src : ∀ e, IsLocallyConstant fun z => (G z).src e
  out : ∀ v, IsLocallyConstant fun z => (G z).out v
  protectedSite : ∀ v, IsLocallyConstant fun z => v ∈ P z
  values : ∀ e, IsLocallyConstant fun z => f z e
  valid : ∀ z, (G z).valid C (f z)
  off : ∀ z, ∀ x ∉ T, (G z).divergence (f z) x = k

namespace Tentative
variable {Z V E : Type} [TopologicalSpace Z] (D : Tentative Z V E)

def success (z : Z) (u : E → ℤ) :=
  (D.G z).valid D.C u ∧ (D.G z).changes (D.P z) (D.f z) u ∧
    ∀ x, (D.G z).divergence u x = D.k

def shifted (a : E →₀ ℤ) (z : Z) (e : E) := D.f z e + a e

theorem support (a : E →₀ ℤ) (z : Z) (e : E) :
    D.f z e ≠ D.shifted a z e ↔ e ∈ a.support := by
  simp [shifted,Finsupp.mem_support_iff]

/-- A finite set of vertices suffices to check the new equations. -/
def testSites (a : E →₀ ℤ) (z : Z) := D.T ∪ a.support.image (D.G z).src

theorem success_iff (a : E →₀ ℤ) (z : Z) :
    D.success z (D.shifted a z) ↔
      (∀ e, a ((D.G z).rev e) = -a e) ∧
      (∀ e ∈ a.support, |D.shifted a z e| ≤ D.C ∧
        (D.G z).src e ∉ D.P z ∧ (D.G z).dst e ∉ D.P z ∧ (D.G z).src e ≠ (D.G z).dst e) ∧
      ∀ x ∈ D.testSites a z, (D.G z).divergence (D.shifted a z) x = D.k := by
  constructor
  · rintro ⟨h,hc,hd⟩
    refine ⟨fun e => ?_,fun e he => ⟨(h e).1,hc.2 e ((D.support a z e).mpr he)⟩,
      fun x _ => hd x⟩
    have := (h e).2
    simp only [shifted,(D.valid z e).2] at this
    omega
  rintro ⟨sk,test,div⟩
  refine ⟨fun e => ⟨?_,?_⟩,⟨?_,fun e he => (test e ((D.support _ _ _).mp he)).2⟩,?_⟩
  · by_cases h : e ∈ a.support
    · exact (test e h).1
    rw [← (not_not.mp (mt (D.support a z e).mp h))]
    exact (D.valid z e).1
  · simp only [shifted,(D.valid z e).2,sk]
    ring
  · exact a.support.finite_toSet.subset fun e he => (D.support _ _ _).mp he
  intro x
  by_cases hx : x ∈ D.testSites a z
  · exact div x hx
  rw [← D.off z x (fun h => hx (mem_union_left _ h))]
  refine sum_congr rfl fun e he => Eq.symm (not_not.mp ?_)
  exact fun h => hx (mem_union_right _ (mem_image.mpr
    ⟨e,(D.support _ _ _).mp h,((D.G z).mem _ _).mp he⟩))

theorem div_local (a : E →₀ ℤ) (v : V) :
    IsLocallyConstant fun z => (D.G z).divergence (D.shifted a z) v := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have h : ∀ᶠ t in 𝓝 z, ∀ e ∈ (D.G z).out v, D.f t e = D.f z e :=
    (eventually_all_finset _).mpr fun e _ => (D.values e).eventually_eq z
  filter_upwards [(D.out v).eventually_eq z,h] with t he hf
  unfold Network.divergence
  rw [he]
  exact sum_congr rfl fun e h' => by simp [shifted,hf _ h']

/-- Each individual correction passes a clopen test. -/
theorem success_local (a : E →₀ ℤ) : IsLocallyConstant fun z => D.success z (D.shifted a z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hs : ∀ᶠ t in 𝓝 z, ∀ e ∈ a.support,
      (D.G t).src e = (D.G z).src e ∧ (D.G t).dst e = (D.G z).dst e ∧
      D.f t e = D.f z e ∧ ((D.G z).src e ∈ D.P t) = ((D.G z).src e ∈ D.P z) ∧
      ((D.G z).dst e ∈ D.P t) = ((D.G z).dst e ∈ D.P z) := by
    refine (eventually_all_finset _).mpr fun e _ => ?_
    filter_upwards [(D.src e).eventually_eq z,(D.src ((D.G z).rev e)).eventually_eq z,
      (D.values e).eventually_eq z,(D.protectedSite ((D.G z).src e)).eventually_eq z,
      (D.protectedSite ((D.G z).dst e)).eventually_eq z] with t h1 h2 h3 h4 h5
    exact ⟨h1,by rw [Network.dst,D.rev t z]; exact h2,h3,h4,h5⟩
  have hd : ∀ᶠ t in 𝓝 z, ∀ x ∈ D.testSites a z,
      (D.G t).divergence (D.shifted a t) x = (D.G z).divergence (D.shifted a z) x :=
    (eventually_all_finset _).mpr fun x _ => (D.div_local a x).eventually_eq z
  filter_upwards [hs,hd] with t ht he
  have eq : D.testSites a t = D.testSites a z := by
    unfold testSites
    rw [image_congr (fun e h => (ht e h).1)]
  apply propext
  rw [D.success_iff,D.success_iff,D.rev t z,eq]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun e => forall_congr' fun h => ?_
    obtain ⟨a1,a2,a3,a4,a5⟩ := ht e h
    simp only [shifted,a1,a2,a3,a4,a5]
  refine forall_congr' fun x => forall_congr' fun h => ?_
  rw [he x h]

end Tentative
end Paper6.Flow
