import Paper9.StabilizerLast

/-! Abstract form of the stabilizer hypotheses. Labels form a
countable partially ordered G-set. The preimage of every principal
upper set is closed, and distinct conjugate labels are incomparable. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed

structure Strata (G X S : Type) [Group G] [TopologicalSpace X]
    [MulAction G X] [PartialOrder S] [MulAction G S] where
  label : X → S
  equiv : ∀ (g : G) x, label (g • x) = g • label x
  closed : ∀ H, IsClosed {x | H ≤ label x}
  root : S
  bottom : ∀ x, root ≤ label x
  fixed : ∀ g : G, g • root = root
  strict : ∀ g : G, StrictMono fun H : S => g • H
  anti : ∀ (g : G) (H : S), ¬ H < g • H

variable {X G S : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [PartialOrder S] [MulAction G S]

namespace Strata

variable (p : Strata G X S)

def rep (H : S) : S :=
  (show (Set.range (fun g : G => g • H)).Nonempty from Set.range_nonempty _).some

omit [PartialOrder S] in
theorem rep_spec (H : S) : ∃ g : G, g • H = rep (G := G) H :=
  (Set.range_nonempty (fun g : G => g • H)).some_mem

omit [PartialOrder S] in
theorem rep_eq (H : S) (g : G) : rep (G := G) (g • H) = rep (G := G) H := by
  have e : Set.range (fun h : G => h • g • H) = Set.range (fun h : G => h • H) := by
    ext K
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h*g,mul_smul ..⟩
    rintro ⟨h,rfl⟩
    exact ⟨h*g⁻¹,by simp only [mul_smul,inv_smul_smul]⟩
  have aux (s t : Set S) (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
      hs.some = ht.some := by subst t; rfl
  exact aux _ _ _ _ e

def stratum (H : S) : Set X := {x | p.label x = H}

structure Cover (p : Strata G X S) (H : S) extends Lists G X (p.stratum H) where
  stable : ∀ n, ∀ g ∈ J n, g • H = H
  R : Finset G
  ne : R.Nonempty
  fixes : ∀ g ∈ R, g • H = H
  reach : ∀ x y, p.label x = H → p.label y = H → Orbit G x y →
    ∀ r ∈ R, ∃ t ∈ R, toLists.Merges (t • x) (r • y)

variable [Countable S]

def zone (H : S) (n : ℕ) : Set X := {x | ∀ K ∈ seg n, H < K → ¬K ≤ p.label x}

theorem zone_open (H : S) (n : ℕ) : IsOpen (p.zone H n) := by
  apply isOpen_iff_eventually.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ K ∈ seg n, H < K → ¬K ≤ p.label y
  refine (seg n).eventually_all.mpr fun K hk => ?_
  by_cases le : H < K
  · have h := (p.closed K).isOpen_compl.mem_nhds (x := x) (hx _ hk le)
    exact (eventually_mem_set.mpr h).mono fun _ hy _ => hy
  exact Eventually.of_forall fun _ a => (le a).elim

theorem subset_zone (H : S) (n : ℕ) : p.stratum H ⊆ p.zone H n := by
  intro x hx K _ h
  rw [show p.label x = H from hx]
  exact h.not_ge

theorem outside {H : S} {x : X} (e : H < p.label x) :
    ∀ n ≥ idx (p.label x) + 1, x ∉ p.zone H n :=
  fun _ hn h => h _ (mem_seg.mpr hn) e le_rfl

omit [Countable S] in
theorem has_tests [ZeroDimensionalSpace X] [SecondCountableTopology X] :
    ∃ tests : Tests S X, tests.label = p.label := by
  obtain ⟨B,cl,basis⟩ := clopen_basis X
  let t (n : ℕ) (K : S) (x : X) :=
    ∀ i ∈ range n, x ∈ B i → ∃ y ∈ B i, K ≤ p.label y
  refine ⟨⟨p.label,t,?_,?_⟩,rfl⟩
  · intro n K x
    filter_upwards [(range n).eventually_all.mpr fun i _ => lc_mem (cl i) x] with y hy
    exact propext ⟨fun h i hi he => h i hi (Eq.mpr (hy i hi) he),
      fun h i hi he => h i hi (Eq.mp (hy i hi) he)⟩
  intro K x
  by_cases h : K ≤ p.label x
  · exact Eventually.of_forall fun n =>
      iff_of_true (fun i _ hi => ⟨x,hi,h⟩) h
  obtain ⟨i,hi,sub⟩ := basis x _ ((p.closed K).isOpen_compl.mem_nhds h)
  filter_upwards [eventually_gt_atTop i] with m hm
  refine iff_of_false (fun a => ?_) h
  obtain ⟨y,hy,hk⟩ := a i (mem_range.mpr hm) hi
  exact sub hy hk

end Strata
end Paper9.Embed
