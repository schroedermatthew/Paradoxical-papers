import Paper9.EmbedDigits
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! §8.1. At input x, move to the least member of its tail class
as determined by finite tests. The set of minimizing moves stabilizes,
even when several group elements give the same point. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

def tail (s : ℕ → X → X) (n : ℕ) (x y : X) : Prop := ∀ j ≥ n, s j x = s j y

omit [TopologicalSpace X] in
theorem tail.symm {s : ℕ → X → X} {n : ℕ} {x y : X} (h : tail s n x y) :
    tail s n y x := fun j hj => (h j hj).symm

omit [TopologicalSpace X] in
theorem tail.trans {s : ℕ → X → X} {n : ℕ} {x y z : X}
    (h : tail s n x y) (k : tail s n y z) : tail s n x z :=
  fun j hj => (h j hj).trans (k j hj)

structure Approx (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  s : ℕ → X → X
  cont : ∀ j, Continuous (s j)
  K : ℕ → Finset G
  covers : ∀ n x y, tail s n x y → ∃ g ∈ K n, g • x = y
  merge : ∀ x y, Orbit G x y → ∃ n, tail s n x y

theorem approximation (h : Agreement G X) : Nonempty (Approx G X) := by
  obtain ⟨s,hs,b,merge⟩ := h
  choose D hd using b
  refine ⟨⟨s,hs,fun n => (D n)⁻¹ * D n,?_,merge⟩⟩
  intro n x y he
  obtain ⟨a,ha,ea⟩ := hd n x
  obtain ⟨b,hb,eb⟩ := hd n y
  exact ⟨b⁻¹*a,mem_mul.mpr ⟨_,mem_inv.mpr ⟨_,hb,rfl⟩,_,ha,rfl⟩,
    by rw [mul_smul,ea,he n le_rfl,← eb,inv_smul_smul]⟩

namespace Approx
variable (p : Approx G X) (d : Digits X)

def test (m n : ℕ) (x : X) (g : G) : Prop :=
  ∀ j ∈ range m, n ≤ j → d.code m (p.s j x) = d.code m (p.s j (g • x))

theorem test_tail (n : ℕ) (x : X) (g : G) :
    ∀ᶠ m in atTop, p.test d m n x g ↔ tail p.s n x (g • x) := by
  by_cases h : tail p.s n x (g • x)
  · exact Eventually.of_forall fun _ => ⟨fun _ => h,fun _ j _ hj => congrArg _ (h j hj)⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨hn,ne⟩ := not_imp.mp hj
  filter_upwards [eventually_gt_atTop j,d.separate ne] with m hm he
  exact ⟨fun a => (he (a j (mem_range.mpr hm) hn)).elim,fun a => (h a).elim⟩

def best (m n : ℕ) (x : X) : Finset G :=
  (p.K n).filter fun g => p.test d m n x g ∧
    ∀ h ∈ p.K n, p.test d m n x h → d.code m (g • x) ≤ d.code m (h • x)

def exactBest (n : ℕ) (x : X) : Finset G :=
  (p.K n).filter fun g => tail p.s n x (g • x) ∧
    ∀ h ∈ p.K n, tail p.s n x (h • x) → ∀ i, d.code i (g • x) ≤ d.code i (h • x)

theorem best_nonempty (m n : ℕ) (x : X) : (p.best d m n x).Nonempty := by
  obtain ⟨g,hg,eg⟩ := p.covers n x x (fun _ _ => rfl)
  have ok : p.test d m n x g := by unfold test; rw [eg]; exact fun _ _ _ => rfl
  obtain ⟨a,ha,ea⟩ := ((p.K n).filter (p.test d m n x)).exists_min_image
    (fun h => d.code m (h • x)) ⟨g,mem_filter.mpr ⟨hg,ok⟩⟩
  obtain ⟨mem,pass⟩ := mem_filter.mp ha
  exact ⟨a,mem_filter.mpr ⟨mem,pass,fun h hh yes => ea h (mem_filter.mpr ⟨hh,yes⟩)⟩⟩

theorem best_stable (n : ℕ) (x : X) :
    ∀ᶠ m in atTop, p.best d m n x = p.exactBest d n x := by
  have testAll : ∀ᶠ m in atTop, ∀ g ∈ p.K n, p.test d m n x g ↔ tail p.s n x (g • x) :=
    (p.K n).eventually_all.mpr fun g _ => p.test_tail d n x g
  have relation (u v : X) : ∀ᶠ m in atTop, d.code m u ≤ d.code m v ↔
      ∀ j, d.code j u ≤ d.code j v := by
    rcases d.before u v with h|h
    · exact Eventually.of_forall fun m => iff_of_true (h m) h
    · exact h.mono fun m hm => ⟨fun he => (hm.not_ge he).elim,fun he => he m⟩
  have cmp : ∀ᶠ m in atTop, ∀ g ∈ p.K n, ∀ h ∈ p.K n,
      d.code m (g • x) ≤ d.code m (h • x) ↔ ∀ j, d.code j (g • x) ≤ d.code j (h • x) :=
    (p.K n).eventually_all.mpr fun _ _ => (p.K n).eventually_all.mpr fun _ _ => relation _ _
  filter_upwards [testAll,cmp] with m hm hc
  apply filter_congr
  intro g hg
  rw [hm g hg]
  apply and_congr_right
  intro _
  exact forall_congr' fun h => forall_congr' fun hh => by rw [hm h hh,hc g hg h hh]

variable [ContinuousConstSMul G X]

theorem best_lc (m n : ℕ) : LC (p.best d m n) := by
  intro x
  have lc (g : G) : LC (fun z => p.test d m n z g) := by
    intro z
    have a : ∀ᶠ y in 𝓝 z, ∀ j ∈ range m,
        d.code m (p.s j y) = d.code m (p.s j z) ∧
        d.code m (p.s j (g • y)) = d.code m (p.s j (g • z)) :=
      (range m).eventually_all.mpr fun j _ => ((d.lc m).comp (p.cont j) z).and
        ((d.lc m).comp ((p.cont j).comp (continuous_const_smul g)) z)
    filter_upwards [a] with y hy
    exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [(hy j hj).1,(hy j hj).2])
  have h : ∀ᶠ y in 𝓝 x, ∀ g ∈ p.K n, p.test d m n y g = p.test d m n x g ∧
      d.code m (g • y) = d.code m (g • x) :=
    (p.K n).eventually_all.mpr fun g _ => (lc g x).and ((d.lc m).comp (continuous_const_smul g) x)
  filter_upwards [h] with y hy
  apply filter_congr
  intro g hg
  rw [(hy g hg).1,(hy g hg).2]
  exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha => by
    rw [(hy a ha).1,(hy a ha).2]

end Approx
end Paper9.Embed
