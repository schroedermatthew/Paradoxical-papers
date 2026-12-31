import Paper7.GardenProfiles
import Paper7.GardenWords
import Paper7.BranchColorBase
import Paper7.BarrierVolume

/-! # Paper 7, §13.2. The requirements at the reserved edge of each type -/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier Paper2.EdgeGame
open Set Function Classical Filter Topology
namespace Paper7.TreeGame.Garden

variable {n K : ℕ}

structure Plan (n K : ℕ) where
  N : ℕ → ℕ
  d : ℕ → ℕ → ℕ
  words : ℕ → ℕ → ℕ → Fin (2*n)
  lower : ∀ j, 2*j+K+2 ≤ N j
  code : ∀ j, PrefixCode (Finset.Ico (N j) (N (j+2))) (d j) (words j)

def Estimate (n : ℕ) (w a : ℕ → ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, c*w r*(2*n:ℝ)^r ≤ a r) ∧
  Tendsto (fun r => a r ^ ((r:ℝ)⁻¹)) atTop (𝓝 (2*n:ℝ))

namespace Plan

variable (L : Plan n K)
def block (j : ℕ) := Finset.Ico (L.N j) (L.N (j+2))
def depth (K j r : ℕ) := r-j-K-2
def sites (j : ℕ) := leaves (L.block j) (L.d j) (depth K j) (L.words j)

theorem prefix_free (j : ℕ) : Leaves (L.sites j) := incomparable (L.code j) _

theorem finite_depth (j : ℕ) : ∀ u ∈ L.sites j, u.length ≤ (L.block j).sup (depth K j) :=
  bounded

/-- Only the zero color at an odd all-zero word requests an insertion. -/
def request (P : Coloring n) (a : X n → ℕ) (w : List Bool) (i : Palette n) (z : X n) :=
  if marked w ∧ i = 0 then
    ∀ u ∈ L.sites w.length, P.Legal z 0 0 u ∧ a (P.walk z 0 u) ≤ K+1
  else a z ≤ K

theorem near (P : Coloring n) (a : X n → ℕ) (w : List Bool) (y : X n) (h : ¬marked w) :
    L.request P a w 0 y → a y ≤ K := by simp [request,h]

def Enough (w : ℕ → ℝ) :=
  ∀ (a : ℕ → ℝ) (C M : ℝ), 0 < M → (∀ r, 0 ≤ a r) →
    (∀ᶠ r in atTop, a r ≤ C * (2*n:ℝ)^r) →
    (∀ j, Odd j → ∀ r ∈ L.block j, L.d j r ≤ depth K j r →
      (2*n:ℝ)^(depth K j r - L.d j r) ≤ M * a r) → Estimate n w a

theorem choose_plan (hn : 2 ≤ n) (K : ℕ) {w : ℕ → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hs : Summable w) :
    ∃ L : Plan n K, L.Enough w := by
  let : NeZero (2*n) := ⟨by omega⟩
  have hq : 1 < ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 2*n)
  obtain ⟨N,d,u,_,hN,hc,_,est⟩ := prescription hq K hw hs
  refine ⟨⟨N,d,u,hN,hc⟩,?_⟩
  push_cast at est
  exact est

end Plan

end Paper7.TreeGame.Garden
