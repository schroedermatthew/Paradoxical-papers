import LampDimension.HorizontalCover

/-! # §4.3. Saturating in reverse order protects earlier neighborhoods
The enlargement argument is a box version of [CJMST, Lemma 4.5 and
Corollary 4.6]. A patch has an explicit origin on every short-step
component, so membership can be tested by finitely many translates. -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli

variable {m r a : ℕ} {X : Type} [MulAction W X] [MeasurableSpace X]
    {x y z : X}

namespace Patch
variable (p : Patch m a X)

def pad (Y : Set X) := Y ∪ thick m (2*a) (p.A ∩ p.p ⁻¹' thick m (limit a) Y)

theorem includes (Y : Set X) : Y ⊆ p.pad Y := Set.subset_union_left

theorem measurable_pad [MeasurableConstSMul W X] {Y : Set X} (b : MeasurableSet Y) :
    MeasurableSet (p.pad Y) :=
  b.union (thick_B _ _ (p.borel.inter ((thick_B _ _ b).preimage p.mp)))

theorem distance {Y : Set X} (h : x ∈ p.pad Y) : x ∈ thick m (2*limit a) Y := by
  rcases h with h|⟨w,⟨hw,z,hz,ez⟩,ew⟩
  · exact here _ _ h
  exact ⟨z,hz,widen (by unfold limit;omega) (chain (chain ew (p.close _ hw)) ez)⟩

/-- One nearby member of Y adds the whole neighborhood of w. -/
theorem filled {Y : Set X} (hw : x ∈ p.A) (e : Near m (2*a) x y)
    (hy : y ∈ Y) (f : Near m (2*a) z x) : z ∈ p.pad Y :=
  Or.inr ⟨x,⟨hw,y,hy,widen (by unfold limit;omega) (chain (back (p.close x hw)) e)⟩,f⟩

end Patch

def cost (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost r n + 2*limit (cost r n + 4*r + 1)

def scale (r n : ℕ) := cost r n + 4*r + 1

structure Plan (m r : ℕ) (X : Type) [MulAction W X] [MeasurableSpace X] where
  p : ∀ n, palette m → Patch m (scale r n) X
  all : ∀ n x, ∃ i, x ∈ (p n i).A

theorem plan [MeasurableConstSMul W X] [StandardBorelSpace X] (m r : ℕ) :
    Nonempty (Plan m r X) := by
  choose p h using fun n => cover (X := X) m (scale r n)
  exact ⟨⟨p,h⟩⟩

namespace Plan
variable (L : Plan m r X)

def expand (i : palette m) : ℕ → Set X → Set X
  | 0,Y => Y
  | n+1,Y => expand i n ((L.p n i).pad Y)

theorem large (i : palette m) (n : ℕ) (Y : Set X) : Y ⊆ L.expand i n Y := by
  induction n generalizing Y with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact ((L.p n i).includes Y).trans (ih _)

theorem enlarged (i : palette m) (n : ℕ) {Y : Set X} (h : x ∈ L.expand i n Y) :
    x ∈ thick m (cost r n) Y := by
  induction n generalizing Y with
  | zero => exact here _ _ h
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := ih (Y := (L.p n i).pad Y) h
    obtain ⟨z,hz,ez⟩ := (L.p n i).distance hy
    exact ⟨z,hz,chain ey ez⟩

theorem expand_B [MeasurableConstSMul W X] (i : palette m) (n : ℕ) {Y : Set X}
    (b : MeasurableSet Y) : MeasurableSet (L.expand i n Y) := by
  induction n generalizing Y with
  | zero => exact b
  | succ n ih => exact ih ((L.p n i).measurable_pad b)

theorem at_step (i : palette m) {n k : ℕ} (h : n < k) (Y : Set X) :
    ∃ V, L.expand i k Y = L.expand i n ((L.p n i).pad V) := by
  induction k generalizing Y with
  | zero => omega
  | succ k ih =>
    by_cases e : n = k
    · subst k; exact ⟨Y,rfl⟩
    exact ih (by omega) _

def U (n : ℕ) (i : palette m) := L.expand i n (L.p n i).A

theorem bU [MeasurableConstSMul W X] (n : ℕ) (i : palette m) :
    MeasurableSet (L.U n i) := L.expand_B i n (L.p n i).borel

theorem covers (n : ℕ) (x : X) : ∃ i, x ∈ L.U n i := by
  obtain ⟨i,h⟩ := L.all n x
  exact ⟨i,L.large i n _ h⟩

theorem protect {n k : ℕ} (lt : n < k) {i : palette m} (hx : x ∈ L.U n i)
    (hy : y ∈ L.U k i) (xy : Near m (4*r) x y) (xz : Near m (4*r) x z) :
    z ∈ L.U k i := by
  obtain ⟨w,hw,ew⟩ := L.enlarged i n hx
  obtain ⟨V,e⟩ := L.at_step i lt (L.p k i).A
  unfold U at hy ⊢
  rw [e] at hy ⊢
  obtain ⟨u,hu,eu⟩ := L.enlarged i n hy
  have reachU : Near m (2*scale r n) w u :=
    widen (by unfold scale;omega) (chain (back ew) (chain xy eu))
  have reachZ : Near m (2*scale r n) z w :=
    widen (by unfold scale;omega) (chain (back xz) ew)
  apply L.large i n
  rcases hu with hv|⟨a,ha,ea⟩
  · exact (L.p n i).filled hw reachU hv reachZ
  have e : (L.p n i).p w = (L.p n i).p a :=
    (L.p n i).same _ hw _ ha.1 (widen (by omega) (chain reachU ea))
  exact Or.inr ⟨w,⟨hw,show (L.p n i).p w ∈ thick m (limit (scale r n)) V from
    e.symm ▸ ha.2⟩,reachZ⟩

end Plan
end LampDimension.Horizontal
