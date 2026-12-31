import LampDimension.BlockCount
import LampDimension.Padded
import LampDimension.PickList
import LampDimension.Parameters

/-! §4. The quantitative list and the cover at error one half. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}
variable {ε : ℝ}

def HorizontalBlocks (X : Type) [MulAction W X] [MeasurableSpace X] :=
  ∀ m R : ℕ, ∃ b : X → Finset X, Local.Listed b ∧ (∀ x, x ∈ b x) ∧
    (∀ x y, y ∈ b x → b y = b x) ∧
    ∀ x, ((fun g : W => b (g • x)) '' (Horizontal.box m R : Set W)).encard ≤ ↑(2:ℕ)

variable {X : Type} [MulAction W X] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableConstSMul W X]

theorem build (blocks : HorizontalBlocks X)
    (stab : ∀ x : X, ∀ g : W, g • x = x → g.height = 0)
    (em : m = h+2*s) (hp : (desc m m (r+2*s)).card = H)
    (pos : 0 < ε) (top : ε ≤ 1/2)
    (near : (1-ε/4)*(H:ℝ) ≤ (desc m h r).card) :
    Padded X s (Copies.copies (H*H) ((2*m+1)*2) ε) (2*m) (2*(r+2*s+4*m+m)) ε := by
  obtain ⟨B,hB,owns,same,meet⟩ := blocks m (r+2*s)
  have sub (x : X) : tickets H (desc m h r) x ⊆ tickets H (desc m m (r+2*s)) x := by
    simpa only [← em] using (nested (x := x) (H := H) (r := r) em.ge)
  have hi : (desc m h r).card ≤ H := by
    rw [← hp]
    simpa only [← em] using (push_word (r := r) (short_one (2*s)) em.ge).cards
  have pH := (positive m h r).trans_le hi
  let Q := ⌈4*(H:ℝ)^2/ε⌉₊+1
  have nz : NeZero Q := ⟨Nat.succ_ne_zero _⟩
  have big : 4*(H:ℝ)^2 ≤ ε*Q := by
    rw [mul_comm ε,← div_le_iff₀ pos]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  obtain ⟨f,mf,few⟩ := pick_list hB owns same (block_count meet) (by positivity)
    sub hi hp pH pos top near big rfl
  exact to_list stab em pH f mf few

def ConclusionA (X : Type) [MulAction W X] [MeasurableSpace X] (C : ℝ) :=
  ∀ (s : ℕ) (ε : ℝ), 0 < s → 0 < ε → ε ≤ 1/2 →
    let u := (s:ℝ)/ε
    ∃ M G D : ℕ, 0 < M ∧ M ≤ C*ε⁻¹*u^2*Real.log (u+1) ∧
      D ≤ C*u^2 ∧ G ≤ C*u ∧ Padded X s M G D ε

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MulAction W X] [MeasurableSpace X]
      [StandardBorelSpace X] [MeasurableConstSMul W X], HorizontalBlocks X →
      (∀ x : X, ∀ g : W, g • x = x → g.height = 0) → ConclusionA X C := by
  obtain ⟨C,cp,param⟩ := parameters
  refine ⟨C,cp,?_⟩
  intro X _ _ _ _ blocks stab s ε hs pos top
  obtain ⟨i,j,k,e,d,diam,clockBound,size⟩ := param s ε hs pos top
  exact ⟨_,_,_,Nat.succ_pos _,size,diam,clockBound,build blocks stab e rfl pos top d⟩

end LampDimension.Routes
