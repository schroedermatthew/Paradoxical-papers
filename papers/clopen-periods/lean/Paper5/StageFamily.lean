import Paper5.ShapeField
import Paper5.ShapeExtend

/-! # Retained stages for the one-ended construction -/
noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  [TopologicalSpace Z] [MulAction G Z] {D : Proper S}
  {J : ℕ → Shape G} {F : ℕ → Space S k H} {n : ℕ} {l : ℝ}

def retained (Z : Type) [TopologicalSpace Z] [MulAction G Z]
    (D : Proper S) (l : ℝ) : Set (Stage S k H) :=
  {Y | ∃ (J : ℕ → Shape G) (F : ℕ → Space S k H) (n : ℕ) (A : Z → Set (Mark G))
      (a : Z → G → SiteData G), Ready D J (H : ℝ) l n ∧ History D J F n ∧
      (k : ℝ) < l - loss J n ∧ Family D J F n A a ∧ Y = stage D J F n}

theorem retained_map (hH : 0 ≤ H) (amb : Ambient S) {Y : Stage S k H}
    (hy : Y ∈ retained Z D l) :
    IsClosed (Y : Set (Space S k H)) ∧ ∃ q : C(Z,Y), ∀ (g : G) z, q (g • z) = g • q z := by
  obtain ⟨J,F,n,A,a,hr,hh,_,ha,rfl⟩ := hy
  exact ⟨stage_closed D J F n,ha.to_stage hH amb.symm hr hh⟩

theorem begin_family {p : C(Z,Space S k H)} (hi : Initial S k H p) :
    Family D J F 0 (fun _ : Z => ∅) (fun z x => (false,value p z x)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    constructor <;> simp
  · intro p
    exact isClopen_empty
  · simp
  · exact continuous_pi fun x => continuous_const.prodMk ((continuous_apply x).comp (continuous_value p))
  · intro g z x
    change (false,value p (g • z) x) = (false,value p z (g⁻¹*x))
    unfold value
    rw [hi.eqv]
    rfl
  · intro z
    refine ⟨by simp [reserved,region],⟨?_,?_⟩,by simp⟩
    · exact fun x s t => ⟨(hi.slack z x s).le,(p z).property.2.1 x s t⟩
    · exact (p z).property.2.2
  · refine ⟨2,fun z => ?_⟩
    have emp : reserved (fun x => (false,value p z x)) = ∅ := by simp [reserved]
    rw [emp,show largest J 0 = 1 by simp [largest]]
    exact hi.short z

theorem retained_initial [Nonempty Z] (D : Proper S) {p : C(Z,Space S k H)}
    (hi : Initial S k H p) (hl : (k : ℝ) < l) :
    (retained (H := H) (k := k) Z D l).Nonempty := by
  let J : ℕ → Shape G := fun _ => ⟨∅,∅,0,0,0,0,0,0,0⟩
  let F : ℕ → Space S k H := fun _ => p (Classical.arbitrary _)
  refine ⟨_,J,F,0,_,_,?_,?_,?_,begin_family hi,rfl⟩
  · constructor <;> simp
  · constructor <;> simp
  · simpa [loss] using hl

end Paper5.Reduction.Shapes
