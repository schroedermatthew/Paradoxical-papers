import LampDimension.HorizontalTone

/-! # §4.3. The two colors and the chosen level
A box cut by some level defines the boundary color. On this color the
cutting index is unique even for neighboring points. On the other
color take the first level touching the box. See [CJMST, Lemma 4.7]. -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli
namespace Plan
variable {m r : ℕ} {X : Type} [MulAction W X] [MeasurableSpace X]
    {x y z : X} {i : palette m}
namespace Tone
variable {L : Plan m r X} (t : Tone L)

def touches (n : ℕ) (x : X) := x ∈ thick m r (t.V n)

def outside (n : ℕ) (x : X) := x ∈ thick m r (t.V n)ᶜ

def red (x : X) := ∃ n, t.touches n x ∧ t.outside n x

def ok (n : ℕ) (x : X) := t.touches n x ∧ (t.red x → t.outside n x)

theorem exists_ok (x : X) : ∃ n, t.ok n x := by
  rcases em (t.red x) with ⟨n,h,g⟩|blue
  · exact ⟨n,h,fun _ => g⟩
  obtain ⟨n,_,h⟩ := t.often x 0
  exact ⟨n,here m r (show x ∈ t.V n from h),fun e => (blue e).elim⟩

def level (x : X) := Nat.find (t.exists_ok x)

theorem hit (x : X) : t.touches (t.level x) x := (Nat.find_spec (t.exists_ok x)).1
theorem miss (x : X) (e : t.red x) : t.outside (t.level x) x :=
  (Nat.find_spec (t.exists_ok x)).2 e

theorem earlier (xy : Near m r x y) (color : t.red x ↔ t.red y) :
    t.level y ≤ t.level x := by
  rcases em (t.red x) with red|blue
  · by_contra! lt
    obtain ⟨a,ha,ea⟩ := t.hit x
    obtain ⟨b,hb,eb⟩ := t.hit y
    obtain ⟨c,hc,ec⟩ := t.miss y (color.mp red)
    exact hc (t.divides lt ha hb
      (widen (by omega) (chain (back ea) (chain xy eb)))
      (widen (by omega) (chain (back ea) (chain xy ec))))
  have h : y ∈ t.V (t.level x) := by
    by_contra e
    exact blue ⟨_,t.hit x,y,e,xy⟩
  exact Nat.find_min' (t.exists_ok y)
    ⟨here m r h,fun e => (blue (color.mpr e)).elim⟩

theorem level_eq (xy : Near m r x y) (color : t.red x ↔ t.red y) :
    t.level x = t.level y :=
  le_antisymm (t.earlier (back xy) color.symm) (t.earlier xy color)

theorem near_patch (x : X) :
    ∃ y ∈ (L.p (t.level x) (t.c x)).A, Near m (r+cost r (t.level x)) x y := by
  obtain ⟨u,hu,eu⟩ := t.hit x
  change u ∈ L.U (t.level x) (t.c u) at hu
  rw [← t.same (widen (by omega) eu)] at hu
  obtain ⟨y,hy,e⟩ := L.enlarged _ _ hu
  exact ⟨y,hy,chain eu e⟩

variable [MeasurableConstSMul W X]

theorem m_touches (n : ℕ) : Measurable (t.touches n) := (thick_B m r (t.bV n)).mem
theorem m_outside (n : ℕ) : Measurable (t.outside n) := (thick_B m r (t.bV n).compl).mem
theorem m_red : Measurable t.red :=
  Measurable.exists fun n => (t.m_touches n).and (t.m_outside n)

theorem m_level : Measurable t.level :=
  Measurable.find (f := fun i _ => i) (p := t.ok) (fun _ => measurable_const)
    (fun n => ((t.m_touches n).and (t.m_red.imp (t.m_outside n))).setOf) t.exists_ok

end Tone
end Plan
end LampDimension.Horizontal
