import Paper7.PatchDensity

/-! # Paper 7, §11.1. Recovering every prescribed coordinate from a finite ball -/

noncomputable section
open Function Set Classical
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self step_generates)
open Paper7.TreeGame (X)
namespace Paper7.Patch
variable {n : ℕ}

def window (n R : ℕ) : Finset (Γ n) :=
  ((List.finite_length_le (Alphabet n) R).image (fun w => (w.map (step n)).prod)).toFinset

theorem mem_window {R : ℕ} (w : List (Alphabet n)) (hw : w.length ≤ R) :
    (w.map (step n)).prod ∈ window n R := by
  rw [window,Set.Finite.mem_toFinset]
  exact ⟨w,hw,rfl⟩

theorem has_window (V : Finset (Γ n)) : ∃ R, V ⊆ window n R := by
  choose f hf using step_generates n
  refine ⟨V.sup (fun g => (f g).length),fun g hg => ?_⟩
  rw [window,Set.Finite.mem_toFinset]
  exact ⟨f g,Finset.le_sup (f := fun j => (f j).length) hg,hf g⟩

theorem Model.window_action (P : Model n) {R : ℕ} (z : Γ n → X n)
    (step_ok : ∀ g ∈ window n R, ∀ i, g * step n i ∈ window n R →
      P.q i (z g) = z (g * step n i))
    (g : Γ n) (hg : g ∈ window n R) :
    P.act g⁻¹ (z 1) = z g := by
  rw [window,Set.Finite.mem_toFinset] at hg
  obtain ⟨w,hw,rfl⟩ := hg
  change w.length ≤ R at hw
  change P.act (w.map (step n)).prod⁻¹ (z 1) = z (w.map (step n)).prod
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    have h := mem_window (w ++ [i]) hw
    simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at h ⊢
    simp only [List.length_append,List.length_singleton] at hw
    have e : (step n i)⁻¹ = step n i := inv_eq_of_mul_eq_one_right (step_mul_self n i)
    rw [mul_inv_rev,e,map_mul,Equiv.Perm.mul_apply,ih (by omega),P.step_act]
    exact step_ok _ (mem_window w (by omega)) i h

/-- Every finite window is read exactly on a nonempty open set of trees.
No continuity of the model as a map on the whole space is needed. -/
theorem from_windows (models : ∀ (y : T n) (F : Finset (Γ n)),
    ∃ (P : Model n) (s : Γ n → Γ n) (U : Set (X n)), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∀ g ∈ F, (∀ j, P.label (s g • x,j) = y.val g j) ∧
        ∀ i, g * step n i ∈ F → P.q i (s g • x) = s (g * step n i) • x) :
    ModelsEverywhere n := by
  intro y V
  obtain ⟨R,hR⟩ := has_window V
  obtain ⟨P,s,U,ho,hu,ok⟩ := models y (window n R)
  refine ⟨P,(fun x => s 1 • x) '' U,(Homeomorph.smul (s 1)).isOpenMap _ ho,
    hu.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩ g hg
  have e := P.window_action (R := R) (fun a => s a • x)
    (fun a ha => (ok x hx a ha).2) g (hR hg)
  funext i
  rw [P.read,e]
  exact (ok x hx g (hR hg)).1 i

end Paper7.Patch
