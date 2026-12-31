import Paper5.GroveMixed
import Paper5.GroveFlip

/-! # Reading a leading coefficient by flipping independent edges -/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

def Apart (T : Finset E) (x : X) :=
  (∀ e ∈ T, F.edge x e.1 e.2) ∧
    ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬ F.Linked x e.1 f.1

def Detect (T : Finset E) (x : X) (δ : C(Z,ℤ) →+ ℤ) :=
  ∀ S : Finset E, S.card ≤ T.card → ∀ a : C(X,ℤ),
    δ (F.mono S a) = if S = T then a x else 0

theorem detector (T : Finset E) (x : X) (h : F.Apart T x) :
    ∃ δ, F.Detect T x δ := by
  obtain ⟨z,hz,hin,hout⟩ := F.flip_bits T x h.1 h.2
  let p : C(Z,ℤ) →+ Cube E :=
    { toFun := fun f b => f (z b)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let b₀ : E → Bool := fun _ => false
  let δ : C(Z,ℤ) →+ ℤ :=
    { toFun := fun f => mixed T.toList (p f) b₀
      map_zero' := by simp
      map_add' := by intros; simp }
  refine ⟨δ,fun S hs a => ?_⟩
  change mixed T.toList (p (F.mono S a)) b₀ = _
  by_cases he : S = T
  · subst S
    have eq : p (F.mono T a) = cubeTest T (a x) := by
      funext b
      change F.mono T a (z b) = _
      rw [F.mono_apply,hz,cubeTest]
      exact congrArg (a x * ·) (prod_congr rfl (hin b))
    rw [eq,ite_eq_left rfl]
    simpa using mixed_prod T.toList T.nodup_toList (a x) b₀
  obtain ⟨i,hi,no⟩ := not_subset.mp (show ¬ T ⊆ S from
    fun e => he (eq_of_subset_of_card_le e hs).symm)
  rw [ite_eq_right he,mixed_ignore T.toList i (mem_toList.mpr hi)]
  · rfl
  intro b c hc
  change F.mono S a (z b) = F.mono S a (z c)
  rw [F.mono_apply,F.mono_apply,hz,hz]
  congr 1
  apply prod_congr rfl
  intro j hj
  by_cases h : j ∈ T
  · rw [hin _ j h,hin _ j h,hc j (by rintro rfl; contradiction)]
  exact (hout b j h).trans (hout c j h).symm

def move (g : Γ) (T : Finset E) := T.image (g • ·)

theorem move_card (g : Γ) (T : Finset E) : (move g T).card = T.card :=
  card_image_of_injective _ (MulAction.injective g)

theorem move_mul (g h : Γ) (T : Finset E) : move g (move h T) = move (g*h) T := by
  simp only [move,image_image,Function.comp_def,mul_smul]

theorem bit_smul (g : Γ) (z : Z) (e : E) : F.bit (g • e) (g • z) = F.bit e z := by
  rw [F.bit_apply,F.bit_apply]
  apply if_congr _ rfl rfl
  refine and_congr (F.eqv g _ _ _) (not_congr ?_)
  change (z.val.2 (g⁻¹ • g • e.1)).map (g • ·) = some (g • e.2) ↔ _
  rw [inv_smul_smul]
  cases z.val.2 e.1 <;> simp [(MulAction.injective g).eq_iff]

theorem pull_mono [ContinuousConstSMul Γ X] (g : Γ) (T : Finset E) (a : C(X,ℤ)) :
    pull g (F.mono T a) = F.mono (move g⁻¹ T) (pull g a) := by
  ext z
  rw [pull_apply,F.mono_apply,F.mono_apply,pull_apply,move,prod_image (MulAction.injective g⁻¹).injOn]
  refine congrArg (a (g • z.val.1) * ·) (prod_congr rfl fun e _ => ?_)
  simpa only [inv_smul_smul] using (F.bit_smul g⁻¹ (g • z) e).symm

end Paper5.Grove.Family
