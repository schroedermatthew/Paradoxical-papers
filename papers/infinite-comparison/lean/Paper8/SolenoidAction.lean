import Paper8.SolenoidPair

/-! The affine action on the two columns. On the dense translation
subgroup the action is the ordinary affine action on the dyadic plane.
Continuity extends the group law to the compact fiber. -/

open Paper8.Dyadic Paper8.Plane SemidirectProduct
noncomputable section
namespace Paper8.Solenoid

def move (g : Second) (a : PlaneD) : PlaneD :=
  g.left.left * scale₂ g.left.right (matrix g.right a)

theorem move_mul (g h : Second) (a : PlaneD) : move (g*h) a = move g (move h a) := by
  change g.left.left * scale₂ g.left.right (matrix g.right h.left.left) *
    scale₂ (g.left.right*h.left.right) (matrix (g.right*h.right) a) = _
  unfold move
  rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,map_mul,commute_matrix,map_mul,mul_assoc]

def transform (θ : ℕ → ℝ) (g : Second) (x : Pair) :=
  embed θ g.left.left.toAdd + zoom g.left.right (push g.right x)

theorem cont (θ : ℕ → ℝ) (g : Second) : Continuous (transform θ g) :=
  continuous_const.add ((zoom_cont _).comp (push_cont _))

theorem transform_embed (θ : ℕ → ℝ) (g : Second) (a : PlaneD) :
    transform θ g (embed θ a.toAdd) = embed θ (move g a).toAdd := by
  unfold transform
  rw [push_embed,zoom_embed,← map_add]
  rfl

theorem transform_mul {θ : ℕ → ℝ} (hθ : Independent θ) (g h : Second) (x : Pair) :
    transform θ (g*h) x = transform θ g (transform θ h x) := by
  refine (embed_dense hθ).induction_on x
    (isClosed_eq (cont θ (g*h)) ((cont θ g).comp (cont θ h))) ?_
  intro a
  change transform θ (g*h) (embed θ (Multiplicative.ofAdd a).toAdd) =
    transform θ g (transform θ h (embed θ (Multiplicative.ofAdd a).toAdd))
  rw [transform_embed,transform_embed,transform_embed,move_mul]

theorem push_one (x : Pair) : push 1 x = x := by
  change ((1:ℤ) • x.1 + (0:ℤ) • x.2,(0:ℤ) • x.1 + (1:ℤ) • x.2) = x
  simp

theorem zoom_one (x : Pair) : zoom 1 x = x :=
  Prod.ext (funext fun _ => dil_one _) (funext fun _ => dil_one _)

theorem transform_one (θ : ℕ → ℝ) (x : Pair) : transform θ 1 x = x := by
  change embed θ 0 + zoom 1 (push 1 x) = x
  rw [push_one,zoom_one,map_zero,zero_add]

@[instance_reducible] def second (θ : ℕ → ℝ) (hθ : Independent θ) : MulAction Second K₂ where
  smul g y := (g.right • y.1,transform θ g y.2)
  one_smul _ := Prod.ext (one_smul Q _) (transform_one _ _)
  mul_smul g h x := Prod.ext (mul_smul g.right h.right x.1) (transform_mul hθ g h x.2)

theorem second_continuous {θ : ℕ → ℝ} (hθ : Independent θ) :
    let _ := second θ hθ
    ContinuousConstSMul Second K₂ := by
  let _ := second θ hθ
  exact ⟨fun g => ((continuous_const_smul g.right).comp continuous_fst).prodMk
    ((cont θ g).comp continuous_snd)⟩

end Paper8.Solenoid
