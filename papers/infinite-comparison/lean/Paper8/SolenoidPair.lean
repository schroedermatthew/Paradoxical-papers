import Paper8.SolenoidEmbedding
import Paper8.ExampleSolenoidTransfer
import Paper8.ExampleEndsFree

/-! §10.4. The two independent translation parameters. We group the
first coordinates of the countably many solenoid pairs together, and
likewise for the second coordinates. -/

open Paper8.Dyadic Paper8.Plane
noncomputable section
namespace Paper8.Solenoid

abbrev Column := ℕ → S
abbrev Pair := Column × Column
abbrev K₂ := Ends.Space × Pair

def column (θ : ℕ → ℝ) : D →+ Column where
  toFun x i := J (θ i) x
  map_add' x y := funext fun i => map_add (J (θ i)) x y
  map_zero' := funext fun i => (J (θ i)).map_zero

def embed (θ : ℕ → ℝ) : (D × D) →+ Pair := (column θ).prodMap (column θ)

theorem column_dense {θ : ℕ → ℝ} (h : Independent θ) : DenseRange (column θ) := by
  apply (dense_product h).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨n • u,funext fun i => show J (θ i) (n • u) = _ by rw [map_zsmul,J_u]⟩

theorem embed_dense {θ : ℕ → ℝ} (h : Independent θ) : DenseRange (embed θ) :=
  (column_dense h).prodMap (column_dense h)

theorem embed_injective {θ : ℕ → ℝ} (h : Independent θ) : Function.Injective (embed θ) := by
  have ne : θ 0 ≠ 0 := LinearIndependent.ne_zero (some 0) h
  intro x y e
  exact Prod.ext (J_inj ne (congrArg (fun v : Pair => v.1 0) e))
    (J_inj ne (congrArg (fun v : Pair => v.2 0) e))

def push (q : Q) (x : Pair) : Pair :=
  ((q.val.toAdd e₁).1 • x.1 + (q.val.toAdd e₂).1 • x.2,
    (q.val.toAdd e₁).2 • x.1 + (q.val.toAdd e₂).2 • x.2)

def zoom (k : Z) (x : Pair) : Pair :=
  (fun i => dil k (x.1 i),fun i => dil k (x.2 i))

theorem push_cont (q : Q) : Continuous (push q) := by
  unfold push
  fun_prop

theorem zoom_cont (k : Z) : Continuous (zoom k) :=
  (continuous_pi fun i => (dil_continuous k).comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_pi fun i => (dil_continuous k).comp ((continuous_apply i).comp continuous_snd))

theorem push_embed (θ : ℕ → ℝ) (q : Q) (x : PlaneD) :
    push q (embed θ x.toAdd) = embed θ (matrix q x).toAdd := by
  change push q (column θ x.toAdd.1,column θ x.toAdd.2) =
    (column θ (Dyadic.extend q x.toAdd).1,column θ (Dyadic.extend q x.toAdd).2)
  simp only [push,Dyadic.extend,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_zsmul]

theorem zoom_embed (θ : ℕ → ℝ) (k : Z) (x : PlaneD) :
    zoom k (embed θ x.toAdd) = embed θ (scale₂ k x).toAdd := by
  exact Prod.ext (funext fun i =>
    (intertwine scale₂ scale₂_z ((J (θ i)).comp (AddMonoidHom.fst D D)) k x).symm)
    (funext fun i =>
    (intertwine scale₂ scale₂_z ((J (θ i)).comp (AddMonoidHom.snd D D)) k x).symm)

end Paper8.Solenoid
