import Paper7.RecurrentCorrection

/-! # Paper 7, §6.5. Interior edges cancel at one absolute cutoff -/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent
variable {n k : ℕ}

theorem cancel_internal (V : Finset Γ) (S : Finset Slot) (hs : ∀ a ∈ S, rev a ∈ S)
    (f : Γ → Slot → ℤ)
    (inner : ∀ v ∈ V, ∀ a, v * edge a ∈ V → f (v * edge a) (rev a) = -f v a)
    (outer : ∀ v ∈ V, ∀ a, v * edge a ∉ V → f v a ≤ 0) :
    (∑ v ∈ V, ∑ a ∈ S, f v a) ≤ 0 := by
  let E := V ×ˢ S
  let p := fun q : Γ × Slot => q.1 * edge q.2 ∈ V
  let b := fun q : Γ × Slot => (q.1 * edge q.2,rev q.2)
  let u := fun q : Γ × Slot => f q.1 q.2
  have flipped (q : Γ × Slot) (h : q ∈ E.filter p) : u (b q) = -u q :=
    inner q.1 (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1 _ (Finset.mem_filter.mp h).2
  have z : ∑ q ∈ E.filter p, u q = 0 := by
    refine Finset.sum_involution (fun q _ => b q) (fun q h => by rw [flipped q h,add_neg_cancel])
      ?_ ?_ ?_
    · intro q h ne e
      have eq := flipped q h
      rw [e] at eq
      omega
    · intro q h
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp h
      obtain ⟨hv,ha⟩ := Finset.mem_product.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hs _ ha⟩,
        by simpa only [p,b,edge_rev,mul_inv_cancel_right] using hv⟩
    · intro q _
      simp [b,edge_rev]
  change (∑ v ∈ V, ∑ a ∈ S, u (v,a)) ≤ 0
  rw [← Finset.sum_product,← Finset.sum_filter_add_sum_filter_not E p u,z,zero_add]
  refine Finset.sum_nonpos fun q h => ?_
  exact outer _ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1 _ (Finset.mem_filter.mp h).2

namespace Game.Values
variable {P : FreeScores n k} (G : Values P)

def time (x : Z n) (t : ℤ) (v : Γ) := t - heightAt x v

theorem time_next (x : Z n) (t : ℤ) (v : Γ) (a : Slot) :
    time x t (v * edge a) = time x t v - delta x v a := by
  simp only [time,height_step,sub_add_eq_sub_sub]

def actual (P : FreeScores n k) (x : Z n) (t : ℤ) (v : Γ) (a : Slot) :=
  P.F a (time x t v - delta x v a) (v⁻¹ • x)

theorem rise_at (x : Z n) (v : Γ) (a : Slot) :
    rise a (v⁻¹ • x) = delta x v a := by simp only [rise,delta,shift,inv_inv,mul_one]

theorem flip_actual (x : Z n) (t : ℤ) (v : Γ) (a : Slot) :
    actual P x t (v * edge a) (rev a) = -actual P x t v a := by
  have q := P.flip a (time x t v) (v⁻¹ • x)
  rw [rise_at] at q
  unfold actual
  rw [time_next,delta_reverse,sub_neg_eq_add,sub_add_cancel,mul_inv_rev,mul_smul]
  exact q

def prediction (x : Z n) (t : ℤ) (v : Γ) (a : Slot) :=
  G.test (level n a) (x.val (v,level n a)) (time x t v) a

theorem flip_prediction (x : Z n) (t : ℤ) (v : Γ) (a : Slot) :
    G.prediction x t (v * edge a) (rev a) = -G.prediction x t v a := by
  unfold prediction
  rw [rev_level,time_next]
  exact G.flip_test _ _ _ _

theorem patch_height {V : Finset Γ} (h : Connected V) {x y : Z n}
    (eq : ∀ v ∈ V, ∀ i, x.val (v,i) = y.val (v,i)) :
    ∀ v ∈ V, heightAt x v = heightAt y v := by
  apply h.spread (fun v => heightAt x v = heightAt y v)
  · simp
  intro v hv a _ ih
  simp only [height_step,ih,delta,eq v hv]

end Game.Values
end Paper7.Recurrent
