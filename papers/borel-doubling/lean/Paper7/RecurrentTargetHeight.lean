import Paper7.RecurrentHeight
import Paper7.RecurrentInterior

/-! # Paper 7, §7.2. The prescribed target determines its heights

Every step of a path supplied by completeness has its slot level
recorded at the source. The test cutoff can therefore be chosen
before the departures above the target have been assigned.
-/

noncomputable section
namespace Paper7.Recurrent
variable {n j : ℕ} {x y : Z n}

theorem target_height (hx : (plan n j).target x.val 1) (hy : (plan n j).target y.val 1) :
    ∀ v ∈ vertices (plan n j).patch, heightAt x v = heightAt y v := by
  have path {u : Word} (h : Reach (plan n) (plan n j).patch u) :
      heightAt x (FreeGroup.mk u) = heightAt y (FreeGroup.mk u) := by
    induction h with
    | root => simp [← FreeGroup.one_eq_mk]
    | @step w a i _ ha hw _ ih =>
      have eq := (hx (w,i) hw).trans (hy (w,i) hw).symm
      simp only [one_mul] at eq
      rw [show FreeGroup.mk (w++[a]) = FreeGroup.mk w * edge a from rfl,
        height_step,height_step,ih]
      simp only [delta,level_eq ha,eq]
  intro v m
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp m
  exact path ((complete n j).path q hq)

end Paper7.Recurrent
