import Mathlib.Data.Finset.Functor
import Paper7.PatchBase

/-! # Paper 7, §13.3. Breaking a period outside a finite array window

Permuting the input tags at a single site preserves legality. The two
input tags there have distinct complete outputs, even if their move
colors agree. Thus the swap changes exactly one coordinate of the shift.
-/

noncomputable section
open Set Function Filter Topology Classical
open Paper7.Arrays.Example (Γ T Alphabet step)
namespace Paper7.Patch
variable {n : ℕ}

theorem infinite_group (y : T n) : Infinite (Γ n) := by
  by_contra! fin
  let := Fintype.ofFinite (Γ n)
  have eq := Fintype.card_congr (physical y)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at eq
  exact (Nat.ne_of_lt (Nat.lt_succ_self n)) (Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq)

def retag (y : T n) (p : Γ n → Equiv.Perm (Fin n)) : T n := by
  refine ⟨fun g i => y.val g (p g i),?_⟩
  intro g j
  obtain ⟨⟨c,i⟩,hc,hu⟩ := y.property g j
  refine ⟨(c,(p (g * step n c)).symm i),?_,?_⟩
  · simpa only [Equiv.apply_symm_apply] using hc
  · rintro ⟨a,b⟩ h
    have e := hu (a,p (g * step n a) b) h
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((Equiv.eq_symm_apply _).mpr e')

theorem change_one (hn : 2 ≤ n) (y : T n) (u : Γ n) :
    ∃ z : T n, z.val u ≠ y.val u ∧ ∀ v, v ≠ u → z.val v = y.val v := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  let p := fun g => if g = u then Equiv.swap i j else (1 : Equiv.Perm (Fin n))
  refine ⟨retag y p,?_,?_⟩
  · intro he
    have e : y.val u (p u i) = y.val u i := congrFun he i
    simp only [p,ite_true,Equiv.swap_apply_left] at e
    have h : physical y (u,j) = physical y (u,i) := by simp only [physical_apply,e]
    have bad : j = i := congrArg Prod.snd ((physical y).injective h)
    exact (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val bad)
  · intro v hv
    funext k
    change y.val v (p v k) = y.val v k
    simp [p,hv]

theorem break_period (hn : 2 ≤ n) (g : Γ n) (hg : g ≠ 1) (y : T n) (F : Finset (Γ n)) :
    ∃ z : T n, g • z ≠ z ∧ ∀ v ∈ F, z.val v = y.val v := by
  by_cases h : g • y = y
  · let := infinite_group y
    obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset F
    have ne : g⁻¹ * u ≠ u := by
      intro e
      apply hg
      exact inv_eq_one.mp (mul_right_cancel (e.trans (one_mul u).symm))
    obtain ⟨z,hz,rest⟩ := change_one hn y u
    refine ⟨z,?_,fun v hv => rest v (by rintro rfl; contradiction)⟩
    intro e
    apply hz
    exact (congrArg (fun a : T n => a.val u) e.symm).trans
      ((rest _ ne).trans (congrArg (fun a : T n => a.val u) h))
  exact ⟨y,h,fun _ _ => rfl⟩

theorem moved_dense (hn : 2 ≤ n) (g : Γ n) (hg : g ≠ 1) :
    Dense {y : T n | g • y ≠ y} := by
  intro y
  choose z hz he using break_period hn g hg y
  have tend : Tendsto z atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({v} : Finset (Γ n))] with F h
    exact (he F v (h (Finset.mem_singleton_self _))).symm
  exact mem_closure_of_tendsto tend (Eventually.of_forall hz)

end Paper7.Patch
