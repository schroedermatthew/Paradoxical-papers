import Paper9.AFLimit

/-! Theorem 9. The orbit of the limiting homeomorphism is exactly
the original relation, including the two distinguished endpoints. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}


namespace Limit

variable {b : Base R} {q : X} {r : Run b q} {f : X → X} (h : Limit r f)
include h

theorem persist {i : ℕ} {a : X} (keep : ∀ j ≥ i, a ∈ (r.s j).M) :
    f a = (r.s i).T a := by
  have constant (j) (le : i ≤ j) : (r.s j).T a = (r.s i).T a := by
    induction le with
    | refl => rfl
    | @step k le ih => exact ((r.step k).fix a (keep _ (Nat.le_succ_of_le le))).trans ih
  obtain ⟨n,e⟩ := h a
  exact (e (max n i) (le_max_left _ _)).symm.trans (constant _ (le_max_right _ _))

variable [CompactSpace X] [ZeroDimensionalSpace X]

theorem generates (S : X → X → Prop) (eq : Equivalence S) (move : ∀ z, S z (f z))
    (x y : X) (xy : R x y) : S x y := by
  obtain ⟨i,hi⟩ := (b.union _ _).mp xy
  have rx := b.mono (r.high i) _ _ hi
  obtain ⟨a,ha,xa⟩ := (r.s i).mark.hit x
  by_cases lost : ∃ j ≥ i, a ∈ (r.s j).M ∧ a ∉ (r.s (j+1)).M
  · obtain ⟨j,ij,hj,hn⟩ := lost
    have le := b.mono (r.kmono ij)
    apply all_but_one (b.t _) (r.s j).move (r.s j).cycle (e := a) (le x y rx) S eq
    intro z xz ne
    have az := (b.t _).equiv.trans ((b.t _).equiv.symm (le x a xa)) xz
    obtain ⟨e,g⟩ := (r.step j).drop a hj hn z az ne
    rw [← e,← h.frozen g]
    exact move z
  · have keep (j) (le : i ≤ j) : a ∈ (r.s j).M := by
      induction le with
      | refl => exact ha
      | @step k le ih => by_contra hn; exact lost ⟨k,le,ih,hn⟩
    obtain ⟨d,hd,xd⟩ := (r.s i).spare.hit x
    apply all_but_one (b.t _) (r.s i).move (r.s i).cycle (e := d) rx S eq
    intro z xz ne
    by_cases hz : z ∈ (r.s i).M
    · have e := (r.s i).mark.thin hz ha ((b.t _).equiv.trans ((b.t _).equiv.symm xz) xa)
      rw [e,← h.persist keep]; exact move a
    · have hn : z ∉ (r.s i).free := by
        rintro (hm|hs)
        · exact hz hm
        · exact ne ((r.s i).spare.thin hs hd ((b.t _).equiv.trans ((b.t _).equiv.symm xz) xd))
      rw [← h.frozen hn]; exact move z

end Limit

def Powers (T : X ≃ₜ X) (x y : X) := ∃ n : ℤ, (T ^ n) x = y

theorem power_eqv (T : X ≃ₜ X) : Equivalence (Powers T) := by
  refine ⟨fun x => ⟨0,by simp⟩,?_,?_⟩
  · rintro x _ ⟨n,rfl⟩
    exact ⟨-n,by rw [zpow_neg,Homeomorph.inv_apply,Homeomorph.symm_apply_apply]⟩
  · rintro x _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨m+n,by rw [zpow_add,Homeomorph.mul_apply]⟩

theorem powers_sub (h : Equivalence R) {T : X ≃ₜ X} (move : ∀ z, R z (T z))
    {x y} (r : Powers T x y) : R x y := by
  obtain ⟨n,rfl⟩ := r
  induction n using Int.induction_on with
  | zero => simpa using h.refl x
  | succ i ih =>
    rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply]
    exact h.trans ih (move _)
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Homeomorph.mul_apply,Homeomorph.inv_apply]
    apply h.trans ih
    exact h.symm (by simpa using move (T.symm ((T ^ (-(i : ℤ))) x)))

end Paper9.AF

namespace Paper9
open AF
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ZeroDimensionalSpace X] [FirstCountableTopology X] [PerfectSpace X] [Nonempty X]

theorem theorem9 {R : X → X → Prop} (ha : IsAF R) (hd : ∀ x, Dense {y | R x y}) :
    SingleHomeomorphism R := by
  obtain ⟨b⟩ := base ha hd
  obtain ⟨r⟩ := run b (Classical.arbitrary X)
  obtain ⟨T,hT⟩ := r.homeo
  exact ⟨T,fun x y => ⟨hT.generates (Powers T) (power_eqv T)
    (fun z => ⟨1,by rw [zpow_one]⟩) x y,powers_sub b.eqv hT.move⟩⟩

end Paper9
