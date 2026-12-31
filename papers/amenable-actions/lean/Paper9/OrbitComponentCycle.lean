import Paper9.AFRealization
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.MetricSpace.Basic

/-! §9.5. Run through the finite list of components. Apply the
homeomorphism on the reference component exactly at the return. -/
open Set Filter Topology
namespace Paper9.OrbitG
open AF
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {n : ℕ}

omit [CompactSpace Y] [T2Space Y] in
lemma rows_cont {I : Type} [TopologicalSpace I] [DiscreteTopology I] (f : I × Y → X)
    (h : ∀ i, Continuous fun y => f (i,y)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨i,y⟩
  apply ((h i).comp continuous_snd).continuousAt.congr
  have ev : ∀ᶠ z : I × Y in 𝓝 (i,y), z.1 = i := continuous_fst.continuousAt
    ((isOpen_discrete ({i} : Set I)).mem_nhds (mem_singleton i))
  filter_upwards [ev] with z hz
  exact congrArg (fun j => f (j,z.2)) hz.symm

lemma cycle_rows (h : Y ≃ₜ Y) (U : Fin (n+1) × Y ≃ₜ X)
    {R : X → X → Prop} (r : Equivalence R)
    (e : ∀ i j x y, R (U (i,x)) (U (j,y)) ↔ Powers h x y) :
    SingleHomeomorphism R := by
  let p (i : Fin (n+1)) := if i = Fin.last n then h else Homeomorph.refl Y
  let rot := finRotate (n+1)
  let w : Fin (n+1) × Y ≃ Fin (n+1) × Y := {
    toFun := fun z => (rot z.1,p z.1 z.2)
    invFun := fun z => (rot.symm z.1,(p (rot.symm z.1)).symm z.2)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  have cw : Continuous w := rows_cont _ (fun i => (continuous_const (y := rot i)).prodMk (p i).continuous)
  let W := Continuous.homeoOfEquivCompactToT2 (f := w) cw
  let T := U.symm.trans (W.trans U)
  have move (i x) : T (U (i,x)) = U (rot i,p i x) := by
    change U (W (U.symm (U (i,x)))) = _
    rw [U.symm_apply_apply]
    rfl
  have one (i x) : Powers T (U (i,x)) (U (rot i,p i x)) :=
    ⟨1,by rw [zpow_one,move]⟩
  have eq := power_eqv T
  have hit (i : Fin (n+1)) (x) : Powers T (U (0,x)) (U (i,x)) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact eq.refl _
    | succ i ih =>
      have q : i < n := by omega
      have ne : (⟨i,by omega⟩ : Fin (n+1)) ≠ Fin.last n :=
        fun a => q.ne (congrArg Fin.val a)
      refine eq.trans (ih (by omega)) ?_
      simpa only [rot,finRotate_of_lt q,p,ite_eq_right ne,Homeomorph.refl_apply] using!
        one ⟨i,by omega⟩ x
  have lift (x y : Y) (a : Powers h x y) : Powers T (U (0,x)) (U (0,y)) := by
    let E (x y : Y) := Powers T (U (0,x)) (U (0,y))
    have equivalence : Equivalence E :=
      ⟨fun _ => eq.refl _,fun e => eq.symm e,fun e f => eq.trans e f⟩
    apply powers_sub equivalence _ a
    intro z
    refine eq.trans (hit (Fin.last n) z) ?_
    simpa only [rot,finRotate_last,p,ite_eq_left rfl] using one (Fin.last n) z
  refine ⟨T,fun x y => ⟨?_,powers_sub r ?_⟩⟩
  · obtain ⟨⟨i,x⟩,rfl⟩ := U.surjective x
    obtain ⟨⟨j,y⟩,rfl⟩ := U.surjective y
    intro a
    exact eq.trans (eq.symm (hit i x)) (eq.trans (lift _ _ ((e i j x y).mp a)) (hit j y))
  intro z
  obtain ⟨⟨i,x⟩,rfl⟩ := U.surjective z
  rw [move,e]
  by_cases a : i = Fin.last n
  · exact ⟨1,by rw [zpow_one]; simp [p,a]⟩
  simpa only [p,ite_eq_right a,Homeomorph.refl_apply] using! (power_eqv h).refl x

end Paper9.OrbitG
