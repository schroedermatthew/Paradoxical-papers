import Paper9.PrimaryForward
import Paper9.Extension

/-! Section 5.3. Finite products satisfy (I) by projecting off one
factor and using the central extension lemma. The finitely generated
subgroups are finite because they have bounded exponent. -/

open Set
namespace Paper9

private theorem primary_pi (I : Type) [Finite I] :
    ∀ (P : I → Type) [∀ i, CommGroup (P i)],
      (∀ i, IsPruefer (P i)) → ConditionI (∀ i, P i) := by
  classical
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro P inst hP
    let f : (∀ i, P i) →* (∀ j, P (e j)) :=
      { toFun := fun v j => v (e j)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    apply (ih (fun j => P (e j)) (fun j => hP (e j))).of_injective f
    intro v w eq
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun eq j
  | h_empty =>
    intro P inst hP H
    refine ⟨∅,by simp,fun L e => False.elim (e.not_ge ?_)⟩
    intro x _
    exact (Subsingleton.elim (1 : ∀ i, P i) x) ▸ H.one_mem
  | @h_option I _ ih =>
    intro P inst hP
    let f := Pi.evalMonoidHom P none
    have onto : Function.Surjective f :=
      fun y => ⟨Pi.mulSingle none y,Pi.mulSingle_eq_same none y⟩
    let r : f.ker →* (∀ i : I, P (some i)) :=
      { toFun := fun v i => v.val (some i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have inj : Function.Injective r := by
      intro v w e
      apply Subtype.ext
      funext i
      cases i with
      | none =>
        exact (MonoidHom.mem_ker.mp v.property).trans (MonoidHom.mem_ker.mp w.property).symm
      | some j => exact congrFun e j
    exact ConditionI.extension f onto (by rw [Subgroup.center_eq_top]; exact le_top)
      ((ih (fun i => P (some i)) (fun i => hP (some i))).of_injective r inj)
      (hP none).condition (hP none).torsion

theorem PrueferProduct.properties {A : Type} [Group A] (h : PrueferProduct A) :
    LocallyFiniteGroup A ∧ ConditionI A := by
  obtain ⟨I,fi,P,gr,hP,⟨f⟩⟩ := h
  have hc : ConditionI A := (primary_pi I P hP).of_surjective f.toMonoidHom f.surjective
  have ht (x : A) : IsOfFinOrder x := by
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [← orderOf_pos_iff]
    change 0 < orderOf (f.toMonoidHom y)
    rw [orderOf_injective f.toMonoidHom f.injective]
    exact orderOf_pos_iff.mpr (IsOfFinOrder.pi fun i => (hP i).torsion (y i))
  have comm (x y : A) : Commute x y := by
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨v,rfl⟩ := f.surjective y
    change f u * f v = f v * f u
    rw [← map_mul,← map_mul,mul_comm]
  refine ⟨fun S => ?_,hc⟩
  let n := ∏ s ∈ S, orderOf s
  have pos : 0 < n := Finset.prod_pos fun s _ => orderOf_pos_iff.mpr (ht s)
  apply (hc.finite_pow pos).subset
  intro x hx
  change x^n = 1
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ hx)
  | one => exact one_pow _
  | mul x y _ _ e d => rw [(comm x y).mul_pow,e,d,one_mul]
  | inv x _ e => rw [inv_pow,e,inv_one]

end Paper9
