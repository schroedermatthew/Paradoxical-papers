import Paper7.Spare

/-!
# Paper 7, §3.6. Packing countably many copies into two

The third input tag starts a tower at each point. Iterating the
restriction to the first two input tags gives disjoint levels, since
the third tag lands outside the range of this restriction.
-/

open Function
namespace Paper7.Unrestricted

private theorem distinct {X Y : Type} {start : X → Y} {step : Y → Y}
    (a : Injective start) (b : Injective step) (miss : ∀ x y, step y ≠ start x)
    (x y : X) (n m : ℕ) (e : step^[n] (start x) = step^[m] (start y)) :
    x = y ∧ n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨a e,rfl⟩
    | succ m =>
      rw [iterate_succ_apply'] at e
      exact (miss _ _ e.symm).elim
  | succ n ih =>
    cases m with
    | zero =>
      rw [iterate_succ_apply'] at e
      exact (miss _ _ e).elim
    | succ m =>
      rw [iterate_succ_apply',iterate_succ_apply'] at e
      obtain ⟨h,rfl⟩ := ih m (b e)
      exact ⟨h,rfl⟩

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

theorem towers (hg : ∀ g : G, Measurable (fun x : X => g • x)) (h : Packs G X 3 2) :
    ∃ f : X × ℕ → X × Fin 2, Measurable f ∧ Injective f ∧
      ∀ p, ∃ g : G, g • p.1 = (f p).1 := by
  obtain ⟨l,lf,lm,li⟩ := h
  have hd := measurable_dispatch hg lf lm
  let start := fun x : X => dispatch l (x,Fin.last 2)
  let step := fun p : X × Fin 2 => dispatch l (p.1,p.2.castSucc)
  have a : Injective start := fun _ _ e => congrArg Prod.fst (li e)
  have b : Injective step := fun _ _ e =>
    Prod.ext (Prod.mk.inj (li e)).1 (Fin.castSucc_injective _ (Prod.mk.inj (li e)).2)
  have miss (x p) : step p ≠ start x :=
    fun e => Fin.castSucc_ne_last p.2 (congrArg Prod.snd (li e))
  have ma : Measurable start := hd.comp (measurable_id.prodMk measurable_const)
  have mb : Measurable step := hd.comp
    (measurable_fst.prodMk ((measurable_of_countable (Fin.castSucc (n := 2))).comp measurable_snd))
  refine ⟨fun p => step^[p.2] (start p.1),measurable_from_prod_countable_left
    (fun n => (mb.iterate n).comp ma),?_,?_⟩
  · rintro ⟨x,n⟩ ⟨y,m⟩ e
    obtain ⟨rfl,rfl⟩ := distinct a b miss x y n m e
    rfl
  · rintro ⟨x,n⟩
    change ∃ g : G, g • x = (step^[n] (start x)).1
    induction n with
    | zero => exact ⟨(l (x,Fin.last 2)).1,rfl⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih
      let p := step^[n] (start x)
      refine ⟨(l (p.1,p.2.castSucc)).1 * g,?_⟩
      rw [mul_smul,hg,iterate_succ_apply']
      rfl

end Paper7.Unrestricted
