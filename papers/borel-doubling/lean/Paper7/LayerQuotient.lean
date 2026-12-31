import Paper7.LayerQuotientBase

/-!
# Paper 7, §14.3. The Borel incidence lists

The newly adjoined factor is independent of the old prefix subgroup.
Consequently all cyclic parents are distinct even after quotienting.
Changing the representative at the next level can permute the list
but does not change its range.
-/

noncomputable section
open Function Set MeasureTheory
namespace Paper7.Layer

variable {G I : Type} [Group G] {n : ℕ} (j : I → Cyclic n × G →* G)

/-- The descendant copy meets the old prefix subgroup trivially. -/
theorem lower_separate (hj : ∀ i, Injective (j i)) (w : List I) (g : G)
    (hg : lower j w g ∈ H j w) : g = 1 := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simpa using hg
  | append_singleton w i ih =>
    rw [lower_snoc,H_snoc] at hg
    obtain ⟨a,ha,b,he⟩ := hg
    have eq : lower j w (j i (1,g) * (j i (b,1))⁻¹) = a := by
      rw [map_mul,map_inv,he,arm_apply,mul_inv_cancel_right]
    have same := hj i (mul_inv_eq_one.mp (ih _ (by rw [eq]; exact ha)))
    exact congrArg Prod.snd same

variable [Countable G] [NeZero n]

theorem lower_free (hj : ∀ i, Injective (j i)) (w : List I) (x : free G) :
    Injective (fun g => rep j w (lower j w g • x)) := by
  intro g h e
  obtain ⟨a,ha,eq⟩ := (rep_eq_iff j _ _ _).mp e
  have same : a * lower j w g = lower j w h := by
    by_contra bad
    apply free_smul ((lower j w h)⁻¹ * (a * lower j w g))
      (fun he => bad (inv_mul_eq_one.mp he).symm) x
    rw [mul_smul,mul_smul,eq,inv_smul_smul]
  apply mul_inv_eq_one.mp
  apply lower_separate j hj w
  rw [map_mul,map_inv,← same,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  exact (H j w).inv_mem ha

theorem parent_injective (hj : ∀ i, Injective (j i)) (w : List I) (i : I) (x : free G) :
    Injective (fun b => rep j w (arm j w i b • x)) :=
  fun _ _ he => congrArg Prod.fst (hj i (lower_free j hj w x he))

theorem parent_inj (hj : ∀ i, Injective (j i)) (v : Site j) (hv : v.val.1 ≠ []) :
    Injective (parent j v) := by
  intro a b he
  unfold parent at he
  cases h : v.val.1.getLast? with
  | none => exact (hv (by simpa using h)).elim
  | some i =>
    rw [h] at he
    exact parent_injective j hj _ i v.val.2 ((site_eq j _ _ _).mp he)

theorem child_inj (v : Site j) : Injective (child j v) := by
  intro i k e
  have h := congrArg (fun u : Site j => u.val.1) e
  simpa using h

theorem child_parent_child (v : Site j) (i : I) (b : Cyclic n) :
    child j (parent j (child j v i) b) i = child j v i := by
  change child j (parent j (site j (v.val.1 ++ [i]) v.val.2) b) i =
    site j (v.val.1 ++ [i]) v.val.2
  rw [parent_site,child_site,site_eq,rep_invariant j _ _ (arm_mem j _ _ _),rep_rep]

theorem exists_parent (v : Site j) (i : I) :
    ∃ b, parent j (child j v i) b = v := by
  let x := rep j (v.val.1 ++ [i]) v.val.2
  have eq : rep j (v.val.1 ++ [i]) v.val.2 = rep j (v.val.1 ++ [i]) x :=
    (rep_rep j _ _).symm
  obtain ⟨b,h⟩ := (rep_snoc_fiber j v.val.1 i x v.val.2).mp eq
  refine ⟨b,?_⟩
  change parent j (site j (v.val.1 ++ [i]) v.val.2) b = v
  rw [parent_site]
  exact Subtype.ext (Prod.ext rfl (h.symm.trans v.property))

section Measurability
variable [Countable I] [MeasurableSpace (List I)] [MeasurableSingletonClass (List I)]

instance standard_site : StandardBorelSpace (Site j) := by
  have h : Measurable (fun p : List I × free G => rep j p.1 p.2) :=
    measurable_from_prod_countable_right (measurable_rep j)
  exact (measurableSet_eq_fun h measurable_snd).standardBorel

theorem measurable_child (i : I) : Measurable (fun v => child j v i) := by
  have m : Measurable (fun p : List I × free G => site j (p.1 ++ [i]) p.2) :=
    measurable_from_prod_countable_right (fun w => measurable_site j (w ++ [i]))
  exact m.comp measurable_subtypeVal

theorem measurable_parent (b : Cyclic n) : Measurable (fun v => parent j v b) := by
  let f := fun p : List I × free G =>
    match p.1.getLast? with
    | none => site j p.1 p.2
    | some i => site j p.1.dropLast (arm j p.1.dropLast i b • p.2)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro w
    cases e : w.getLast? with
    | none => simpa [f,e] using measurable_site j w
    | some i =>
      have m : Measurable (fun x : free G => arm j w.dropLast i b • x) :=
        (continuous_const_smul _).measurable
      simpa [f,e,Function.comp_def] using (measurable_site j w.dropLast).comp m
  have eq : (fun v => parent j v b) = f ∘ Subtype.val := by
    funext v
    cases e : v.val.1.getLast? <;> simp [f,parent,e]
  rw [eq]
  exact hf.comp measurable_subtypeVal

end Measurability
end Paper7.Layer
