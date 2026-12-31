import Paper7.TreeTags
import Paper7.TestActions

/-! # Paper 7, §8.3. Clopen choices of a matching

Take a finite cover by clopen strips disjoint from their partners. Process
each strip once and take its still available points. This avoids fixing
a particular ordering of the ball codes. -/

noncomputable section
open Classical Function Set
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame
variable {n : ℕ}

theorem selector (f : X n → X n) (hc : Continuous f) (hi : Involutive f)
    (free : ∀ x, f x ≠ x) : ∃ D : Set (X n), IsClopen D ∧ ∀ x, x ∈ D ↔ f x ∉ D := by
  have strip (x) : ∃ U : Set (X n), IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, f y ∉ U := by
    obtain ⟨w,hw⟩ : ∃ w, (f x).val w ≠ x.val w :=
      not_forall.mp (fun h => free x (Subtype.ext (funext h)))
    let V := {y : X n | y.val w = x.val w}
    have cv : IsClopen V := ((IsLocallyConstant.iff_continuous
      (fun y : X n => y.val w)).mpr ((continuous_apply w).comp continuous_subtypeVal)).isClopen_fiber _
    exact ⟨V \ f ⁻¹' V,cv.diff (cv.preimage hc),⟨rfl,hw⟩,fun _ hy hh => hy.2 hh.1⟩
  choose U cu bu hu using strip
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U (fun x => (cu x).2)
    (fun x _ => mem_iUnion.mpr ⟨x,bu x⟩)
  have finite (s : Finset (X n)) : ∃ D : Set (X n), IsClopen D ∧
      (∀ x ∈ D, f x ∉ D) ∧ ∀ i ∈ s, ∀ x ∈ U i, x ∈ D ∨ f x ∈ D := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,isClopen_empty,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨D,cd,ad,bd⟩ := ih
      refine ⟨D ∪ (U i \ f ⁻¹' D),cd.union ((cu i).diff (cd.preimage hc)),?_,?_⟩
      · intro x hx he
        rcases hx with a|a <;> rcases he with b|b
        · exact ad _ a b
        · exact b.2 (show f (f x) ∈ D by rw [hi]; exact a)
        · exact a.2 b
        · exact hu i x a.1 b.1
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl|h
        · by_cases ha : f x ∈ D
          · exact .inr (.inl ha)
          · exact .inl (.inr ⟨hx,ha⟩)
        exact (bd _ h x hx).imp Or.inl Or.inl
  obtain ⟨D,hd,ad,bd⟩ := finite F
  refine ⟨D,hd,fun x => ⟨ad x,fun h => ?_⟩⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact (bd i hi x hx).resolve_right h

open Division

/-- Theorem B(b), obstruction at every radius for clopen words. -/
theorem no_clopen (hn : 2 ≤ n) (w : X n → Γ n) (hw : IsLocallyConstant w)
    (hi : Involutive (fun x => w x • x)) (free : ∀ x, w x • x ≠ x) : False := by
  let f := fun x => w x • x
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (show Continuous (fun y : X n => w x • y) from continuous_const_smul _).continuousAt.congr_of_eventuallyEq
    filter_upwards [hw.eventually_eq x] with y hy
    exact congrArg (fun g => g • y) hy
  obtain ⟨D,hd,sel⟩ := selector f hc hi free
  let l : X n × (Fin 1 × Fin 2) → Γ n × Fin 1 :=
    fun p => (if p.2.2 = 0 then 1 else w p.1,0)
  have hl : IsLocallyConstant l :=
    ((hw.comp_continuous (show Continuous (Prod.fst : X n × (Fin 1 × Fin 2) → X n) from continuous_fst)).prodMk
      ((IsLocallyConstant.iff_continuous _).mpr continuous_snd)).comp
        (fun p => (if p.2.2 = 0 then 1 else p.1,0))
  have a (x : X n) : send l (x,0,0) = (x,0) := by simp [send,l]
  have b (x : X n) : send l (x,0,1) = (f x,0) := by simp [send,l,f]
  apply no_clopen_division (m := 1) (k := 2) le_rfl hn (by decide)
    (fun _ => D) (fun _ => hd) l hl
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro ⟨x,i,j⟩ (hx : x ∈ D) ⟨y,u,v⟩ (hy : y ∈ D) he
    fin_cases i; fin_cases u; fin_cases j <;> fin_cases v
    all_goals simp only [Fin.zero_eta, Fin.isValue, a] at he
    · have e : x = y := congrArg Prod.fst he
      rw [e]
    · have e : x = f y := congrArg Prod.fst he
      exact ((sel y).mp hy (e ▸ hx)).elim
    · have e : f x = y := congrArg Prod.fst he
      exact ((sel x).mp hx (e.symm ▸ hy)).elim
    · rw [show x = y from hi.injective (congrArg Prod.fst he)]
  · rintro ⟨x,i⟩ _
    have ei : i = 0 := Subsingleton.elim _ _
    subst i
    by_cases h : x ∈ D
    · exact ⟨(x,0,0),h,a x⟩
    · have e : f (f x) = x := hi x
      exact ⟨(f x,0,1),(sel _).mpr (by rw [e]; exact h),by rw [b,e]⟩

theorem no_array_clopen (hn : 2 ≤ n) (w : T n → Γ n) (hw : IsLocallyConstant w)
    (hi : Involutive (fun x => w x • x)) (free : ∀ x, w x • x ≠ x) : False := by
  apply no_clopen hn (w ∘ phi) (hw.comp_continuous phi_continuous)
  · intro x
    apply phi_injective
    simp only [comp_apply,phi_equivariant]
    exact hi (phi x)
  · intro x h
    exact free (phi x) ((phi_equivariant _ x).symm.trans (congrArg phi h))

end Paper7.TreeGame
