import Mathlib.Algebra.BigOperators.Field
import Paper3.MarkovBare

/-!
# Paper 3, §6.2: Leaf-insertion consistency and root-step invariance of bare masses
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov
open TreeSpec

namespace BalancedStars
variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

theorem sum_bareMass_insert_leaf {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    {u : RWord spec.Col} (hu_not : u ∉ S) (hu0 : u ≠ RWord.nil) (hup : u.parent ∈ S)
    (hmax : ∀ z ∈ S, z.1.length ≤ u.1.length)
    (f : B.BareAssign S) :
    (∑ f' ∈ Finset.univ.filter (fun f' : B.BareAssign (insert u S) =>
      B.restrictBare hS (Finset.subset_insert u S) f' = f), B.bareMass f') = B.bareMass f := by
  let c := lastColor u hu0
  have hnb_u := neighbor_getLast_eq_parent (lastColor_spec u hu0)
  -- No other neighbor of `u` lies in `S` (because `u` has maximum depth: any neighbor ≠ `u.parent` has length `|u| + 1`)!
  have hnb_only : ∀ c' : spec.Col, u.neighbor c' ∈ S → c' = c := fun c' hc' => by
    rcases RWord.neighbor_length_cases u c' with hgrow | ⟨hpar, _⟩
    · have := hmax _ hc'; omega
    · exact Option.some.inj ((getLast_of_neighbor_parent hu0 hpar).symm.trans (lastColor_spec u hu0))
  have hsub_ins : S ⊆ insert u S := Finset.subset_insert u S
  -- Case split on whether `(f u.parent)` has an active edge along `c`:
  by_cases hact : ∃ (sPar : {s // s ∈ B.stars}) (t_u : spec.VType) (e_u : spec.E),
      f.1 ⟨u.parent, hup⟩ = some sPar ∧ sPar.1.2 c = Sum.inr (t_u, e_u)
  · rcases hact with ⟨sPar, t_u, e_u, hfp, hsc⟩
    let Cand : Finset {s : spec.StarData // s ∈ B.stars} :=
      Finset.univ.filter fun s' => s'.1.1 = t_u ∧ s'.1.2 c = Sum.inr (sPar.1.1, e_u)
    -- Every extension `f'` assigns `some s'` with `s' ∈ Cand` at `u`, giving a bijection!
    let mkExt (s' : {s // s ∈ B.stars}) (hs' : s' ∈ Cand) : B.BareAssign (insert u S) :=
      ⟨fun w => if h : w.1 = u then some s' else f.1 ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩, by
        have hs'_p := (Finset.mem_filter.mp hs').2
        refine ⟨⟨Finset.mem_insert_of_mem hS.1, by
          have : RWord.nil ≠ u := hu0.symm
          simp only [this, ↓reduceDIte]; exact f.2.1.2⟩, fun w hw0 hsome => ?_, fun w s hfw c' hnb => ?_⟩
        · by_cases hwu : w.1 = u
          · have hwu' : w.1.parent = u.parent := congrArg RWord.parent hwu
            refine ⟨hwu'.symm ▸ Finset.mem_insert_of_mem hup, ?_⟩
            have hpne : u.parent ≠ u := fun h => by
              have := congrArg (fun z : RWord spec.Col => z.1.length) h
              rw [RWord.parent_length] at this; have := List.length_pos_of_ne_nil (fun h' => hu0 (Subtype.ext h')); omega
            simp only [hwu', hpne, ↓reduceDIte, hfp, Option.isSome_some]
          · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
            simp only [hwu, ↓reduceDIte] at hsome
            obtain ⟨hpS, hps⟩ := f.2.2.1 ⟨w.1, hwS⟩ hw0 hsome
            have hpne : w.1.parent ≠ u := fun h => hu_not (h ▸ hpS)
            exact ⟨Finset.mem_insert_of_mem hpS, by simp only [hpne, ↓reduceDIte]; exact hps⟩
        · by_cases hwu : w.1 = u
          · simp only [hwu, ↓reduceDIte, Option.some.injEq] at hfw; subst hfw
            have hnb' : u.neighbor c' ∈ insert u S := by simpa [hwu] using hnb
            have hnbS : u.neighbor c' ∈ S := (Finset.mem_insert.mp hnb').resolve_left (RWord.neighbor_ne_self u c')
            have hc'c : c' = c := hnb_only c' hnbS
            subst hc'c
            simp only [hs'_p.2]
            refine ⟨sPar, ?_, rfl, ?_⟩
            · have hpeq : w.1.neighbor c = u.parent := by rw [hwu]; exact hnb_u.1
              simp only [hpeq, show u.parent ≠ u from fun h => hu_not (h ▸ hup), ↓reduceDIte, hfp]
            · rw [hs'_p.1]; exact hsc
          · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
            simp only [hwu, ↓reduceDIte] at hfw
            by_cases hnbu : w.1.neighbor c' = u
            · -- `w` is `u.parent` and `c' = c`!
              have hne_u : u.neighbor c' = w.1 := by
                have h := congrArg (fun z : RWord spec.Col => z.neighbor c') hnbu
                simpa [RWord.neighbor_invol] using h.symm
              have hc'c : c' = c := hnb_only c' (hne_u.symm ▸ hwS)
              subst hc'c
              have hwp : w.1 = u.parent := hne_u.symm.trans hnb_u.1
              have hss : s = sPar := by
                have h1 : f.1 ⟨u.parent, hup⟩ = some s := by convert hfw using 2; exact Subtype.ext hwp.symm
                rw [hfp] at h1; exact (Option.some.inj h1).symm
              subst s
              simp only [hsc]
              refine ⟨s', ?_, hs'_p.1, hs'_p.2⟩
              simp only [hnbu, ↓reduceDIte]
            · have hnbS : w.1.neighbor c' ∈ S := (Finset.mem_insert.mp hnb).resolve_left hnbu
              have hcompat := f.2.2.2 ⟨w.1, hwS⟩ s hfw c' hnbS
              cases hs2 : s.1.2 c' with
              | inl u0 =>
                cases u0; rw [hs2] at hcompat
                simp only [hnbu, ↓reduceDIte]; exact hcompat
              | inr te =>
                rw [hs2] at hcompat
                rcases hcompat with ⟨s2, hs2eq, h1, h2⟩
                exact ⟨s2, by simp only [hnbu, ↓reduceDIte]; exact hs2eq, h1, h2⟩⟩
    have hmass_ext : ∀ (s' : {s // s ∈ B.stars}) (hs' : s' ∈ Cand),
        B.bareMass (mkExt s' hs') =
          B.bareMass f * (B.wStar s'.1 / slotMass spec B.stars B.wStar t_u c sPar.1.1 e_u) := by
      intro s' hs'
      have hs'_p := (Finset.mem_filter.mp hs').2
      have hact_eq : B.activeSet (mkExt s' hs') = insert u (B.activeSet f) := by
        ext w; simp only [mem_activeSet, Finset.mem_insert]
        constructor
        · rintro ⟨hw, hsome⟩
          rcases hw with rfl | hwS
          · exact Or.inl rfl
          · by_cases hwu : w = u
            · exact Or.inl hwu
            · simp only [mkExt, hwu, ↓reduceDIte] at hsome
              exact Or.inr ⟨hwS, hsome⟩
        · rintro (rfl | ⟨hwS, hsome⟩)
          · exact ⟨Or.inl rfl, by simp [mkExt]⟩
          · have hwu : w ≠ u := fun h => hu_not (h ▸ hwS)
            exact ⟨Or.inr hwS, by simp only [mkExt, hwu, ↓reduceDIte]; exact hsome⟩
      have hu_notA : u ∉ B.activeSet f := fun h => hu_not (B.activeSet_subset f h)
      have hstar_u : B.starOf (mkExt s' hs') u (hact_eq.symm ▸ Finset.mem_insert_self u _) = s' := by
        have h := B.starOf_spec (mkExt s' hs') (hact_eq.symm ▸ Finset.mem_insert_self u _)
        simp only [mkExt, ↓reduceDIte, Option.some.injEq] at h
        exact h.symm
      have hstar_old : ∀ w (hw : w ∈ B.activeSet f),
          B.starOf (mkExt s' hs') w (hact_eq.symm ▸ Finset.mem_insert_of_mem hw) = B.starOf f w hw := by
        intro w hw
        have hwu : w ≠ u := fun h => hu_notA (h ▸ hw)
        have h := B.starOf_spec (mkExt s' hs') (hact_eq.symm ▸ Finset.mem_insert_of_mem hw)
        simp only [mkExt, hwu, ↓reduceDIte] at h
        rw [B.starOf_spec f hw] at h
        exact (Option.some.inj h).symm
      have hnum : (∏ w ∈ (B.activeSet (mkExt s' hs')).attach, B.wStar (B.starOf (mkExt s' hs') w.1 w.2).1) =
          B.wStar s'.1 * (∏ w ∈ (B.activeSet f).attach, B.wStar (B.starOf f w.1 w.2).1) := by
        have h1 : (∏ w ∈ (B.activeSet (mkExt s' hs')).attach, B.wStar (B.starOf (mkExt s' hs') w.1 w.2).1) =
            ∏ w ∈ insert u (B.activeSet f),
              if hw : w ∈ insert u (B.activeSet f) then B.wStar (B.starOf (mkExt s' hs') w (hact_eq.symm ▸ hw)).1 else 1 := by
          rw [← Finset.prod_attach (insert u (B.activeSet f))]
          refine Finset.prod_bij (fun w _ => ⟨w.1, hact_eq ▸ w.2⟩) (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(insert u (B.activeSet f)) => z.1) h))
            (fun w _ => ⟨⟨w.1, hact_eq.symm ▸ w.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun w _ => by have hw : w.1 ∈ insert u (B.activeSet f) := hact_eq ▸ w.2; simp [hw])
        rw [h1, Finset.prod_insert hu_notA]
        simp only [Finset.mem_insert_self, ↓reduceDIte, hstar_u]
        congr 1
        rw [← Finset.prod_attach (B.activeSet f)]
        refine Finset.prod_congr rfl fun w _ => ?_
        simp only [Finset.mem_insert_of_mem w.2, ↓reduceDIte, hstar_old w.1 w.2]
      have hden : (∏ w ∈ (B.activeSet (mkExt s' hs')).erase RWord.nil, B.edgeMassOf (mkExt s' hs') w) =
          slotMass spec B.stars B.wStar t_u c sPar.1.1 e_u *
            (∏ w ∈ (B.activeSet f).erase RWord.nil, B.edgeMassOf f w) := by
        have herase : (B.activeSet (mkExt s' hs')).erase RWord.nil =
            insert u ((B.activeSet f).erase RWord.nil) := by
          rw [hact_eq, Finset.erase_insert_of_ne hu0]
        have hu_notE : u ∉ (B.activeSet f).erase RWord.nil := fun h => hu_notA (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert hu_notE]
        congr 1
        · unfold edgeMassOf
          have huA' : u ∈ B.activeSet (mkExt s' hs') := hact_eq.symm ▸ Finset.mem_insert_self u _
          simp only [huA', hu0, ↓reduceDIte, hstar_u]
          change (match s'.1.2 c with | Sum.inl () => (1 : ℚ) | Sum.inr (tPar, e) => slotMass spec B.stars B.wStar s'.1.1 c tPar e) = _
          rw [hs'_p.2, hs'_p.1]
        · refine Finset.prod_congr rfl fun w hw => ?_
          have hwA : w ∈ B.activeSet f := Finset.mem_of_mem_erase hw
          have hw0 : w ≠ RWord.nil := Finset.ne_of_mem_erase hw
          have hwA' : w ∈ B.activeSet (mkExt s' hs') := hact_eq.symm ▸ Finset.mem_insert_of_mem hwA
          unfold edgeMassOf
          simp only [hwA, hwA', hw0, ↓reduceDIte, hstar_old w hwA]
      unfold bareMass
      rw [hnum, hden, div_mul_div_comm, mul_comm (B.wStar s'.1),
        mul_comm (slotMass spec B.stars B.wStar t_u c sPar.1.1 e_u)]
    -- Biject filtered `f'` with `Cand`:
    have hsum_bij : (∑ f' ∈ Finset.univ.filter (fun f' : B.BareAssign (insert u S) =>
          B.restrictBare hS hsub_ins f' = f), B.bareMass f') =
        ∑ s' ∈ Cand.attach, B.bareMass (mkExt s'.1 s'.2) := by
      symm
      refine Finset.sum_bij (fun s' _ => mkExt s'.1 s'.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s' _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext; funext w
        have hwu : w.1 ≠ u := fun h => hu_not (h ▸ w.2)
        simp [restrictBare, mkExt, hwu]
      · intro s₁ _ s₂ _ hEq
        have h := congrFun (congrArg Subtype.val hEq) ⟨u, Finset.mem_insert_self u S⟩
        simp only [mkExt, ↓reduceDIte, Option.some.injEq] at h
        exact Subtype.ext h
      · intro f' hf'
        have hres : B.restrictBare hS hsub_ins f' = f := (Finset.mem_filter.mp hf').2
        have hfp' : f'.1 ⟨u.parent, Finset.mem_insert_of_mem hup⟩ = some sPar := by
          have := congrFun (congrArg Subtype.val hres) ⟨u.parent, hup⟩
          exact this.trans hfp
        have hcompat := f'.2.2.2 ⟨u.parent, Finset.mem_insert_of_mem hup⟩ sPar hfp' c
          (hnb_u.2.symm ▸ Finset.mem_insert_self u S)
        rw [hsc] at hcompat
        rcases hcompat with ⟨s', hs'eq, h1, h2⟩
        have hs'u : f'.1 ⟨u, Finset.mem_insert_self u S⟩ = some s' := by
          convert hs'eq using 2; exact Subtype.ext hnb_u.2.symm
        have hs'C : s' ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        refine ⟨⟨s', hs'C⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext; funext w
        by_cases hwu : w.1 = u
        · simp only [mkExt, hwu, ↓reduceDIte]
          have : w = ⟨u, Finset.mem_insert_self u S⟩ := Subtype.ext hwu
          rw [this, hs'u]
        · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
          simp only [mkExt, hwu, ↓reduceDIte]
          have := congrFun (congrArg Subtype.val hres) ⟨w.1, hwS⟩
          exact this.symm
    rw [hsum_bij]
    simp_rw [hmass_ext, ← Finset.mul_sum, ← Finset.sum_div]
    have hsum_cand : (∑ s' ∈ Cand.attach, B.wStar s'.1.1) =
        slotMass spec B.stars B.wStar t_u c sPar.1.1 e_u := by
      unfold slotMass
      refine Finset.sum_bij (fun s' _ => s'.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s' _; exact Finset.mem_filter.mpr ⟨s'.1.2, (Finset.mem_filter.mp s'.2).2⟩
      · intro s₁ _ s₂ _ h; exact Subtype.ext (Subtype.ext h)
      · intro s hs
        have hsf := Finset.mem_filter.mp hs
        exact ⟨⟨⟨s, hsf.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hpos : 0 < slotMass spec B.stars B.wStar t_u c sPar.1.1 e_u := by
      rw [B.balanced]; exact B.slotMass_pos_of_mem sPar.2 hsc
    rw [hsum_cand, div_self hpos.ne', mul_one]
  · -- Absent case: `u` MUST be assigned `none`!
    let extNone : B.BareAssign (insert u S) :=
      ⟨fun w => if h : w.1 = u then none else f.1 ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩, by
        refine ⟨⟨Finset.mem_insert_of_mem hS.1, by simp [hu0.symm, f.2.1.2]⟩, fun w hw0 hsome => ?_, fun w s hfw c' hnb => ?_⟩
        · by_cases hwu : w.1 = u
          · simp [hwu] at hsome
          · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
            simp only [hwu, ↓reduceDIte] at hsome
            obtain ⟨hpS, hps⟩ := f.2.2.1 ⟨w.1, hwS⟩ hw0 hsome
            exact ⟨Finset.mem_insert_of_mem hpS, by simp [show w.1.parent ≠ u from fun h => hu_not (h ▸ hpS), hps]⟩
        · by_cases hwu : w.1 = u
          · simp [hwu] at hfw
          · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
            simp only [hwu, ↓reduceDIte] at hfw
            by_cases hnbu : w.1.neighbor c' = u
            · have hne_u : u.neighbor c' = w.1 := by
                have h := congrArg (fun z : RWord spec.Col => z.neighbor c') hnbu
                simpa [RWord.neighbor_invol] using h.symm
              have hc'c : c' = c := hnb_only c' (hne_u.symm ▸ hwS)
              subst hc'c
              have hwp : w.1 = u.parent := hne_u.symm.trans hnb_u.1
              have hfp' : f.1 ⟨u.parent, hup⟩ = some s := by convert hfw using 2; exact Subtype.ext hwp.symm
              cases hsc : s.1.2 c with
              | inl u0 => cases u0; simp [hnbu]
              | inr te => exact (hact ⟨s, te.1, te.2, hfp', hsc⟩).elim
            · have hnbS : w.1.neighbor c' ∈ S := (Finset.mem_insert.mp hnb).resolve_left hnbu
              have hcompat := f.2.2.2 ⟨w.1, hwS⟩ s hfw c' hnbS
              cases hs2 : s.1.2 c' with
              | inl u0 => cases u0; rw [hs2] at hcompat; simp [hnbu, hcompat]
              | inr te =>
                rw [hs2] at hcompat; rcases hcompat with ⟨s2, hs2eq, h1, h2⟩
                exact ⟨s2, by simp [hnbu, hs2eq], h1, h2⟩⟩
    have hsing : Finset.univ.filter (fun f' : B.BareAssign (insert u S) =>
        B.restrictBare hS hsub_ins f' = f) = {extNone} := by
      ext f'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hres
        have hfu_none : f'.1 ⟨u, Finset.mem_insert_self u S⟩ = none := by
          cases hfu : f'.1 ⟨u, Finset.mem_insert_self u S⟩ with
          | none => rfl
          | some s' =>
            obtain ⟨hp', hpsome⟩ := f'.2.2.1 ⟨u, Finset.mem_insert_self u S⟩ hu0 (by simp [hfu])
            obtain ⟨sPar, hsPar⟩ := Option.isSome_iff_exists.mp hpsome
            have hfp' : f.1 ⟨u.parent, hup⟩ = some sPar := by
              have := congrFun (congrArg Subtype.val hres) ⟨u.parent, hup⟩
              exact this.symm.trans hsPar
            have hcompat := f'.2.2.2 ⟨u.parent, Finset.mem_insert_of_mem hup⟩ sPar hsPar c
              (hnb_u.2.symm ▸ Finset.mem_insert_self u S)
            cases hsc : sPar.1.2 c with
            | inl u0 =>
              cases u0; rw [hsc] at hcompat
              have : f'.1 ⟨u, Finset.mem_insert_self u S⟩ = none := by convert hcompat using 2; exact Subtype.ext hnb_u.2.symm
              rw [hfu] at this; cases this
            | inr te => exact (hact ⟨sPar, te.1, te.2, hfp', hsc⟩).elim
        apply Subtype.ext; funext w
        by_cases hwu : w.1 = u
        · have : w = ⟨u, Finset.mem_insert_self u S⟩ := Subtype.ext hwu
          rw [this, hfu_none]; simp [extNone]
        · have hwS : w.1 ∈ S := (Finset.mem_insert.mp w.2).resolve_left hwu
          simp only [extNone, hwu, ↓reduceDIte]
          exact congrFun (congrArg Subtype.val hres) ⟨w.1, hwS⟩
      · rintro rfl
        apply Subtype.ext; funext w
        have hwu : w.1 ≠ u := fun h => hu_not (h ▸ w.2)
        simp [restrictBare, extNone, hwu]
    rw [hsing, Finset.sum_singleton]
    have hact_eq : B.activeSet extNone = B.activeSet f := by
      ext w; simp only [mem_activeSet]
      constructor
      · rintro ⟨hw, hsome⟩
        by_cases hwu : w = u
        · simp [extNone, hwu] at hsome
        · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwu
          simp only [extNone, hwu, ↓reduceDIte] at hsome; exact ⟨hwS, hsome⟩
      · rintro ⟨hwS, hsome⟩
        have hwu : w ≠ u := fun h => hu_not (h ▸ hwS)
        exact ⟨Finset.mem_insert_of_mem hwS, by simp [extNone, hwu, hsome]⟩
    have hstar_old : ∀ w (hw : w ∈ B.activeSet f),
        B.starOf extNone w (hact_eq.symm ▸ hw) = B.starOf f w hw := by
      intro w hw
      have hwu : w ≠ u := fun h => hu_not (h ▸ B.activeSet_subset f hw)
      have h := B.starOf_spec extNone (hact_eq.symm ▸ hw)
      simp only [extNone, hwu, ↓reduceDIte] at h
      rw [B.starOf_spec f hw] at h
      exact (Option.some.inj h).symm
    unfold bareMass
    congr 1
    · refine Finset.prod_bij (fun w _ => ⟨w.1, hact_eq ▸ w.2⟩) (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(B.activeSet f) => z.1) h))
        (fun w _ => ⟨⟨w.1, hact_eq.symm ▸ w.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun w _ => by dsimp only; rw [← hstar_old w.1 (hact_eq ▸ w.2)])
    · rw [hact_eq]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwA : w ∈ B.activeSet f := Finset.mem_of_mem_erase hw
      have hw0 : w ≠ RWord.nil := Finset.ne_of_mem_erase hw
      unfold edgeMassOf
      simp only [hwA, hact_eq.symm ▸ hwA, hw0, ↓reduceDIte, hstar_old w hwA]

/-- Reroot a bare assignment across `c` on a `step c`-invariant finite set `S` whenever `single c`
is active! -/
def stepBare {S : Finset (RWord spec.Col)} (c : spec.Col) (hSinv : S.image (RWord.step c) = S)
    (f : B.BareAssign S) (hact : RWord.single c ∈ B.activeSet f) : B.BareAssign S :=
  have hstep_mem : ∀ w ∈ S, w.step c ∈ S := fun w hw => hSinv ▸ Finset.mem_image_of_mem _ hw
  ⟨fun w => f.1 ⟨w.1.step c, hstep_mem w.1 w.2⟩, by
    have hscS : RWord.single c ∈ S := B.activeSet_subset f hact
    have hnilS : RWord.nil ∈ S := by
      have := hstep_mem (RWord.single c) hscS; rwa [RWord.step_single_self] at this
    refine ⟨⟨hnilS, by simpa [RWord.step_nil] using (B.mem_activeSet.mp hact).2⟩,
      fun w hw0 hsome => ?_, fun w s hfw c' hnb => ?_⟩
    · by_cases hsc : w.1 = RWord.single c
      · have hp : w.1.parent = RWord.nil := by rw [hsc]; exact Subtype.ext (by simp [RWord.parent, RWord.single, RWord.nil])
        refine ⟨hp.symm ▸ hnilS, ?_⟩
        simpa [hp, RWord.step_nil] using (B.mem_activeSet.mp hact).2
      · have hw_step0 : w.1.step c ≠ RWord.nil := fun h => hsc (by have := congrArg (RWord.step c) h; simpa using this)
        obtain ⟨hpS, hpsome⟩ := f.2.2.1 ⟨w.1.step c, hstep_mem w.1 w.2⟩ hw_step0 hsome
        have hp_eq : (w.1.step c).parent.step c = w.1.parent := by
          have := step_parent_eq_of_ne c hw0 hsc
          have := congrArg (RWord.step c) this; simpa using this.symm
        refine ⟨hp_eq ▸ hstep_mem _ hpS, ?_⟩
        have hstep_p : w.1.parent.step c = (w.1.step c).parent := step_parent_eq_of_ne c hw0 hsc
        simpa [hstep_p] using hpsome
    · have hnb' : (w.1.step c).neighbor c' ∈ S := by
        rw [← RWord.step_neighbor_comm]; exact hstep_mem _ hnb
      have hcompat := f.2.2.2 ⟨w.1.step c, hstep_mem w.1 w.2⟩ s hfw c' hnb'
      cases hs2 : s.1.2 c' with
      | inl u0 =>
        cases u0; rw [hs2] at hcompat
        simpa [RWord.step_neighbor_comm] using hcompat
      | inr te =>
        rw [hs2] at hcompat
        rcases hcompat with ⟨s', hs', h1, h2⟩
        exact ⟨s', by simpa [RWord.step_neighbor_comm] using hs', h1, h2⟩⟩

theorem activeSet_stepBare {S : Finset (RWord spec.Col)} (c : spec.Col)
    (hSinv : S.image (RWord.step c) = S) (f : B.BareAssign S) (hact : RWord.single c ∈ B.activeSet f) :
    B.activeSet (B.stepBare c hSinv f hact) = (B.activeSet f).image (RWord.step c) := by
  ext w; simp only [mem_activeSet, Finset.mem_image]
  constructor
  · rintro ⟨hwS, hsome⟩
    have hw'S : w.step c ∈ S := hSinv ▸ Finset.mem_image_of_mem _ hwS
    exact ⟨w.step c, ⟨hw'S, hsome⟩, RWord.step_invol c w⟩
  · rintro ⟨u, ⟨huS, hsome⟩, rfl⟩
    refine ⟨hSinv ▸ Finset.mem_image_of_mem _ huS, ?_⟩
    simpa [stepBare] using hsome

theorem bareMass_stepBare {S : Finset (RWord spec.Col)} (c : spec.Col)
    (hSinv : S.image (RWord.step c) = S) (f : B.BareAssign S) (hact : RWord.single c ∈ B.activeSet f) :
    B.bareMass (B.stepBare c hSinv f hact) = B.bareMass f := by
  let fc := B.stepBare c hSinv f hact
  have hact_c : B.activeSet fc = (B.activeSet f).image (RWord.step c) := B.activeSet_stepBare c hSinv f hact
  have hstar_c : ∀ w (hw : w ∈ B.activeSet fc),
      B.starOf fc w hw = B.starOf f (w.step c) (by
        rw [hact_c, Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩; simpa using hu) := by
    intro w hw
    have h1 := B.starOf_spec fc hw
    have h2 := B.starOf_spec f (show w.step c ∈ B.activeSet f by
      rw [hact_c, Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩; simpa using hu)
    change f.1 ⟨w.step c, _⟩ = some (B.starOf fc w hw) at h1
    rw [h2] at h1; exact (Option.some.inj h1).symm
  unfold bareMass
  congr 1
  · refine Finset.prod_bij (fun w _ => ⟨w.1.step c, by
        have hw : w.1 ∈ (B.activeSet f).image (RWord.step c) := hact_c ▸ w.2
        rw [Finset.mem_image] at hw
        rcases hw with ⟨u, hu, hwu⟩; rw [← hwu, RWord.step_invol]; exact hu⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun w₁ _ w₂ _ h => Subtype.ext (RWord.step_injective c (congrArg Subtype.val h)))
      (fun u _ => ⟨⟨u.1.step c, hact_c ▸ Finset.mem_image_of_mem _ u.2⟩, Finset.mem_attach _ _,
        Subtype.ext (RWord.step_invol c u.1)⟩)
      (fun w _ => by dsimp only; rw [hstar_c w.1 w.2])
  · -- Denominator bijection: `single c ↦ single c`, and every other `w ↦ w.step c`!
    let φ : RWord spec.Col → RWord spec.Col := fun w => if w = RWord.single c then RWord.single c else w.step c
    have hnilA : RWord.nil ∈ B.activeSet f := B.mem_activeSet.mpr f.2.1
    have hscA' : RWord.single c ∈ B.activeSet fc := by
      rw [hact_c]; exact Finset.mem_image.mpr ⟨RWord.nil, hnilA, RWord.step_nil c⟩
    have hsc_ne : RWord.single c ≠ (RWord.nil : RWord spec.Col) := by
      intro h; have := congrArg (fun u : RWord spec.Col => u.1.length) h; simp [RWord.single, RWord.nil] at this
    refine Finset.prod_bij (fun w _ => φ w) ?_ ?_ ?_ ?_
    · intro w hw
      have hw0 : w ≠ RWord.nil := Finset.ne_of_mem_erase hw
      have hwA : w ∈ B.activeSet fc := Finset.mem_of_mem_erase hw
      by_cases hsc : w = RWord.single c
      · simp only [φ, hsc, ↓reduceIte]; exact Finset.mem_erase.mpr ⟨hsc_ne, hact⟩
      · simp only [φ, hsc, ↓reduceIte]
        have hw'0 : w.step c ≠ RWord.nil := fun h => hsc (by have := congrArg (RWord.step c) h; simpa using this)
        refine Finset.mem_erase.mpr ⟨hw'0, ?_⟩
        rw [hact_c, Finset.mem_image] at hwA; rcases hwA with ⟨u, hu, rfl⟩; simpa using hu
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h10 : w₁ ≠ RWord.nil := Finset.ne_of_mem_erase hw₁
      have h20 : w₂ ≠ RWord.nil := Finset.ne_of_mem_erase hw₂
      by_cases h1 : w₁ = RWord.single c <;> by_cases h2 : w₂ = RWord.single c <;>
        simp only [φ, h1, h2, ↓reduceIte] at hEq
      · exact h1.trans h2.symm
      · have := congrArg (RWord.step c) hEq; simp at this; exact (h20 this.symm).elim
      · have := congrArg (RWord.step c) hEq; simp at this; exact (h10 this).elim
      · exact RWord.step_injective c hEq
    · intro u hu
      have hu0 : u ≠ RWord.nil := Finset.ne_of_mem_erase hu
      have huA : u ∈ B.activeSet f := Finset.mem_of_mem_erase hu
      by_cases hsc : u = RWord.single c
      · refine ⟨RWord.single c, Finset.mem_erase.mpr ⟨hsc_ne, hscA'⟩, by simp [φ, hsc]⟩
      · have hu'0 : u.step c ≠ RWord.nil := fun h => hsc (by have := congrArg (RWord.step c) h; simpa using this)
        have hu'sc : u.step c ≠ RWord.single c := fun h => hu0 (by have := congrArg (RWord.step c) h; simpa using this)
        refine ⟨u.step c, Finset.mem_erase.mpr ⟨hu'0, hact_c ▸ Finset.mem_image_of_mem _ huA⟩, ?_⟩
        simp [φ, hu'sc]
    · intro w hw
      have hw0 : w ≠ RWord.nil := Finset.ne_of_mem_erase hw
      have hwA : w ∈ B.activeSet fc := Finset.mem_of_mem_erase hw
      by_cases hsc : w = RWord.single c
      · subst hsc
        simp only [φ, ↓reduceIte]
        have hlc : lastColor (RWord.single c) hsc_ne = c := rfl
        have hstar0 : B.starOf fc (RWord.single c) hwA = B.starOf f RWord.nil hnilA := by
          have := hstar_c (RWord.single c) hwA
          simpa [RWord.step_single_self] using this
        have hcompat := f.2.2.2 ⟨RWord.nil, B.activeSet_subset f hnilA⟩ (B.starOf f RWord.nil hnilA)
          (B.starOf_spec f hnilA) c (by rw [RWord.neighbor_nil]; exact B.activeSet_subset f hact)
        cases hs0 : (B.starOf f RWord.nil hnilA).1.2 c with
        | inl u0 =>
          cases u0; rw [hs0] at hcompat
          have h1 := B.starOf_spec f hact
          have h2 : f.1 ⟨RWord.single c, B.activeSet_subset f hact⟩ = none := by
            convert hcompat using 2; exact Subtype.ext (RWord.neighbor_nil c).symm
          rw [h1] at h2; cases h2
        | inr te =>
          rw [hs0] at hcompat
          rcases hcompat with ⟨s', hs', ht', hs'c⟩
          have hs'_eq : s' = B.starOf f (RWord.single c) hact := by
            have h1 := B.starOf_spec f hact
            have h2 : f.1 ⟨RWord.single c, B.activeSet_subset f hact⟩ = some s' := by
              convert hs' using 2; exact Subtype.ext (RWord.neighbor_nil c).symm
            rw [h1] at h2; exact (Option.some.inj h2).symm
          subst s'
          change B.edgeMassOf fc (RWord.single c) = B.edgeMassOf f (RWord.single c)
          unfold edgeMassOf
          simp only [hwA, hact, hsc_ne, ↓reduceDIte, hlc, hstar0, hs0, hs'c, ht']
          exact B.balanced _ _ _ _
      · simp only [φ, hsc, ↓reduceIte]
        have hw'0 : w.step c ≠ RWord.nil := fun h => hsc (by have := congrArg (RWord.step c) h; simpa using this)
        have hw'A : w.step c ∈ B.activeSet f := by
          rw [hact_c, Finset.mem_image] at hwA; rcases hwA with ⟨u, hu, rfl⟩; simpa using hu
        have hlc_eq : lastColor (w.step c) hw'0 = lastColor w hw0 := by
          have hnb := (neighbor_getLast_eq_parent (lastColor_spec w hw0)).1
          have hnb' : (w.step c).neighbor (lastColor w hw0) = (w.step c).parent := by
            rw [← RWord.step_neighbor_comm, hnb, step_parent_eq_of_ne c hw0 hsc]
          exact Option.some.inj ((lastColor_spec (w.step c) hw'0).symm.trans (getLast_of_neighbor_parent hw'0 hnb'))
        change B.edgeMassOf fc w = B.edgeMassOf f (w.step c)
        unfold edgeMassOf
        simp only [hwA, hw'A, hw0, hw'0, ↓reduceDIte, hstar_c w hwA, hlc_eq]


end BalancedStars
end TreeMarkov
end Paper3
