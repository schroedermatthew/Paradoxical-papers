import Paper3.HalfTrees

/-!
# Paper 3, Appendix A.3: Gluing two half-trees across a distinguished edge

Defines `glueRaw` and `glue` joining Player 0's and Player 1's halves across an edge kind `κ`,
and proves validity (`isBareValid_glueRaw`), root activity (`glue_active_col`), and continuity
(`continuous_glue`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

section HalfProps

variable {d : ℕ} (spec : TreeSpec d) [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E]

/-! ### Gluing two half-trees across a distinguished edge `κ` -/

/-- Glue Player 0's half `a` and Player 1's half `b` across edge kind `κ` into a `BareRaw spec`. -/
def glueRaw {s : Bool} (κ : EdgeKind spec s) (a b : ℕ → Move spec) : BareRaw spec :=
  fun w =>
    if w.1.head? = some κ.col then
      let u := w.step κ.col
      match halfBuild spec κ.half1 b u with
      | none => (false, default, default, false)
      | some (st, e, bit) => (true, st.1, if u = RWord.nil then κ.mark else e, bit)
    else
      match halfBuild spec κ.half0 a w with
      | none => (false, default, default, false)
      | some (st, e, bit) => (true, st.1, e, bit)

omit [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] in
private theorem head_of_parent_of_head_ne {w : RWord spec.Col} {c : spec.Col}
    (hh : w.1.head? ≠ some c) : w.parent.1.head? ≠ some c := by
  cases hw : w.1 with
  | nil => simp [RWord.parent, hw]
  | cons a rest =>
    cases rest with
    | nil => simp [RWord.parent, hw]
    | cons b bs =>
      have ha : a ≠ c := fun h => hh (by simp [hw, h])
      simp [RWord.parent, hw, ha]

omit [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] in
private theorem head_of_neighbor_grow {w : RWord spec.Col} {c₀ c : spec.Col}
    (hwne : w ≠ RWord.nil) (hh : w.1.head? ≠ some c₀)
    (hgrow : (w.neighbor c).1.length = w.1.length + 1) :
    (w.neighbor c).1.head? ≠ some c₀ := by
  obtain ⟨hpar, hlast, _⟩ := spec.neighbor_grow_info w c hgrow
  cases hw : w.1 with
  | nil => exact (hwne (Subtype.ext hw)).elim
  | cons a rest =>
    have ha : a ≠ c₀ := fun h => hh (by simp [hw, h])
    have hnb : (w.neighbor c).1 = a :: (rest ++ [c]) := by
      have h1 : (w.neighbor c).1.dropLast = a :: rest := by
        have := congrArg Subtype.val hpar
        simpa [RWord.parent, hw] using this
      have hne_nb : (w.neighbor c).1 ≠ [] := fun h => by rw [h] at hgrow; simp at hgrow
      have h2 := List.dropLast_append_getLast hne_nb
      have hgl : (w.neighbor c).1.getLast hne_nb = c := by
        rw [List.getLast?_eq_some_getLast hne_nb] at hlast; exact Option.some.inj hlast
      rw [h1, hgl] at h2
      simpa using h2.symm
    simp [hnb, ha]

omit [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] in
theorem isBareValid_glueRaw {s : Bool} (κ : EdgeKind spec s) (a b : ℕ → Move spec) :
    spec.IsBareValid (spec.glueRaw κ a b) := by
  obtain ⟨st₀, bit₀, h0_eq, h0_mem, h0_vt, h0_col⟩ := spec.halfBuild_nil κ.half0 a
  obtain ⟨st₁, bit₁, h1_eq, h1_mem, h1_vt, h1_col⟩ := spec.halfBuild_nil κ.half1 b
  have hsingle_eq : spec.glueRaw κ a b (RWord.single κ.col) = (true, κ.tgt, κ.mark, bit₁) := by
    have hh : (RWord.single κ.col).1.head? = some κ.col := by simp [RWord.single]
    have hst : (RWord.single κ.col).step κ.col = RWord.nil := by
      apply Subtype.ext; simp [RWord.step, RWord.single, RWord.stepList, RWord.nil]
    simp only [glueRaw, hh, ↓reduceIte, hst, h1_eq, h1_vt]
    rfl
  have hnil_eq : spec.glueRaw κ a b RWord.nil = (true, κ.src, default, bit₀) := by
    have hh : (RWord.nil : RWord spec.Col).1.head? ≠ some κ.col := by simp [RWord.nil]
    simp only [glueRaw, hh, ↓reduceIte, h0_eq, h0_vt]
    rfl
  refine ⟨by simp [hnil_eq], by simp [hnil_eq], ?_, ?_, ?_⟩
  · intro w hw0 hpres
    by_cases hh : w.1.head? = some κ.col
    · by_cases h1 : w = RWord.single κ.col
      · subst h1
        have hpar : (RWord.single κ.col).parent = RWord.nil := Subtype.ext (by simp [RWord.parent, RWord.single, RWord.nil])
        rw [hpar, hnil_eq]
      · match hw : w.1 with
        | [] => exact (hw0 (Subtype.ext hw)).elim
        | [c] =>
          have hc : c = κ.col := Option.some.inj (by simpa [hw] using hh)
          exact (h1 (Subtype.ext (by simp [hw, hc, RWord.single]))).elim
        | c :: a :: rest =>
          have hc : c = κ.col := Option.some.inj (by simpa [hw] using hh)
          subst hc
          have hpar_hh : w.parent.1.head? = some κ.col := by simp [RWord.parent, hw]
          have hu_eq : (w.step κ.col).1 = a :: rest := by simp [RWord.step, hw, RWord.stepList]
          have hup_eq : (w.parent.step κ.col).1 = (a :: rest).dropLast := by
            simp [RWord.step, RWord.parent, hw, RWord.stepList]
          have hstep_par : w.parent.step κ.col = (w.step κ.col).parent :=
            Subtype.ext (by rw [hup_eq]; simp [RWord.parent, hu_eq])
          have hu_ne : w.step κ.col ≠ RWord.nil := fun h => by
            have := congrArg Subtype.val h; simp [hu_eq, RWord.nil] at this
          simp only [glueRaw, hh, hpar_hh, ↓reduceIte] at hpres ⊢
          cases hb : halfBuild spec κ.half1 b (w.step κ.col) with
          | none => simp [hb] at hpres
          | some p =>
            rcases p with ⟨st, e, bit⟩
            obtain ⟨_, _, sPar, ePar, bPar, _, hpar_b, _, _⟩ := spec.halfBuild_parent_compat κ.half1 b hu_ne hb
            rw [hstep_par, hpar_b]
    · have hpar_hh : w.parent.1.head? ≠ some κ.col := spec.head_of_parent_of_head_ne hh
      simp only [glueRaw, hh, hpar_hh, ↓reduceIte] at hpres ⊢
      cases ha : halfBuild spec κ.half0 a w with
      | none => simp [ha] at hpres
      | some p =>
        rcases p with ⟨st, e, bit⟩
        obtain ⟨_, _, sPar, ePar, bPar, _, hpar_a, _, _⟩ := spec.halfBuild_parent_compat κ.half0 a hw0 ha
        rw [hpar_a]
  · intro w hf
    by_cases hh : w.1.head? = some κ.col
    · simp only [glueRaw, hh, ↓reduceIte] at hf ⊢
      cases hb : halfBuild spec κ.half1 b (w.step κ.col) with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some p => simp [hb] at hf
    · simp only [glueRaw, hh, ↓reduceIte] at hf ⊢
      cases ha : halfBuild spec κ.half0 a w with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some p => simp [ha] at hf
  · intro w hpres
    by_cases hw0 : w = RWord.nil
    · subst hw0
      suffices spec.bareStarAt (spec.glueRaw κ a b) RWord.nil = st₀ by rw [this]; exact h0_mem
      refine Prod.ext (by simp [bareStarAt, hnil_eq, h0_vt, EdgeKind.half0]) (funext fun c => ?_)
      simp only [bareStarAt, RWord.neighbor_nil]
      have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
        unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
      rw [hew]
      by_cases hc : c = κ.col
      · subst hc; simp only [hsingle_eq, ↓reduceIte]; exact h0_col.symm
      · have hh : (RWord.single c).1.head? ≠ some κ.col := by simp [RWord.single, hc]
        have hgrow : ((RWord.nil : RWord spec.Col).neighbor c).1.length = (RWord.nil : RWord spec.Col).1.length + 1 := by
          rw [RWord.neighbor_nil]; simp [RWord.single, RWord.nil]
        have hhh : ((RWord.nil : RWord spec.Col).neighbor c).1.head? ≠ some κ.half0.col := by
          rw [RWord.neighbor_nil]; exact hh
        simp only [glueRaw, hh, ↓reduceIte]
        cases hs : st₀.2 c with
        | inl u =>
          have hch := spec.halfBuild_child_none κ.half0 a h0_eq hgrow hhh hs
          rw [RWord.neighbor_nil] at hch
          simp [hch]
        | inr te =>
          rcases te with ⟨t', e'⟩
          obtain ⟨st', bit', hst', hvt'⟩ := spec.halfBuild_child_some κ.half0 a h0_eq hgrow hhh hs
          rw [RWord.neighbor_nil] at hst'
          simp [hst', hvt']
    · by_cases hw1 : w = RWord.single κ.col
      · subst hw1
        suffices spec.bareStarAt (spec.glueRaw κ a b) (RWord.single κ.col) = st₁ by rw [this]; exact h1_mem
        refine Prod.ext (by simp [bareStarAt, hsingle_eq, h1_vt, EdgeKind.half1]) (funext fun c => ?_)
        simp only [bareStarAt]
        by_cases hc : c = κ.col
        · subst hc
          have hnb : (RWord.single κ.col).neighbor κ.col = RWord.nil := by
            apply Subtype.ext; simp [RWord.neighbor, RWord.neighborList, RWord.single, RWord.stepList, RWord.nil]
          have hew : (RWord.single κ.col).edgeWord κ.col = RWord.single κ.col := by
            unfold RWord.edgeWord; rw [hnb]; simp [RWord.single, RWord.nil]
          rw [hnb, hew]; simp only [hnil_eq, hsingle_eq, ↓reduceIte]; exact h1_col.symm
        · have hnb : ((RWord.single κ.col).neighbor c).1 = [κ.col, c] := by
            simp [RWord.neighbor, RWord.neighborList, RWord.single, RWord.stepList, hc]
          have hnb_hh : ((RWord.single κ.col).neighbor c).1.head? = some κ.col := by simp [hnb]
          have hstep_nb : ((RWord.single κ.col).neighbor c).step κ.col = RWord.single c := by
            apply Subtype.ext
            change RWord.stepList κ.col ((RWord.single κ.col).neighbor c).1 = [c]
            rw [hnb]; simp [RWord.stepList]
          have hew : (RWord.single κ.col).edgeWord c = (RWord.single κ.col).neighbor c := by
            unfold RWord.edgeWord
            have hlt : (RWord.single κ.col).1.length < ((RWord.single κ.col).neighbor c).1.length := by
              rw [hnb]; simp [RWord.single]
            simp [hlt]
          have hgrow : ((RWord.nil : RWord spec.Col).neighbor c).1.length = (RWord.nil : RWord spec.Col).1.length + 1 := by
            rw [RWord.neighbor_nil]; simp [RWord.single, RWord.nil]
          have hhh : ((RWord.nil : RWord spec.Col).neighbor c).1.head? ≠ some κ.half1.col := by
            rw [RWord.neighbor_nil]; simp [RWord.single, EdgeKind.half1, hc]
          have hne_nil : RWord.single c ≠ RWord.nil := fun h => by
            have := congrArg (fun u : RWord spec.Col => u.1.length) h; simp [RWord.single, RWord.nil] at this
          rw [hew]
          simp only [glueRaw, hnb_hh, ↓reduceIte, hstep_nb]
          cases hs : st₁.2 c with
          | inl u =>
            have hch := spec.halfBuild_child_none κ.half1 b h1_eq hgrow hhh hs
            rw [RWord.neighbor_nil] at hch
            simp [hch]
          | inr te =>
            rcases te with ⟨t', e'⟩
            obtain ⟨st', bit', hst', hvt'⟩ := spec.halfBuild_child_some κ.half1 b h1_eq hgrow hhh hs
            rw [RWord.neighbor_nil] at hst'
            simp [hst', hvt', hne_nil]
      · by_cases hh : w.1.head? = some κ.col
        · let u := w.step κ.col
          have hu_ne : u ≠ RWord.nil := fun h => hw1 (by
            have := congrArg (RWord.step κ.col) h
            rw [RWord.step_invol, RWord.step_nil] at this; exact this)
          have hu_hh : u.1.head? ≠ some κ.col := by
            cases hw : w.1 with
            | nil => exact (hw0 (Subtype.ext hw)).elim
            | cons a rest =>
              cases rest with
              | nil =>
                have ha : a = κ.col := Option.some.inj (by simpa [hw] using hh)
                exact (hw1 (Subtype.ext (by simp [hw, ha, RWord.single]))).elim
              | cons b bs =>
                have ha : a = κ.col := Option.some.inj (by simpa [hw] using hh)
                have hab : a ≠ b := (List.isChain_cons_cons.mp (hw ▸ w.2)).1
                have hu1 : u.1 = b :: bs := by simp [u, RWord.step, hw, ha, RWord.stepList]
                simp [hu1, ha ▸ Ne.symm hab]
          simp only [glueRaw, hh, ↓reduceIte] at hpres
          cases hb : halfBuild spec κ.half1 b u with
          | none =>
            change (match halfBuild spec κ.half1 b u with
              | none => (false, default, default, false)
              | some (st, e, bit) => (true, st.1, if u = RWord.nil then κ.mark else e, bit)).1 = true at hpres
            simp [hb] at hpres
          | some p =>
            rcases p with ⟨st, e, bit⟩
            have hst_mem := spec.halfBuild_mem_allowed κ.half1 b u.1.length u rfl st e bit hb
            suffices spec.bareStarAt (spec.glueRaw κ a b) w = st by rw [this]; exact hst_mem
            refine Prod.ext (by simp [bareStarAt, glueRaw, hh, u, hb]) (funext fun c => ?_)
            simp only [bareStarAt]
            have hlen_w : w.1.length = u.1.length + 1 := by
              cases hw : w.1 with
              | nil => exact (hw0 (Subtype.ext hw)).elim
              | cons a rest =>
                have ha : a = κ.col := Option.some.inj (by simpa [hw] using hh)
                have hu1 : u.1 = rest := by simp [u, RWord.step, hw, ha, RWord.stepList]
                rw [hu1]; simp
            have hnb_step : (w.neighbor c).step κ.col = u.neighbor c := RWord.step_neighbor_comm κ.col c w
            have hnb_hh : (w.neighbor c).1.head? = some κ.col := by
              cases hw : w.1 with
              | nil => exact (hw0 (Subtype.ext hw)).elim
              | cons a rest =>
                cases rest with
                | nil =>
                  have ha : a = κ.col := Option.some.inj (by simpa [hw] using hh)
                  exact (hw1 (Subtype.ext (by simp [hw, ha, RWord.single]))).elim
                | cons b bs =>
                  have ha : a = κ.col := Option.some.inj (by simpa [hw] using hh)
                  subst ha
                  rcases RWord.neighbor_length_cases w c with hgrow | ⟨hpar_eq, _⟩
                  · obtain ⟨hpar, _, _⟩ := spec.neighbor_grow_info w c hgrow
                    have h1 : (w.neighbor c).1.dropLast = κ.col :: b :: bs := by
                      have hval := congrArg Subtype.val hpar
                      simpa [RWord.parent, hw] using hval
                    cases hnb : (w.neighbor c).1 with
                    | nil => simp [hnb] at h1
                    | cons x xs =>
                      cases xs with
                      | nil => simp [hnb] at h1
                      | cons y ys => simp [hnb] at h1; simp [h1.1]
                  · rw [hpar_eq]; simp [RWord.parent, hw]
            rcases RWord.neighbor_length_cases u c with hgrow_u | ⟨hpar_u, hshr_u⟩
            · have hgrow_w : (w.neighbor c).1.length = w.1.length + 1 := by
                have h1 : (w.neighbor c).1.length = (u.neighbor c).1.length + 1 := by
                  cases hnb : (w.neighbor c).1 with
                  | nil => simp [hnb] at hnb_hh
                  | cons a rest =>
                    have ha : a = κ.col := Option.some.inj (by simpa [hnb] using hnb_hh)
                    have := congrArg Subtype.val hnb_step
                    simp [RWord.step, hnb, ha, RWord.stepList] at this
                    simp [← this]
                omega
              have hew : w.edgeWord c = w.neighbor c := by
                unfold RWord.edgeWord; simp [show w.1.length < (w.neighbor c).1.length by omega]
              have hnb_u_ne : u.neighbor c ≠ RWord.nil := fun h => by
                rw [h] at hgrow_u; simp [RWord.nil] at hgrow_u
              have hnb_u_hh : (u.neighbor c).1.head? ≠ some κ.half1.col :=
                spec.head_of_neighbor_grow hu_ne hu_hh hgrow_u
              rw [hew]
              simp only [glueRaw, hnb_hh, ↓reduceIte, hnb_step]
              cases hs : st.2 c with
              | inl _ =>
                have hch := spec.halfBuild_child_none κ.half1 b hb hgrow_u hnb_u_hh hs
                simp [hch]
              | inr te =>
                rcases te with ⟨t', e'⟩
                obtain ⟨st', bit', hst', hvt'⟩ := spec.halfBuild_child_some κ.half1 b hb hgrow_u hnb_u_hh hs
                simp [hst', hvt', hnb_u_ne]
            · have hshr_w : (w.neighbor c).1.length + 1 = w.1.length := by
                have h1 : (w.neighbor c).1.length = (u.neighbor c).1.length + 1 := by
                  cases hnb : (w.neighbor c).1 with
                  | nil => simp [hnb] at hnb_hh
                  | cons a rest =>
                    have ha : a = κ.col := Option.some.inj (by simpa [hnb] using hnb_hh)
                    have := congrArg Subtype.val hnb_step
                    simp [RWord.step, hnb, ha, RWord.stepList] at this
                    simp [← this]
                omega
              have hew : w.edgeWord c = w := by
                unfold RWord.edgeWord; rw [ite_eq_right (by omega)]
              obtain ⟨_, cIn, sPar, ePar, bPar, hlast_u, hpar_b, _, hst_cIn⟩ :=
                spec.halfBuild_parent_compat κ.half1 b hu_ne hb
              have hce : c = cIn := by
                by_contra hne_c
                have hu_ne1 : u.1 ≠ [] := fun h0 => hu_ne (Subtype.ext h0)
                have hweq := List.dropLast_append_getLast hu_ne1
                have hgl : u.1.getLast hu_ne1 = cIn := by
                  rw [List.getLast?_eq_some_getLast hu_ne1] at hlast_u; exact Option.some.inj hlast_u
                rw [hgl] at hweq
                have hrev : u.1.reverse = cIn :: u.1.dropLast.reverse := by
                  conv_lhs => rw [← hweq]; simp
                have hlen : (u.neighbor c).1.length = u.1.dropLast.length + 2 := by
                  simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hne_c]
                have hlenu : u.1.length = u.1.dropLast.length + 1 := by
                  conv_lhs => rw [← hweq]
                  rw [List.length_append, List.length_singleton]
                omega
              subst hce
              rw [hew]
              simp only [glueRaw, hnb_hh, hh, ↓reduceIte, hnb_step, hpar_u, hpar_b, u, hb, hu_ne,
                hst_cIn]
        · simp only [glueRaw, hh, ↓reduceIte] at hpres
          cases ha : halfBuild spec κ.half0 a w with
          | none => simp [ha] at hpres
          | some p =>
            rcases p with ⟨st, e, bit⟩
            have hst_mem := spec.halfBuild_mem_allowed κ.half0 a w.1.length w rfl st e bit ha
            suffices spec.bareStarAt (spec.glueRaw κ a b) w = st by rw [this]; exact hst_mem
            refine Prod.ext (by simp [bareStarAt, glueRaw, hh, ha]) (funext fun c => ?_)
            simp only [bareStarAt]
            rcases RWord.neighbor_length_cases w c with hgrow | ⟨hpar_eq, hshr⟩
            · have hnb_hh := spec.head_of_neighbor_grow hw0 hh hgrow
              have hew : w.edgeWord c = w.neighbor c := by
                unfold RWord.edgeWord; simp [show w.1.length < (w.neighbor c).1.length by omega]
              rw [hew]
              simp only [glueRaw, hnb_hh, ↓reduceIte]
              cases hs : st.2 c with
              | inl _ =>
                have hch := spec.halfBuild_child_none κ.half0 a ha hgrow hnb_hh hs
                simp [hch]
              | inr te =>
                rcases te with ⟨t', e'⟩
                obtain ⟨st', bit', hst', hvt'⟩ := spec.halfBuild_child_some κ.half0 a ha hgrow hnb_hh hs
                simp [hst', hvt']
            · have hpar_hh := spec.head_of_parent_of_head_ne hh
              have hew : w.edgeWord c = w := by
                unfold RWord.edgeWord; rw [ite_eq_right (by omega)]
              obtain ⟨_, cIn, sPar, ePar, bPar, hlast_w, hpar_a, _, hst_cIn⟩ :=
                spec.halfBuild_parent_compat κ.half0 a hw0 ha
              have hce : c = cIn := by
                by_contra hne_c
                have hw_ne1 : w.1 ≠ [] := fun h0 => hw0 (Subtype.ext h0)
                have hweq := List.dropLast_append_getLast hw_ne1
                have hgl : w.1.getLast hw_ne1 = cIn := by
                  rw [List.getLast?_eq_some_getLast hw_ne1] at hlast_w; exact Option.some.inj hlast_w
                rw [hgl] at hweq
                have hrev : w.1.reverse = cIn :: w.1.dropLast.reverse := by
                  conv_lhs => rw [← hweq]; simp
                have hlen : (w.neighbor c).1.length = w.1.dropLast.length + 2 := by
                  simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hne_c]
                have hlenw : w.1.length = w.1.dropLast.length + 1 := by
                  conv_lhs => rw [← hweq]
                  rw [List.length_append, List.length_singleton]
                omega
              subst hce
              rw [hew, hpar_eq]
              simp only [glueRaw, hpar_hh, hh, ↓reduceIte, hpar_a, ha, hst_cIn]

/-- Valid `BareTree spec` obtained by gluing Player 0's moves `a` and Player 1's moves `b`
across edge kind `κ`. -/
def glue {s : Bool} (κ : EdgeKind spec s) (a b : ℕ → Move spec) : BareTree spec :=
  ⟨spec.glueRaw κ a b, spec.isBareValid_glueRaw κ a b⟩

omit [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] in
theorem glue_active_col {s : Bool} (κ : EdgeKind spec s) (a b : ℕ → Move spec) :
    ((spec.glue κ a b).1 (RWord.single κ.col)).1 = true := by
  obtain ⟨st₁, bit₁, h1_eq, _, _, _⟩ := spec.halfBuild_nil κ.half1 b
  have hh : (RWord.single κ.col).1.head? = some κ.col := by simp [RWord.single]
  have hst : (RWord.single κ.col).step κ.col = RWord.nil := by
    apply Subtype.ext; simp [RWord.step, RWord.single, RWord.stepList, RWord.nil]
  change (spec.glueRaw κ a b (RWord.single κ.col)).1 = true
  simp [glueRaw, hh, hst, h1_eq]

omit [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] in
theorem continuous_glue [TopologicalSpace (Move spec)] [DiscreteTopology (Move spec)]
    {s : Bool} (κ : EdgeKind spec s) :
    Continuous (fun p : (ℕ → Move spec) × (ℕ → Move spec) => spec.glue κ p.1 p.2) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun w => ?_
  by_cases hh : w.1.head? = some κ.col
  · let u := w.step κ.col
    let proj : (ℕ → Move spec) × (ℕ → Move spec) → (Fin (u.1.length + 1) → Move spec) :=
      fun p j => p.2 j.1
    have hproj : Continuous proj :=
      continuous_pi fun j => (continuous_apply j.1).comp continuous_snd
    let f : (Fin (u.1.length + 1) → Move spec) → Bool × spec.VType × spec.E × Bool := fun pref =>
      match halfBuildPref spec κ.half1 u.1.length pref u rfl with
      | none => (false, default, default, false)
      | some (st, e, bit) => (true, st.1, if u = RWord.nil then κ.mark else e, bit)
    have hEq : (fun p : (ℕ → Move spec) × (ℕ → Move spec) => spec.glueRaw κ p.1 p.2 w) = f ∘ proj := by
      funext p; simp [glueRaw, hh, halfBuild, f, proj, u]
    change Continuous (fun p : (ℕ → Move spec) × (ℕ → Move spec) => spec.glueRaw κ p.1 p.2 w)
    rw [hEq]
    exact continuous_of_discreteTopology.comp hproj
  · let proj : (ℕ → Move spec) × (ℕ → Move spec) → (Fin (w.1.length + 1) → Move spec) :=
      fun p j => p.1 j.1
    have hproj : Continuous proj :=
      continuous_pi fun j => (continuous_apply j.1).comp continuous_fst
    let f : (Fin (w.1.length + 1) → Move spec) → Bool × spec.VType × spec.E × Bool := fun pref =>
      match halfBuildPref spec κ.half0 w.1.length pref w rfl with
      | none => (false, default, default, false)
      | some (st, e, bit) => (true, st.1, e, bit)
    have hEq : (fun p : (ℕ → Move spec) × (ℕ → Move spec) => spec.glueRaw κ p.1 p.2 w) = f ∘ proj := by
      funext p; simp [glueRaw, hh, halfBuild, f, proj]
    change Continuous (fun p : (ℕ → Move spec) × (ℕ → Move spec) => spec.glueRaw κ p.1 p.2 w)
    rw [hEq]
    exact continuous_of_discreteTopology.comp hproj


end HalfProps
end TreeSpec
end Paper3
