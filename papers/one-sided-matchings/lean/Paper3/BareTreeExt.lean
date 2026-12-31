import Paper3.BareTree

/-!
# Paper 3, §3.2 & Appendix A.1: Outward tree extension (`exists_bareTree_extending`)

Constructs bare marked trees extending any compatible partial assignment of stars
(`buildExtAux`, `exists_bareTree_extending`, `exists_bareTree_with_rootStar`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

/-! ### Extending any legal partial tree (or allowed star) to a full tree & proper distance coloring -/

/-- Recursive outward extension of an initial partial assignment `init : RWord spec.Col → Option (spec.StarData × spec.E)`. -/
def buildExtAux (spec : TreeSpec d) (init : RWord spec.Col → Option (spec.StarData × spec.E)) :
    (n : ℕ) → (w : RWord spec.Col) → w.1.length = n → Option (spec.StarData × spec.E)
  | 0, w, _ => init w
  | n + 1, w, hlen =>
    match init w with
    | some p => some p
    | none =>
      have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hlen]; simp
      match buildExtAux spec init n w.parent hparlen with
      | none => none
      | some (sPar, _) =>
        match w.1.getLast? with
        | none => none
        | some c =>
          match sPar.2 c with
          | Sum.inl () => none
          | Sum.inr (t', e) =>
            if hmem : sPar ∈ spec.allowedStar ∧ sPar.2 c = Sum.inr (t', e) then
              some (Classical.choose (spec.star_extend sPar hmem.1 c t' e hmem.2), e)
            else none

/-- **General finite-ball extension**: any locally consistent partial assignment `init` of
allowed stars and incoming edge marks (with `init nil = some (s₀, default)`) extends to a
valid `BareTree spec` with arbitrary free bits `b`. -/
theorem exists_bareTree_extending (init : RWord spec.Col → Option (spec.StarData × spec.E))
    (s₀ : spec.StarData) (hroot : init RWord.nil = some (s₀, default))
    (hmem_init : ∀ w st e, init w = some (st, e) → st ∈ spec.allowedStar)
    (hpar_init : ∀ w st e c, w ≠ RWord.nil → init w = some (st, e) → w.1.getLast? = some c →
      ∃ sPar ePar, init w.parent = some (sPar, ePar) ∧
        sPar.2 c = Sum.inr (st.1, e) ∧ st.2 c = Sum.inr (sPar.1, e))
    (b : RWord spec.Col → Bool) :
    ∃ x : BareTree spec,
      (∀ w st e, init w = some (st, e) →
        (x.1 w).1 = true ∧ spec.bareStarAt x.1 w = st ∧ (x.1 w).2.2.1 = e) ∧
      ∀ w, (x.1 w).1 = true → (x.1 w).2.2.2 = b w := by
  have hbuild_mem : ∀ (n : ℕ) (w : RWord spec.Col) (hl : w.1.length = n) (st : spec.StarData) (e : spec.E),
      buildExtAux spec init n w hl = some (st, e) → st ∈ spec.allowedStar := by
    intro n
    induction n with
    | zero =>
      intro w hl st e h
      simp only [buildExtAux] at h
      exact hmem_init w st e h
    | succ n ih =>
      intro w hl st e h
      simp only [buildExtAux] at h
      cases hinit : init w with
      | some p =>
        rw [hinit] at h
        simp only [Option.some.injEq] at h
        rw [h] at hinit
        exact hmem_init w st e hinit
      | none =>
        cases hpar : buildExtAux spec init n w.parent (by rw [RWord.parent_length, hl]; simp) with
        | none => simp [hinit, hpar] at h
        | some pPar =>
          cases hlast : w.1.getLast? with
          | none => simp [hinit, hpar, hlast] at h
          | some c =>
            cases hsPar : pPar.1.2 c with
            | inl u => cases u; simp [hinit, hpar, hlast, hsPar] at h
            | inr te =>
              have hsPar' : pPar.1.2 c = Sum.inr (te.1, te.2) := hsPar
              simp only [hinit, hpar, hlast, hsPar] at h
              by_cases hmem : pPar.1 ∈ spec.allowedStar
              · simp only [hmem, and_self, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                exact (Classical.choose_spec (spec.star_extend pPar.1 hmem c te.1 te.2 hsPar')).1
              · simp [hmem] at h
  let data (w : RWord spec.Col) : Option (spec.StarData × spec.E) :=
    buildExtAux spec init w.1.length w rfl
  have hdata_init : ∀ w p, init w = some p → data w = some p := by
    intro w p hp
    cases hl : w.1.length with
    | zero =>
      have : data w = buildExtAux spec init 0 w hl := by simp only [data]; congr
      rw [this]; simp [buildExtAux, hp]
    | succ n =>
      have : data w = buildExtAux spec init (n + 1) w hl := by simp only [data]; congr
      rw [this]; simp [buildExtAux, hp]
  have hdata_mem : ∀ w st e, data w = some (st, e) → st ∈ spec.allowedStar :=
    fun w st e h => hbuild_mem w.1.length w rfl st e h
  have hdata_step : ∀ (w : RWord spec.Col) (hw : w ≠ RWord.nil) (c : spec.Col),
      w.1.getLast? = some c →
      ∀ sPar ePar, data w.parent = some (sPar, ePar) →
      match sPar.2 c with
      | Sum.inl () => data w = none
      | Sum.inr (t', e) =>
        ∃ st, data w = some (st, e) ∧ st ∈ spec.allowedStar ∧ st.1 = t' ∧ st.2 c = Sum.inr (sPar.1, e) := by
    intro w hw c hlast sPar ePar hpar
    have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hw (Subtype.ext h))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hn]; simp
    have hpar_eq : buildExtAux spec init n w.parent hparlen = some (sPar, ePar) := by
      have hcast : data w.parent = buildExtAux spec init n w.parent hparlen := by
        simp only [data]; congr
      rw [← hcast]; exact hpar
    have hdata_w : data w = buildExtAux spec init (n + 1) w hn := by
      simp only [data]; congr
    cases hinit : init w with
    | some p =>
      obtain ⟨st, e⟩ := p
      obtain ⟨sPar0, ePar0, hp0, hsP0, hst0⟩ := hpar_init w st e c hw hinit hlast
      have hdp0 : data w.parent = some (sPar0, ePar0) := hdata_init w.parent _ hp0
      rw [hpar] at hdp0
      simp only [Option.some.injEq, Prod.mk.injEq] at hdp0
      rcases hdp0 with ⟨rfl, rfl⟩
      rw [hsP0]
      exact ⟨st, hdata_init w _ hinit, hmem_init w st e hinit, rfl, hst0⟩
    | none =>
      have hdata_eq : data w = match sPar.2 c with
          | Sum.inl () => none
          | Sum.inr (t', e) =>
            if hmem : sPar ∈ spec.allowedStar ∧ sPar.2 c = Sum.inr (t', e) then
              some (Classical.choose (spec.star_extend sPar hmem.1 c t' e hmem.2), e)
            else none := by
        rw [hdata_w]; simp only [buildExtAux, hinit, hpar_eq, hlast]
      cases hs : sPar.2 c with
      | inl u => cases u; rw [hdata_eq]; simp [hs]
      | inr te =>
        have hsParMem := hdata_mem w.parent sPar ePar hpar
        have hcond : sPar ∈ spec.allowedStar ∧ sPar.2 c = Sum.inr (te.1, te.2) := ⟨hsParMem, hs⟩
        have hval : data w = some (Classical.choose (spec.star_extend sPar hsParMem c te.1 te.2 hs), te.2) := by
          rw [hdata_eq]
          simp only [hs, hsParMem, and_self, ↓reduceDIte]
        exact ⟨_, hval, Classical.choose_spec (spec.star_extend sPar hsParMem c te.1 te.2 hs)⟩
  let raw : BareRaw spec := fun w =>
    match data w with
    | none => (false, default, default, false)
    | some (st, e) => (true, st.1, e, b w)
  have hraw_pres : ∀ w, (raw w).1 = true ↔ (data w).isSome := fun w => by
    simp only [raw]; cases data w <;> simp
  have hraw_nil : data RWord.nil = some (s₀, default) := hdata_init RWord.nil _ hroot
  have hraw_star : ∀ w st e, data w = some (st, e) → spec.bareStarAt raw w = st := by
    intro w st e hdw
    refine Prod.ext (by simp [bareStarAt, raw, hdw]) (funext fun c => ?_)
    simp only [bareStarAt]
    rcases RWord.neighbor_length_cases w c with hgrow | ⟨hpar_eq, hshrink⟩
    · have hnb_ne : w.neighbor c ≠ RWord.nil := by
        intro h; have := congrArg (fun u : RWord spec.Col => u.1.length) h
        rw [hgrow] at this; simp [RWord.nil] at this
      have hnb_par : (w.neighbor c).parent = w := by
        rcases RWord.neighbor_length_cases (w.neighbor c) c with h' | ⟨hpar', _⟩
        · rw [RWord.neighbor_invol] at h'; omega
        · rw [RWord.neighbor_invol] at hpar'; exact hpar'.symm
      have hnb_last : (w.neighbor c).1.getLast? = some c := by
        cases hrev : w.1.reverse with
        | nil =>
          simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList]
        | cons a tail =>
          by_cases hca : c = a
          · subst hca
            have hlen : (w.neighbor c).1.length = tail.length := by
              simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList]
            have hlenw : w.1.length = tail.length + 1 := by
              have := congrArg List.length hrev; simp at this; omega
            omega
          · simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hca]
      have hew : w.edgeWord c = w.neighbor c := by
        simp [RWord.edgeWord, show w.1.length < (w.neighbor c).1.length by omega]
      have hstep := hdata_step (w.neighbor c) hnb_ne c hnb_last st e (by rw [hnb_par]; exact hdw)
      cases hs : st.2 c with
      | inl u =>
        cases u
        rw [hs] at hstep
        simp [raw, hstep]
      | inr te =>
        rw [hs] at hstep
        obtain ⟨st', hdw', _, hst1, _⟩ := hstep
        simp [raw, hdw', hew, hst1]
    · have hw_ne : w ≠ RWord.nil := by
        intro h; have := congrArg (fun u : RWord spec.Col => u.1.length) h
        rw [hshrink] at this; simp [RWord.nil] at this
      have hw_last : w.1.getLast? = some c := by
        cases hrev : w.1.reverse with
        | nil =>
          have : w.1 = [] := List.reverse_eq_nil_iff.mp hrev
          exact (hw_ne (Subtype.ext this)).elim
        | cons a tail =>
          have hca : c = a := by
            by_contra hne
            have hlen : (w.neighbor c).1.length = tail.length + 2 := by
              simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hne]
            have hlenw : w.1.length = tail.length + 1 := by
              have := congrArg List.length hrev; simp at this; omega
            omega
          subst hca
          have hw : w.1 = tail.reverse ++ [c] := by
            have := congrArg List.reverse hrev; simpa using this
          simp [hw]
      have hew : w.edgeWord c = w := by
        simp [RWord.edgeWord, show ¬ w.1.length < (w.neighbor c).1.length by omega]
      have hpar_some : ∃ sPar ePar, data w.parent = some (sPar, ePar) := by
        cases hinit : init w with
        | some p =>
          obtain ⟨sPar0, ePar0, hp0, _, _⟩ := hpar_init w p.1 p.2 c hw_ne hinit hw_last
          exact ⟨sPar0, ePar0, hdata_init w.parent _ hp0⟩
        | none =>
          have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hw_ne (Subtype.ext h))
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hn]; simp
          have hdw' : buildExtAux spec init (n + 1) w hn = some (st, e) := by
            have : data w = buildExtAux spec init (n + 1) w hn := by simp only [data]; congr
            rw [← this]; exact hdw
          simp only [buildExtAux, hinit] at hdw'
          cases hp : buildExtAux spec init n w.parent hparlen with
          | none => simp [hp] at hdw'
          | some p =>
            refine ⟨p.1, p.2, ?_⟩
            have : data w.parent = buildExtAux spec init n w.parent hparlen := by
              simp only [data]; congr
            rw [this, hp]
      obtain ⟨sPar, ePar, hdp⟩ := hpar_some
      have hstep := hdata_step w hw_ne c hw_last sPar ePar hdp
      cases hs : sPar.2 c with
      | inl u =>
        cases u
        rw [hs] at hstep; rw [hdw] at hstep; cases hstep
      | inr te =>
        rw [hs] at hstep
        obtain ⟨st', hdw', _, _, hstc⟩ := hstep
        rw [hdw] at hdw'
        simp only [Option.some.injEq, Prod.mk.injEq] at hdw'
        rcases hdw' with ⟨rfl, rfl⟩
        simp [raw, hpar_eq, hdp, hew, hstc, hdw]
  have hvalid : spec.IsBareValid raw := by
    refine ⟨by simp [raw, hraw_nil], by simp [raw, hraw_nil], ?_, ?_, ?_⟩
    · intro w hw0 hpres
      rw [hraw_pres] at hpres ⊢
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpres
      cases hinit : init w with
      | some q =>
        have hne_list : w.1 ≠ [] := fun h => hw0 (Subtype.ext h)
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_list)
        obtain ⟨sPar, ePar, hpar, _, _⟩ := hpar_init w q.1 q.2 c hw0 hinit hc
        simp [hdata_init w.parent _ hpar]
      | none =>
        have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hw0 (Subtype.ext h))
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hn]; simp
        have hdw' : buildExtAux spec init (n + 1) w hn = some p := by
          have : data w = buildExtAux spec init (n + 1) w hn := by simp only [data]; congr
          rw [← this]; exact hp
        simp only [buildExtAux, hinit] at hdw'
        cases hbp : buildExtAux spec init n w.parent hparlen with
        | none => simp [hbp] at hdw'
        | some q =>
          have : data w.parent = some q := by
            have hc : data w.parent = buildExtAux spec init n w.parent hparlen := by
              simp only [data]; congr
            rw [hc, hbp]
          simp [this]
    · intro w hfalse
      cases hd : data w with
      | none => simp [raw, hd]
      | some p => simp [raw, hd] at hfalse
    · intro w hpres
      cases hd : data w with
      | none => simp [raw, hd] at hpres
      | some p =>
        rw [hraw_star w p.1 p.2 hd]
        exact hdata_mem w p.1 p.2 hd
  refine ⟨⟨raw, hvalid⟩, fun w st e hinit => ?_, fun w hpres => ?_⟩
  · have hdw := hdata_init w (st, e) hinit
    exact ⟨by simp [raw, hdw], hraw_star w st e hdw, by simp [raw, hdw]⟩
  · cases hd : data w with
    | none => simp [raw, hd] at hpres
    | some p => simp [raw, hd]

/-- Outward tree construction from a single root star `s₀ ∈ allowedStar`. -/
theorem exists_bareTree_with_rootStar (s₀ : spec.StarData) (hs₀ : s₀ ∈ spec.allowedStar)
    (b : RWord spec.Col → Bool) :
    ∃ x : BareTree spec, spec.bareStarAt x.1 RWord.nil = s₀ ∧
      ∀ w, (x.1 w).1 = true → (x.1 w).2.2.2 = b w := by
  let init (w : RWord spec.Col) : Option (spec.StarData × spec.E) :=
    if w = RWord.nil then some (s₀, default) else none
  obtain ⟨x, hinit, hbits⟩ := spec.exists_bareTree_extending init s₀ (by simp [init])
    (fun w st e h => by
      by_cases hw : w = RWord.nil
      · simp only [init, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ hs₀
      · simp [init, hw] at h)
    (fun w st e c hw h _ => by simp [init, hw] at h)
    b
  exact ⟨x, (hinit RWord.nil s₀ default (by simp [init])).2.1, hbits⟩


end TreeSpec
end Paper3
