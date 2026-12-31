import Paper3.GlueHalfTrees
import Paper3.BorelDeterminacy

/-!
# Paper 3, Appendix A.3: Joining exterior strategies around an allowed star

Defines `StarIdx`, `starEnd`, `extHR`, `ctrHR`, `centerView`, and `jointRaw`, and proves
that the glued play along every incident edge agrees with the joint tree around the star
(`glueRaw_eq_jointRaw_src`, `bareReroot_glueRaw_eq_jointRaw_tgt`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

section HalfProps

variable {d : ℕ} (spec : TreeSpec d)

/-! ### Strategy joining around any allowed star `st` -/

section JoinStar

variable (st : spec.StarData) (hst : st ∈ spec.allowedStar)

/-- Active color subtype of an allowed star `st`. -/
abbrev StarIdx := {c : spec.Col // (st.2 c).isRight}

/-- Endpoint `(vtype, edgeMark)` on active color `i : StarIdx spec st`. -/
def starEnd (i : StarIdx spec st) : spec.VType × spec.E :=
  match h : st.2 i.1 with
  | Sum.inr te => te
  | Sum.inl () => False.elim (by have := i.2; simp [h] at this)

theorem starEnd_spec (i : StarIdx spec st) : st.2 i.1 = Sum.inr (spec.starEnd st i) := by
  rcases i with ⟨c, hc⟩
  unfold starEnd
  split
  · rename_i te h; exact h
  · rename_i h; simp [h] at hc

/-- Exterior half-root looking outward from `st` across active color `i`. -/
def extHR (i : StarIdx spec st) : HalfRoot spec :=
  ⟨i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2, by
    obtain ⟨st', hst', hvt, hcol⟩ :=
      spec.star_extend st hst i.1 (spec.starEnd st i).1 (spec.starEnd st i).2 (spec.starEnd_spec st i)
    exact ⟨st', hst', hvt, hcol⟩⟩

/-- Interior half-root centered at `st` looking across active color `i`. -/
def ctrHR (i : StarIdx spec st) : HalfRoot spec :=
  ⟨i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2,
    ⟨st, hst, rfl, spec.starEnd_spec st i⟩⟩

/-- Center `EdgeGame.View` assembling the opposing half for each branch `i : StarIdx spec st`
from `st` (at round 0) and the other exterior branches at depths `< r` (at round `r`). -/
def centerView : EdgeGame.View (StarIdx spec st) (Move spec) :=
  fun _i r pref =>
    match r with
    | 0 => ⟨0, fun _ => (st, false)⟩
    | n + 1 =>
      ⟨n + 1, fun w =>
        match hw : w.1.1 with
        | [] => (st, false)
        | c' :: rest =>
          if hc' : (st.2 c').isRight then
            if hlen : rest.length = n then
              let j : StarIdx spec st := ⟨c', hc'⟩
              let w' : RWord spec.Col := ⟨rest, (hw ▸ w.1.2).tail⟩
              match halfBuildPref spec (spec.extHR st hst j) n (fun m => pref m j) w' hlen with
              | some (st', _, bit') => (st', bit')
              | none => (st, false)
            else (st, false)
          else (st, false)⟩

private theorem centerView_apply_cons (u : ℕ → StarIdx spec st → Move spec) (i : StarIdx spec st)
    (n : ℕ) (w : RWord spec.Col) (hwm : w ∈ RWord.ballFinset (n + 1))
    {c' : spec.Col} {rest : List spec.Col} (hw : w.1 = c' :: rest) (hc' : (st.2 c').isRight)
    (hrlen : rest.length = n) :
    (EdgeGame.center (spec.centerView st hst) u i (n + 1)).2 ⟨w, hwm⟩ =
      match halfBuildPref spec (spec.extHR st hst ⟨c', hc'⟩) n
          (fun m => GaleStewart.before u (n + 1) m ⟨c', hc'⟩) ⟨rest, (hw ▸ w.2).tail⟩ hrlen with
      | some (st', _, bit') => (st', bit')
      | none => (st, false) := by
  rcases w with ⟨wl, hwch⟩
  dsimp only at hw
  subst hw
  simp [EdgeGame.center, centerView, hc', hrlen]

/-- Core joining identity: in branch `i`'s center half, every word `c' :: rest` (`c' ≠ i.1`)
agrees identically with exterior branch `c'`'s half at `rest`! -/
theorem halfBuild_centerView (u : ℕ → StarIdx spec st → Move spec) (i : StarIdx spec st) :
    halfBuild spec (spec.ctrHR st hst i) (EdgeGame.center (spec.centerView st hst) u i) RWord.nil =
      some (st, default, false) ∧
    ∀ (n : ℕ) (w : RWord spec.Col) (_hlen : w.1.length = n + 1) (c' : spec.Col) (rest : List spec.Col)
      (hw : w.1 = c' :: rest) (_hne : c' ≠ i.1),
      (¬ (st.2 c').isRight →
        halfBuild spec (spec.ctrHR st hst i) (EdgeGame.center (spec.centerView st hst) u i) w = none) ∧
      ∀ (hc' : (st.2 c').isRight),
        let j : StarIdx spec st := ⟨c', hc'⟩
        let w' : RWord spec.Col := ⟨rest, (hw ▸ w.2).tail⟩
        halfBuild spec (spec.ctrHR st hst i) (EdgeGame.center (spec.centerView st hst) u i) w =
          (halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w').map
            (fun p => (p.1, if rest = [] then (spec.starEnd st j).2 else p.2.1, p.2.2)) := by
  have hnil : halfBuild spec (spec.ctrHR st hst i) (EdgeGame.center (spec.centerView st hst) u i) RWord.nil =
      some (st, default, false) := by
    change halfBuildPref spec (spec.ctrHR st hst i) 0 _ RWord.nil rfl = _
    simp [halfBuildPref, EdgeGame.center, centerView, ctrHR, hst, spec.starEnd_spec st i]
  refine ⟨hnil, ?_⟩
  intro n
  induction n with
  | zero =>
    intro w hlen c' rest hw hne
    have hrest0 : rest = [] := by rw [hw] at hlen; simpa using hlen
    subst hrest0
    have hpar_nil : w.parent = RWord.nil := Subtype.ext (by simp [RWord.parent, hw, RWord.nil])
    have hlast : w.1.getLast? = some c' := by simp [hw]
    have hhh : w.1.head? ≠ some (spec.ctrHR st hst i).col := by simp [hw, ctrHR, hne]
    refine ⟨fun hnot => ?_, fun hc' => ?_⟩
    · rw [spec.halfBuild_step_eq (spec.ctrHR st hst i) _ hlen]
      simp only [hhh, ↓reduceIte, hpar_nil, hnil, hlast]
      cases hst2 : st.2 c' with
      | inl _ => rfl
      | inr _ => exact (hnot (by simp [hst2])).elim
    · let j : StarIdx spec st := ⟨c', hc'⟩
      have hst2 : st.2 c' = Sum.inr (spec.starEnd st j) := spec.starEnd_spec st j
      obtain ⟨st', bit', h0', hmem', hvt', hcol'⟩ :=
        spec.halfBuild_nil (spec.extHR st hst j) (EdgeGame.branch u j)
      have hpref_eq : halfBuildPref spec (spec.extHR st hst j) 0
          (fun m => GaleStewart.before u 1 m j) ⟨[], (hw ▸ w.2).tail⟩ rfl = some (st', default, bit') := by
        have h1 : halfBuildPref spec (spec.extHR st hst j) 0
            (fun m => GaleStewart.before u 1 m j) RWord.nil rfl =
            halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) RWord.nil :=
          spec.halfBuildPref_ext (spec.extHR st hst j) 0 _ _ RWord.nil rfl (fun _ => rfl)
        exact h1.trans h0'
      have hwm : w ∈ RWord.ballFinset 1 := RWord.mem_ballFinset (by omega)
      have hcv : (EdgeGame.center (spec.centerView st hst) u i 1).2 ⟨w, hwm⟩ = (st', bit') := by
        rw [spec.centerView_apply_cons st hst u i 0 w hwm hw hc' rfl]
        change (match halfBuildPref spec (spec.extHR st hst j) 0
            (fun m => GaleStewart.before u 1 m j) ⟨[], (hw ▸ w.2).tail⟩ rfl with
          | some (st', _, bit') => (st', bit')
          | none => (st, false)) = (st', bit')
        rw [hpref_eq]
      rw [spec.halfBuild_step_eq (spec.ctrHR st hst i) _ hlen]
      simp only [hhh, ↓reduceIte, hpar_nil, hnil, hlast, hst2]
      have h0'' : halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j)
          ⟨[], (hw ▸ w.2).tail⟩ = some (st', default, bit') := h0'
      rw [h0'']
      have hfst : (EdgeGame.center (spec.centerView st hst) u i 1).1 = 1 := rfl
      simp only [hfst, ↓reduceDIte, Option.map_some]
      rw [show (EdgeGame.center (spec.centerView st hst) u i (0 + 1)).2
          ⟨w, hwm⟩ = (st', bit') from hcv]
      have hcol'' : st'.2 c' = Sum.inr (st.1, (spec.starEnd st j).2) := hcol'
      simp only [hmem', hvt', extHR, hcol'', and_self, ↓reduceIte]
      rfl
  | succ n ih =>
    intro w hlen c' rest hw hne
    have hhh : w.1.head? ≠ some (spec.ctrHR st hst i).col := by simp [hw, ctrHR, hne]
    have hrest_ne : rest ≠ [] := fun h => by rw [hw, h] at hlen; simp at hlen
    rcases List.exists_cons_of_ne_nil hrest_ne with ⟨b, bs, rfl⟩
    have hpar_eq : w.parent.1 = c' :: (b :: bs).dropLast := by simp [RWord.parent, hw]
    have hpar_len : w.parent.1.length = n + 1 := by rw [RWord.parent_length, hlen]; simp
    have hih := ih w.parent hpar_len c' (b :: bs).dropLast hpar_eq hne
    refine ⟨fun hnot => ?_, fun hc' => ?_⟩
    · rw [spec.halfBuild_step_eq (spec.ctrHR st hst i) _ hlen]
      simp [hhh, hih.1 hnot]
    · let j : StarIdx spec st := ⟨c', hc'⟩
      let w' : RWord spec.Col := ⟨b :: bs, (hw ▸ w.2).tail⟩
      have hrest_len : w'.1.length = n + 1 := by rw [hw] at hlen; simp [w'] at hlen ⊢; exact hlen
      have hw'_par : w'.parent = ⟨(b :: bs).dropLast, (hpar_eq ▸ w.parent.2).tail⟩ :=
        Subtype.ext (by simp [RWord.parent, w'])
      have hw'_hh : w'.1.head? ≠ some (spec.extHR st hst j).col := by
        have hcb : c' ≠ b := (List.isChain_cons_cons.mp (hw ▸ w.2)).1
        simp [w', extHR, j, Ne.symm hcb]
      have hlast_eq : w.1.getLast? = w'.1.getLast? := by
        simp [hw, w', List.getLast?_cons]
      rw [spec.halfBuild_step_eq (spec.ctrHR st hst i) _ hlen]
      simp only [hhh, ↓reduceIte, hih.2 hc', hlast_eq]
      cases hpar_ext : halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j)
          ⟨(b :: bs).dropLast, (hpar_eq ▸ w.parent.2).tail⟩ with
      | none =>
        have hrhs : halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' = none := by
          rw [spec.halfBuild_step_eq (spec.extHR st hst j) (EdgeGame.branch u j) hrest_len]
          simp [hw'_hh, hw'_par, hpar_ext]
        rw [hrhs]; rfl
      | some pPar =>
        rcases pPar with ⟨sPar, ePar, bPar⟩
        have hsPar_mem : sPar ∈ spec.allowedStar :=
          spec.halfBuild_mem_allowed (spec.extHR st hst j) (EdgeGame.branch u j) _ _ rfl _ _ _ hpar_ext
        simp only [Option.map_some]
        cases hlast : w'.1.getLast? with
        | none =>
          have hrhs : halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' = none := by
            rw [spec.halfBuild_step_eq (spec.extHR st hst j) (EdgeGame.branch u j) hrest_len]
            simp [hw'_hh, hw'_par, hpar_ext, hlast]
          rw [hrhs]; rfl
        | some c =>
          cases hsPar : sPar.2 c with
          | inl _ =>
            have hrhs : halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' = none := by
              rw [spec.halfBuild_step_eq (spec.extHR st hst j) (EdgeGame.branch u j) hrest_len]
              simp [hw'_hh, hw'_par, hpar_ext, hlast, hsPar]
            simp only [hsPar]
            change none = Option.map _ (halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w')
            rw [hrhs]; rfl
          | inr te'' =>
            rcases te'' with ⟨t'', e''⟩
            have hpref_ext : halfBuildPref spec (spec.extHR st hst j) (n + 1)
                (fun m => GaleStewart.before u (n + 2) m j) w' hrest_len =
                halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' := by
              unfold halfBuild
              rw [spec.halfBuildPref_cast (spec.extHR st hst j) hrest_len (EdgeGame.branch u j) w' rfl hrest_len]
              exact spec.halfBuildPref_ext (spec.extHR st hst j) (n + 1) _ _ w' hrest_len (fun _ => rfl)
            have hres : ∃ st' bit',
                halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' = some (st', e'', bit') ∧
                st' ∈ spec.allowedStar ∧ st'.1 = t'' ∧ st'.2 c = Sum.inr (sPar.1, e'') := by
              rw [spec.halfBuild_step_eq (spec.extHR st hst j) (EdgeGame.branch u j) hrest_len]
              simp only [hw'_hh, ↓reduceIte, hw'_par, hpar_ext, hlast, hsPar]
              split_ifs with hm hok
              · exact ⟨_, _, rfl, hok.1, hok.2.1, hok.2.2⟩
              · have hsp := spec.extendOrFallback_spec (spec.extHR st hst j) hsPar_mem hsPar
                exact ⟨_, _, rfl, hsp.1, hsp.2.1, hsp.2.2⟩
              · have hsp := spec.extendOrFallback_spec (spec.extHR st hst j) hsPar_mem hsPar
                exact ⟨_, _, rfl, hsp.1, hsp.2.1, hsp.2.2⟩
            obtain ⟨st', bit', hres_eq, hmem', hvt', hcol'⟩ := hres
            have hmatch : halfBuildPref spec (spec.extHR st hst j) (n + 1)
                (fun m => GaleStewart.before u (n + 2) m j) w' hrest_len = some (st', e'', bit') :=
              hpref_ext.trans hres_eq
            have hwm : w ∈ RWord.ballFinset (n + 1 + 1) := RWord.mem_ballFinset (by omega)
            have hcv : (EdgeGame.center (spec.centerView st hst) u i (n + 1 + 1)).2 ⟨w, hwm⟩ = (st', bit') := by
              rw [spec.centerView_apply_cons st hst u i (n + 1) w hwm hw hc' hrest_len]
              change (match halfBuildPref spec (spec.extHR st hst j) (n + 1)
                  (fun m => GaleStewart.before u (n + 2) m j) w' hrest_len with
                | some (st', _, bit') => (st', bit')
                | none => (st, false)) = (st', bit')
              rw [hmatch]
            rw [hres_eq]
            simp only [hsPar, Option.map_some, List.cons_ne_nil, ↓reduceIte]
            have hfst : (EdgeGame.center (spec.centerView st hst) u i (n + 1 + 1)).1 = n + 1 + 1 := rfl
            simp only [hfst, ↓reduceDIte]
            rw [show (EdgeGame.center (spec.centerView st hst) u i (n + 1 + 1)).2
                ⟨w, RWord.mem_ballFinset (by omega)⟩ = (st', bit') from hcv]
            simp only [hmem', hvt', hcol', and_self, ↓reduceIte]

/-- Joint `BareRaw` centered at `st` assembling all exterior branches `u : ℕ → StarIdx spec st → Move spec`. -/
def jointRaw (u : ℕ → StarIdx spec st → Move spec) : BareRaw spec :=
  fun w =>
    match hw : w.1 with
    | [] => (true, st.1, default, false)
    | c' :: rest =>
      if hc' : (st.2 c').isRight then
        let j : StarIdx spec st := ⟨c', hc'⟩
        let w' : RWord spec.Col := ⟨rest, (hw ▸ w.2).tail⟩
        match halfBuild spec (spec.extHR st hst j) (EdgeGame.branch u j) w' with
        | none => (false, default, default, false)
        | some (st', e'', bit') =>
          (true, st'.1, if rest = [] then (spec.starEnd st j).2 else e'', bit')
      else (false, default, default, false)

/-- When `st` is on side `s`, gluing `center u i` with `branch u i` across `κ i` equals `jointRaw st hst u`. -/
theorem glueRaw_eq_jointRaw_src {s : Bool} (hside : spec.side st.1 = s)
    (u : ℕ → StarIdx spec st → Move spec) (i : StarIdx spec st) :
    let κ : EdgeKind spec s := ⟨i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2,
      hside, by
        have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
        rw [hside] at hbip; exact hbip, ⟨st, hst, rfl, spec.starEnd_spec st i⟩⟩
    spec.glueRaw κ (EdgeGame.center (spec.centerView st hst) u i) (EdgeGame.branch u i) =
      spec.jointRaw st hst u := by
  intro κ
  have ⟨hnil, hstep⟩ := spec.halfBuild_centerView st hst u i
  funext w
  rcases w with ⟨wl, hwch⟩
  cases wl with
  | nil =>
    change spec.glueRaw κ _ _ RWord.nil = _
    have hhh : (RWord.nil : RWord spec.Col).1.head? ≠ some κ.col := by simp [RWord.nil]
    simp only [glueRaw, hhh, ↓reduceIte, jointRaw]
    have h0 : halfBuild spec κ.half0 (EdgeGame.center (spec.centerView st hst) u i) RWord.nil =
        some (st, default, false) := hnil
    simp [h0]
  | cons c' rest =>
    by_cases hc' : c' = i.1
    · subst hc'
      let w0 : RWord spec.Col := ⟨i.1 :: rest, hwch⟩
      have hhh : w0.1.head? = some κ.col := rfl
      have hst_w : RWord.step κ.col w0 = ⟨rest, hwch.tail⟩ := by
        apply Subtype.ext; simp [w0, RWord.step, RWord.stepList, κ]
      have hnil_iff : (⟨rest, hwch.tail⟩ : RWord spec.Col) = RWord.nil ↔ rest = [] := by
        constructor
        · intro h; exact congrArg Subtype.val h
        · intro h; exact Subtype.ext h
      have hhalf1 : κ.half1 = spec.extHR st hst i := rfl
      change spec.glueRaw κ _ _ w0 = spec.jointRaw st hst u w0
      simp only [glueRaw, hhh, ↓reduceIte, hst_w, jointRaw, w0, i.2, ↓reduceDIte, hnil_iff, hhalf1]
      cases halfBuild spec (spec.extHR st hst i) (EdgeGame.branch u i) ⟨rest, hwch.tail⟩ <;> rfl
    · let w0 : RWord spec.Col := ⟨c' :: rest, hwch⟩
      have hhh : w0.1.head? ≠ some κ.col := by simp [w0, κ, hc']
      have hst_i := hstep rest.length w0 rfl c' rest rfl hc'
      change spec.glueRaw κ _ _ w0 = spec.jointRaw st hst u w0
      simp only [glueRaw, hhh, ↓reduceIte, jointRaw, w0]
      by_cases hr : (st.2 c').isRight
      · simp only [hr, ↓reduceDIte]
        have h1 : halfBuild spec κ.half0 (EdgeGame.center (spec.centerView st hst) u i) w0 =
            (halfBuild spec (spec.extHR st hst ⟨c', hr⟩) (EdgeGame.branch u ⟨c', hr⟩)
              ⟨rest, hwch.tail⟩).map
              (fun p => (p.1, if rest = [] then (spec.starEnd st ⟨c', hr⟩).2 else p.2.1, p.2.2)) :=
          hst_i.2 hr
        rw [h1]
        cases halfBuild spec (spec.extHR st hst ⟨c', hr⟩) (EdgeGame.branch u ⟨c', hr⟩)
            ⟨rest, hwch.tail⟩ <;> rfl
      · simp only [hr]
        have h1 : halfBuild spec κ.half0 (EdgeGame.center (spec.centerView st hst) u i) w0 = none :=
          hst_i.1 hr
        rw [h1]; rfl

/-- When `st` is on side `!s`, rerooting `glue κ (branch u i) (center u i)` across `i.1`
equals `jointRaw st hst u`. -/
theorem bareReroot_glueRaw_eq_jointRaw_tgt {s : Bool} (hside : spec.side st.1 = !s)
    (u : ℕ → StarIdx spec st → Move spec) (i : StarIdx spec st) :
    let κ : EdgeKind spec s := ⟨i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2,
      by
        have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
        rw [hside, Bool.not_not] at hbip; exact hbip,
      hside, (spec.extHR st hst i).hex⟩
    spec.bareRerootRaw i.1
      (spec.glueRaw κ (EdgeGame.branch u i) (EdgeGame.center (spec.centerView st hst) u i)) =
      spec.jointRaw st hst u := by
  intro κ
  have ⟨hnil, hstep⟩ := spec.halfBuild_centerView st hst u i
  have hhalf1 : κ.half1 = spec.ctrHR st hst i := rfl
  have hhalf0 : κ.half0 = spec.extHR st hst i := rfl
  have hsingle_mark : (spec.glueRaw κ (EdgeGame.branch u i)
      (EdgeGame.center (spec.centerView st hst) u i) (RWord.single i.1)).2.2.1 = (spec.starEnd st i).2 := by
    have hhh : (RWord.single i.1).1.head? = some κ.col := by simp [RWord.single, κ]
    have hst_s : RWord.step κ.col (RWord.single i.1) = RWord.nil := by
      apply Subtype.ext; simp [RWord.step, RWord.single, RWord.stepList, RWord.nil, κ]
    simp [glueRaw, hhh, hst_s, hhalf1, hnil, κ]
  funext w
  rcases w with ⟨wl, hwch⟩
  cases wl with
  | nil =>
    change spec.bareRerootRaw i.1 (spec.glueRaw κ _ _) RWord.nil = _
    have hhh : (RWord.single i.1).1.head? = some κ.col := by simp [RWord.single, κ]
    have hst_s : RWord.step κ.col (RWord.single i.1) = RWord.nil := by
      apply Subtype.ext; simp [RWord.step, RWord.single, RWord.stepList, RWord.nil, κ]
    simp [bareRerootRaw, RWord.rerootEdge, glueRaw, hhh, hst_s, hhalf1, hnil, jointRaw]
  | cons c' rest =>
    let w0 : RWord spec.Col := ⟨c' :: rest, hwch⟩
    by_cases hc' : c' = i.1
    · subst hc'
      have hstep_w : RWord.step i.1 w0 = ⟨rest, hwch.tail⟩ := by
        apply Subtype.ext; simp [w0, RWord.step, RWord.stepList]
      have hrest_hh : (⟨rest, hwch.tail⟩ : RWord spec.Col).1.head? ≠ some κ.col := by
        change rest.head? ≠ some κ.col
        cases rest with
        | nil => simp
        | cons b bs =>
          have hne : i.1 ≠ b := (List.isChain_cons_cons.mp hwch).1
          simp [κ, Ne.symm hne]
      have hw_ne_nil : w0 ≠ RWord.nil := fun h => by
        have := congrArg Subtype.val h; simp [w0, RWord.nil] at this
      have hw_single_iff : w0 = RWord.single i.1 ↔ rest = [] := by
        constructor
        · intro h; have := congrArg Subtype.val h; simp [w0, RWord.single] at this; exact this
        · intro h; exact Subtype.ext (by simp [w0, h, RWord.single])
      change spec.bareRerootRaw i.1 (spec.glueRaw κ _ _) w0 = spec.jointRaw st hst u w0
      by_cases hr0 : rest = []
      · subst hr0
        have hs : w0 = RWord.single i.1 := rfl
        obtain ⟨st', bit', h0', _, _, _⟩ :=
          spec.halfBuild_nil (spec.extHR st hst i) (EdgeGame.branch u i)
        have h0'' : halfBuild spec (spec.extHR st hst i) (EdgeGame.branch u i) ⟨[], hwch.tail⟩ =
            some (st', default, bit') := h0'
        simp only [bareRerootRaw, RWord.rerootEdge, hw_ne_nil, ↓reduceIte]
        simp only [hs, ↓reduceIte, hsingle_mark]
        have hstep_s : RWord.step i.1 (RWord.single i.1) = ⟨[], hwch.tail⟩ := hs ▸ hstep_w
        rw [hstep_s]
        simp only [glueRaw, hrest_hh, ↓reduceIte, hhalf0, h0'', jointRaw, RWord.single, i.2, ↓reduceDIte]
      · have hns : w0 ≠ RWord.single i.1 := fun h => hr0 (hw_single_iff.mp h)
        simp only [bareRerootRaw, RWord.rerootEdge, hw_ne_nil, hns, hr0, ↓reduceIte,
          hstep_w, glueRaw, hrest_hh, hhalf0, jointRaw, w0, i.2, ↓reduceDIte]
        cases halfBuild spec (spec.extHR st hst i) (EdgeGame.branch u i) ⟨rest, hwch.tail⟩ <;> rfl
    · have hw_ne_nil : w0 ≠ RWord.nil := fun h => by
        have := congrArg Subtype.val h; simp [w0, RWord.nil] at this
      have hw_ne_s : w0 ≠ RWord.single i.1 := fun h => by
        have := congrArg Subtype.val h; simp [w0, RWord.single] at this; exact hc' this.1
      have hstep_w : (RWord.step i.1 w0).1 = i.1 :: c' :: rest := by
        simp [w0, RWord.step, RWord.stepList, Ne.symm hc']
      have hstep_hh : (RWord.step i.1 w0).1.head? = some κ.col := by
        simp [hstep_w, κ]
      have hstep_invol : RWord.step κ.col (RWord.step i.1 w0) = w0 := RWord.step_invol i.1 w0
      have hst_i := hstep rest.length w0 rfl c' rest rfl hc'
      change spec.bareRerootRaw i.1 (spec.glueRaw κ _ _) w0 = spec.jointRaw st hst u w0
      simp only [bareRerootRaw, RWord.rerootEdge, hw_ne_nil, hw_ne_s, ↓reduceIte, glueRaw,
        hstep_hh, hstep_invol, hhalf1, jointRaw, w0]
      by_cases hr : (st.2 c').isRight
      · simp only [hr, ↓reduceDIte]
        rw [hst_i.2 hr]
        cases halfBuild spec (spec.extHR st hst ⟨c', hr⟩) (EdgeGame.branch u ⟨c', hr⟩)
            ⟨rest, hwch.tail⟩ <;> rfl
      · simp only [hr]
        rw [hst_i.1 hr]; rfl

end JoinStar
end HalfProps

end TreeSpec
end Paper3
