import Paper3.Thm1BaireOneSide

/-!
# Paper 3, §8.3: Abstract Cantor–Bernstein Baire class 1 attainment (`baireOne_cbInst_of_rel_lc`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

section SpectraVerification

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
variable (AF : AssembledForest hd hm aT0 aT1 aU0 aU1 g)

section ConcreteParams

variable {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
variable (AFm : AssembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M))

section BaireOneAttainment

/-- Abstract Cantor–Bernstein Baire-class-1 attainment helper (§8.3): given two partial matchings
`f` (covering side `false` and `aux`) and `gInst` (covering side `true` and `aux`) on a Cantor
`ColorGraph V I` partitioned into `aux` (clopen) and `old 0, old 1, old 2` (`old 0, old 1` closed,
`old 2` open), such that `f` and `gInst` are locally constant on `aux` and on each `old j`, and
the backward predecessor `pred` maps each `old j` into itself, the Cantor–Bernstein perfect
matching `cbInst` is Baire class 1. -/
theorem baireOne_cbInst_of_rel_lc {V I : Type*} [TopologicalSpace V] [Fintype I] [DecidableEq I]
    {G : ColorGraph V I} (hCantor : IsCantor V) {k : ℕ}
    (old : Fin 3 → Set V) (aux : Set V)
    (haux_cl : IsClopen aux)
    (hold0_cl : IsClosed (old 0)) (hold1_cl : IsClosed (old 1)) (hold2_op : IsOpen (old 2))
    (hcover : ∀ x : V, (∃ j : Fin 3, x ∈ old j) ∨ x ∈ aux)
    (f gInst : ColorGraph.Inst V I k)
    (hf_match : G.IsMatching k f) (hg_match : G.IsMatching k gInst)
    (hf_cov : ∀ x r, G.side x = false → (f x r).isSome)
    (hg_cov : ∀ x r, G.side x = true → (gInst x r).isSome)
    (hf_aux_cov : ∀ x r, x ∈ aux → (f x r).isSome)
    (hg_aux_cov : ∀ x r, x ∈ aux → (gInst x r).isSome)
    (hf_old : ∀ j : Fin 3, IsLocallyConstant (fun x : old j => f x.1))
    (hg_old : ∀ j : Fin 3, IsLocallyConstant (fun x : old j => gInst x.1))
    (hf_aux : IsLocallyConstant (fun x : aux => f x.1))
    (hg_aux : IsLocallyConstant (fun x : aux => gInst x.1))
    (hpred_old_closed : ∀ (j : Fin 3) (p q : V × Fin k), p.1 ∈ old j →
      (match (if G.side p.1 = false then gInst p.1 p.2 else f p.1 p.2) with
        | none => none | some (c, r') => some (G.turn c p.1, r')) = some q → q.1 ∈ old j) :
    k ∈ G.bairePerfect := by
  have : CompactSpace V := hCantor.compact
  have : TopologicalSpace.MetrizableSpace V := hCantor.metrizable
  have : SecondCountableTopology V := inferInstance
  have hold_fSigma : ∀ j : Fin 3, IsFSigma (old j) := fun j => by
    fin_cases j
    · exact IsFSigma.of_isClosed hold0_cl
    · exact IsFSigma.of_isClosed hold1_cl
    · exact IsFSigma.of_isOpen hCantor.clopenBasis hold2_op
  let pred (p : V × Fin k) : Option (V × Fin k) :=
    match (if G.side p.1 = false then gInst p.1 p.2 else f p.1 p.2) with
    | none => none
    | some (c, r') => some (G.turn c p.1, r')
  let iterPred : ℕ → V × Fin k → Option (V × Fin k) :=
    Nat.rec (fun p => some p) (fun _ prev p => (prev p).bind pred)
  have hiter_zero : ∀ p, iterPred 0 p = some p := fun _ => rfl
  have hiter_one : ∀ p, iterPred 1 p = pred p := fun _ => rfl
  have hiter_succ : ∀ n p, iterPred (n + 1) p = (iterPred n p).bind pred := fun _ _ => rfl
  have hiter_add : ∀ a b p, iterPred (a + b) p = (iterPred a p).bind (iterPred b) := by
    intro a b; induction b with
    | zero => intro p; cases iterPred a p <;> rfl
    | succ b ih =>
      intro p
      rw [← Nat.add_assoc, hiter_succ, ih]
      cases iterPred a p with | none => rfl | some q => rfl
  have hiter_succ' : ∀ n p, iterPred (n + 1) p = (pred p).bind (iterPred n) := fun n p => by
    rw [Nat.add_comm, hiter_add, hiter_one]
  have hpred_aux_isSome : ∀ p : V × Fin k, p.1 ∈ aux → (pred p).isSome := fun p hp => by
    dsimp only [pred]
    by_cases hs : G.side p.1 = false
    · simp only [hs, ↓reduceIte]
      obtain ⟨ir, hir⟩ := Option.isSome_iff_exists.mp (hg_aux_cov p.1 p.2 hp)
      rw [hir]; rfl
    · simp only [hs]
      obtain ⟨ir, hir⟩ := Option.isSome_iff_exists.mp (hf_aux_cov p.1 p.2 hp)
      rw [hir]; rfl
  let terminatesIn0 (n : ℕ) (p : V × Fin k) : Prop :=
    ∃ q : V × Fin k, iterPred n p = some q ∧ pred q = none ∧ G.side q.1 = false
  let D : Set (V × Fin k) := {p | ∃ n : ℕ, terminatesIn0 n p}
  have hD_pred : ∀ p q : V × Fin k, pred p = some q → (p ∈ D ↔ q ∈ D) := fun p q hpr => by
    constructor
    · rintro ⟨n, q', hq', hnone, hs0⟩
      cases n with
      | zero => rw [hiter_zero] at hq'; injection hq' with hEq; subst hEq; rw [hpr] at hnone; cases hnone
      | succ n => rw [hiter_succ', hpr, Option.bind_some] at hq'; exact ⟨n, q', hq', hnone, hs0⟩
    · rintro ⟨n, q', hq', hnone, hs0⟩
      refine ⟨n + 1, q', ?_, hnone, hs0⟩
      rw [hiter_succ', hpr, Option.bind_some]; exact hq'
  let cbInst : ColorGraph.Inst V I k := fun x r => if (x, r) ∈ D then f x r else gInst x r
  have hcb_perf : G.IsPerfect k cbInst := by
    refine ⟨?_, ?_⟩
    · intro x r c r' hcb
      by_cases hD : (x, r) ∈ D
      · simp only [cbInst, hD, ↓reduceIte] at hcb
        have hf' := hf_match x r c r' hcb
        have hD' : (G.turn c x, r') ∈ D := by
          by_cases hs : G.side x = false
          · have hy1 : G.side (G.turn c x) = true := by rw [G.changes c x hf'.1, hs]; rfl
            have hpr : pred (G.turn c x, r') = some (x, r) := by
              simp only [pred, hy1, Bool.true_eq_false, ↓reduceIte, hf'.2, G.invol]
            exact (hD_pred _ _ hpr).mpr hD
          · have hpr : pred (x, r) = some (G.turn c x, r') := by
              simp [pred, hs, hcb]
            exact (hD_pred _ _ hpr).mp hD
        exact ⟨hf'.1, by simp [cbInst, hD', hf'.2]⟩
      · simp only [cbInst, hD, ↓reduceIte] at hcb
        have hg' := hg_match x r c r' hcb
        have hD' : (G.turn c x, r') ∉ D := by
          by_cases hs : G.side x = false
          · have hpr : pred (x, r) = some (G.turn c x, r') := by
              simp only [pred, hs, ↓reduceIte, hcb]
            exact fun h => hD ((hD_pred _ _ hpr).mpr h)
          · have hy0 : G.side (G.turn c x) = false := by
              have hs1 : G.side x = true := by cases h : G.side x; exact (hs h).elim; rfl
              rw [G.changes c x hg'.1, hs1]; rfl
            have hpr : pred (G.turn c x, r') = some (x, r) := by
              simp only [pred, hy0, ↓reduceIte, hg'.2, G.invol]
            exact fun h => hD ((hD_pred _ _ hpr).mp h)
        exact ⟨hg'.1, by simp [cbInst, hD', hg'.2]⟩
    · intro x r
      by_cases hD : (x, r) ∈ D
      · simp only [cbInst, hD, ↓reduceIte]
        by_cases hs : G.side x = false
        · exact hf_cov x r hs
        · rcases hD with ⟨n, q, hq, hnone, hqs0⟩
          cases n with
          | zero => rw [hiter_zero] at hq; injection hq with hEq; subst hEq; exact (hs hqs0).elim
          | succ n =>
            rw [hiter_succ'] at hq
            cases hpr : pred (x, r) with
            | none => rw [hpr] at hq; cases hq
            | some _ =>
              dsimp only [pred] at hpr; simp only [hs] at hpr
              cases hfx : f x r with
              | none => rw [hfx] at hpr; cases hpr
              | some _ => rfl
      · simp only [cbInst, hD, ↓reduceIte]
        by_cases hs : G.side x = true
        · exact hg_cov x r hs
        · have hs0 : G.side x = false := by cases h : G.side x; rfl; exact (hs h).elim
          cases hgx : gInst x r with
          | none =>
            exfalso; apply hD
            refine ⟨0, (x, r), rfl, ?_, hs0⟩
            simp [pred, hs0, hgx]
          | some _ => rfl
  have hterm_old_clopen : ∀ (j : Fin 3) (n : ℕ) (r : Fin k),
      IsClopen {x : old j | terminatesIn0 n (x.1, r)} := by
    intro j n
    induction n with
    | zero =>
      intro r
      have hEq : {x : old j | terminatesIn0 0 (x.1, r)} =
          {x : old j | G.side x.1 = false ∧ gInst x.1 r = none} := by
        ext x; simp only [Set.mem_ofPred_eq, terminatesIn0, hiter_zero, Option.some.injEq, exists_eq_left']
        constructor
        · rintro ⟨hpr, hs0⟩; refine ⟨hs0, ?_⟩
          dsimp only [pred] at hpr; simp only [hs0, ↓reduceIte] at hpr
          cases hgx : gInst x.1 r with | none => rfl | some _ => rw [hgx] at hpr; cases hpr
        · rintro ⟨hs0, hgn⟩; exact ⟨by simp [pred, hs0, hgn], hs0⟩
      rw [hEq]
      exact ((G.isClopen_sideSet false).preimage continuous_subtypeVal).inter
        (((hg_old j).comp fun h => h r).isClopen_fiber none)
    | succ n ih =>
      intro r
      let optMap (x : old j) : Option (I × Fin k) :=
        if G.side x.1 = false then gInst x.1 r else f x.1 r
      have hopt_lc : IsLocallyConstant optMap := by
        have hlc := locallyConstant_if ((G.isClopen_sideSet false).preimage continuous_subtypeVal)
          ((hg_old j).comp fun h => h r) ((hf_old j).comp fun h => h r)
        have hEqf : optMap = fun x : old j =>
            if x ∈ Subtype.val ⁻¹' G.sideSet false then gInst x.1 r else f x.1 r := by
          funext x; by_cases h : G.side x.1 = false <;> simp [optMap, ColorGraph.sideSet, h]
        rw [hEqf]; exact hlc
      have hEq : {x : old j | terminatesIn0 (n + 1) (x.1, r)} =
          ⋃ (cr : I × Fin k),
            {x : old j | optMap x = some cr ∧
              ∃ _ : G.turn cr.1 x.1 ∈ old j, terminatesIn0 n (G.turn cr.1 x.1, cr.2)} := by
        ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, hnone, hs0⟩
          rw [hiter_succ'] at hq
          cases hpr : pred (x.1, r) with
          | none => rw [hpr] at hq; cases hq
          | some p1 =>
            rw [hpr, Option.bind_some] at hq
            have hp1_old := hpred_old_closed j (x.1, r) p1 x.2 hpr
            have hpr' : (match optMap x with | none => none | some (c, r') => some (G.turn c x.1, r')) = some p1 := hpr
            cases hop : optMap x with
            | none => rw [hop] at hpr'; cases hpr'
            | some cr =>
              rw [hop] at hpr'; injection hpr' with hp1Eq; subst hp1Eq
              exact ⟨cr, rfl, hp1_old, q, hq, hnone, hs0⟩
        · rintro ⟨cr, hop, _, q, hq, hnone, hs0⟩
          have hpr : pred (x.1, r) = some (G.turn cr.1 x.1, cr.2) := by
            change (match optMap x with | none => none | some (c, r') => some (G.turn c x.1, r')) = _
            rw [hop]
          refine ⟨q, ?_, hnone, hs0⟩
          rw [hiter_succ', hpr, Option.bind_some]; exact hq
      rw [hEq]
      refine ⟨isClosed_iUnion_of_finite fun cr => ?_, isOpen_iUnion fun cr => ?_⟩
      all_goals
        have hScl : IsClopen {x : old j | optMap x = some cr} := hopt_lc.isClopen_fiber (some cr)
        have hmap_mem : ∀ x : old j, optMap x = some cr → G.turn cr.1 x.1 ∈ old j := fun x hx =>
          hpred_old_closed j (x.1, r) (G.turn cr.1 x.1, cr.2) x.2
            (by change (match optMap x with | none => none | some (c, r') => some (G.turn c x.1, r')) = _; rw [hx])
        obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp (ih cr.2).isOpen
        obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.mp (ih cr.2).isClosed
        have hSubEqO : {x : old j | optMap x = some cr ∧
            ∃ _ : G.turn cr.1 x.1 ∈ old j, terminatesIn0 n (G.turn cr.1 x.1, cr.2)} =
            {x | optMap x = some cr} ∩ {x | G.turn cr.1 x.1 ∈ O} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, hx', ht⟩
            have : (⟨G.turn cr.1 x.1, hx'⟩ : old j) ∈ Subtype.val ⁻¹' O := hOeq ▸ ht
            exact ⟨hx, this⟩
          · rintro ⟨hx, hxO⟩
            have hx' := hmap_mem x hx
            have ht : (⟨G.turn cr.1 x.1, hx'⟩ : old j) ∈ {y : old j | terminatesIn0 n (y.1, cr.2)} :=
              hOeq ▸ hxO
            exact ⟨hx, hx', ht⟩
        have hSubEqF : {x : old j | optMap x = some cr ∧
            ∃ _ : G.turn cr.1 x.1 ∈ old j, terminatesIn0 n (G.turn cr.1 x.1, cr.2)} =
            {x | optMap x = some cr} ∩ {x | G.turn cr.1 x.1 ∈ F} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, hx', ht⟩
            have : (⟨G.turn cr.1 x.1, hx'⟩ : old j) ∈ Subtype.val ⁻¹' F := hFeq ▸ ht
            exact ⟨hx, this⟩
          · rintro ⟨hx, hxF⟩
            have hx' := hmap_mem x hx
            have ht : (⟨G.turn cr.1 x.1, hx'⟩ : old j) ∈ {y : old j | terminatesIn0 n (y.1, cr.2)} :=
              hFeq ▸ hxF
            exact ⟨hx, hx', ht⟩
        first
        | (rw [hSubEqF]; exact hScl.isClosed.inter (hFclosed.preimage ((G.turn cr.1).continuous.comp continuous_subtypeVal)))
        | (rw [hSubEqO]; exact hScl.isOpen.inter (hOopen.preimage ((G.turn cr.1).continuous.comp continuous_subtypeVal)))
  have hD_old_open : ∀ (j : Fin 3) (r : Fin k), IsOpen {x : old j | (x.1, r) ∈ D} := fun j r => by
    have hEq : {x : old j | (x.1, r) ∈ D} = ⋃ n : ℕ, {x : old j | terminatesIn0 n (x.1, r)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; rfl
    rw [hEq]; exact isOpen_iUnion fun n => (hterm_old_clopen j n r).isOpen
  let stayAux : ℕ → Fin k → Set V := fun m r =>
    {x : V | ∀ t < m, ∃ q, iterPred t (x, r) = some q ∧ q.1 ∈ aux}
  have hpred_aux_cont : ∀ r : Fin k, ∃ (step : aux → V × Fin k),
      Continuous step ∧ ∀ x : aux, pred (x.1, r) = some (step x) := fun r => by
    let optA (x : aux) : Option (I × Fin k) :=
      if G.side x.1 = false then gInst x.1 r else f x.1 r
    have hoptA_lc : IsLocallyConstant optA := by
      have hlc := locallyConstant_if ((G.isClopen_sideSet false).preimage continuous_subtypeVal)
        (hg_aux.comp fun h => h r) (hf_aux.comp fun h => h r)
      have hEqf : optA = fun x : aux =>
          if x ∈ Subtype.val ⁻¹' G.sideSet false then gInst x.1 r else f x.1 r := by
        funext x; by_cases h : G.side x.1 = false <;> simp [optA, ColorGraph.sideSet, h]
      rw [hEqf]; exact hlc
    have hsome : ∀ x : aux, (optA x).isSome := fun x => by
      dsimp only [optA]; split_ifs
      · exact hg_aux_cov x.1 r x.2
      · exact hf_aux_cov x.1 r x.2
    let crFun (x : aux) : I × Fin k := (optA x).get (hsome x)
    have hcr_lc : IsLocallyConstant crFun := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hoptA_lc x] with y hy
      exact Option.some.inj (by rw [Option.some_get, Option.some_get, hy])
    let step : aux → V × Fin k := fun x => (G.turn (crFun x).1 x.1, (crFun x).2)
    have hcont : Continuous step := by
      rw [continuous_iff_continuousAt]; intro x
      have hev := (IsLocallyConstant.iff_eventually_eq _).mp hcr_lc x
      have h0 : Continuous (fun y : aux => (G.turn (crFun x).1 y.1, (crFun x).2)) :=
        ((G.turn (crFun x).1).continuous.comp continuous_subtypeVal).prodMk continuous_const
      exact h0.continuousAt.congr (by filter_upwards [hev] with y hy; simp [step, hy])
    refine ⟨step, hcont, fun x => ?_⟩
    have hopt_eq : optA x = some (crFun x) := (Option.some_get (hsome x)).symm
    change (match optA x with | none => none | some (c, r') => some (G.turn c x.1, r')) = _; rw [hopt_eq]
  have hstay_clopen_cont : ∀ (m : ℕ) (r : Fin k),
      IsClopen (stayAux m r) ∧
      ∃ (map : stayAux m r → V × Fin k), Continuous map ∧ ∀ x : stayAux m r, iterPred m (x.1, r) = some (map x) := by
    intro m; induction m with
    | zero =>
      intro r
      have hEq : stayAux 0 r = Set.univ := by ext x; simp [stayAux]
      rw [hEq]
      exact ⟨isClopen_univ, fun x => (x.1, r), continuous_subtypeVal.prodMk continuous_const, fun _ => rfl⟩
    | succ m ih =>
      intro r
      obtain ⟨hcl_m, map_m, hcont_m, hspec_m⟩ := ih r
      have hEq : stayAux (m + 1) r = {x : V | ∃ hx : x ∈ stayAux m r, (map_m ⟨x, hx⟩).1 ∈ aux} := by
        ext x; simp only [stayAux, Set.mem_ofPred_eq]
        constructor
        · intro hall
          have hxm : x ∈ stayAux m r := fun t ht => hall t (Nat.lt_succ_of_lt ht)
          obtain ⟨q, hqm, hqA⟩ := hall m (Nat.lt_succ_self m)
          rw [hspec_m ⟨x, hxm⟩] at hqm; injection hqm with hqEq; subst hqEq
          exact ⟨hxm, hqA⟩
        · rintro ⟨hxm, hmA⟩ t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hxm t hlt
          · exact ⟨map_m ⟨x, hxm⟩, hspec_m ⟨x, hxm⟩, hmA⟩
      have hcl_sub : IsClopen {x : stayAux m r | (map_m x).1 ∈ aux} :=
        haux_cl.preimage (continuous_fst.comp hcont_m)
      have hcl_succ : IsClopen (stayAux (m + 1) r) := by
        have hImg : stayAux (m + 1) r = Subtype.val '' {x : stayAux m r | (map_m x).1 ∈ aux} := by
          rw [hEq]; ext x; simp [Set.mem_image]
        rw [hImg]
        exact ⟨hcl_m.isClosed.isClosedMap_subtypeVal _ hcl_sub.isClosed,
               hcl_m.isOpen.isOpenMap_subtypeVal _ hcl_sub.isOpen⟩
      choose step_r hstep_cont hstep_spec using hpred_aux_cont
      have hsub_m : ∀ x : stayAux (m + 1) r, x.1 ∈ stayAux m r := fun x t ht => x.2 t (Nat.lt_succ_of_lt ht)
      have haux_m : ∀ x : stayAux (m + 1) r, (map_m ⟨x.1, hsub_m x⟩).1 ∈ aux := fun x => by
        obtain ⟨q, hqm, hqA⟩ := x.2 m (Nat.lt_succ_self m)
        rw [hspec_m ⟨x.1, hsub_m x⟩] at hqm; injection hqm with hqEq; subst hqEq; exact hqA
      let map1 : stayAux (m + 1) r → V × Fin k := fun x =>
        step_r (map_m ⟨x.1, hsub_m x⟩).2 ⟨(map_m ⟨x.1, hsub_m x⟩).1, haux_m x⟩
      have hcont1 : Continuous map1 := by
        have hinc : Continuous (fun x : stayAux (m + 1) r => (⟨x.1, hsub_m x⟩ : stayAux m r)) :=
          Continuous.subtype_mk continuous_subtypeVal _
        have hr_lc : IsLocallyConstant (fun x : stayAux (m + 1) r => (map_m ⟨x.1, hsub_m x⟩).2) :=
          (IsLocallyConstant.iff_continuous _).mpr ((continuous_snd.comp hcont_m).comp hinc)
        rw [continuous_iff_continuousAt]; intro x
        have hfixed : Continuous (fun y : stayAux (m + 1) r =>
            step_r (map_m ⟨x.1, hsub_m x⟩).2 ⟨(map_m ⟨y.1, hsub_m y⟩).1, haux_m y⟩) :=
          (hstep_cont _).comp (Continuous.subtype_mk ((continuous_fst.comp hcont_m).comp hinc) _)
        exact hfixed.continuousAt.congr (by
          filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hr_lc x] with y hy
          simp [map1, hy])
      refine ⟨hcl_succ, map1, hcont1, fun x => ?_⟩
      rw [hiter_succ, hspec_m ⟨x.1, hsub_m x⟩]
      exact hstep_spec (map_m ⟨x.1, hsub_m x⟩).2 ⟨(map_m ⟨x.1, hsub_m x⟩).1, haux_m x⟩
  have hfib_r : ∀ (r : Fin k) (a : Option (I × Fin k)), IsFSigma {x : V | cbInst x r = a} := by
    intro r a
    choose hstay_cl stayMap hstay_cont hstay_spec using fun m => hstay_clopen_cont m r
    have hOld_piece : ∀ j : Fin 3, IsFSigma (old j ∩ {x : V | cbInst x r = a}) := fun j => by
      have hEq : old j ∩ {x : V | cbInst x r = a} =
          Subtype.val '' ({x : old j | (x.1, r) ∈ D} ∩ {x : old j | f x.1 r = a}) ∪
          Subtype.val '' ({x : old j | (x.1, r) ∉ D} ∩ {x : old j | gInst x.1 r = a}) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Subtype.exists]
        by_cases hD : (x, r) ∈ D
        · simp only [cbInst, hD, ↓reduceIte]
          exact ⟨fun ⟨hj, hf⟩ => Or.inl ⟨x, hj, ⟨hD, hf⟩, rfl⟩,
            fun h => by rcases h with ⟨_, hj, ⟨_, hf⟩, rfl⟩ | ⟨_, _, ⟨hn, _⟩, rfl⟩; exact ⟨hj, hf⟩; exact (hn hD).elim⟩
        · simp only [cbInst, hD, ↓reduceIte]
          exact ⟨fun ⟨hj, hg⟩ => Or.inr ⟨x, hj, ⟨hD, hg⟩, rfl⟩,
            fun h => by rcases h with ⟨_, _, ⟨hp, _⟩, rfl⟩ | ⟨_, hj, ⟨_, hg⟩, rfl⟩; exact (hD hp).elim; exact ⟨hj, hg⟩⟩
      rw [hEq]
      exact (isFSigma_of_rel_open hCantor (hold_fSigma j)
          ((hD_old_open j r).inter (((hf_old j).comp fun h => h r).isClopen_fiber a).isOpen)).union
        (isFSigma_of_rel_closed (hold_fSigma j)
          ((hD_old_open j r).isClosed_compl.inter (((hg_old j).comp fun h => h r).isClopen_fiber a).isClosed))
    let hitOld (m : ℕ) (j : Fin 3) : Set V :=
      {x : V | ∃ hx : x ∈ stayAux (m + 1) r, (stayMap (m + 1) ⟨x, hx⟩).1 ∈ old j}
    have hHit_fSigma : ∀ (m : ℕ) (j : Fin 3), IsFSigma (hitOld m j) := fun m j => by
      let fHit : stayAux (m + 1) r → V := fun x => (stayMap (m + 1) x).1
      have hc : Continuous fHit := continuous_fst.comp (hstay_cont (m + 1))
      have hImg : hitOld m j = Subtype.val '' (fHit ⁻¹' old j) := by
        ext x; simp [hitOld, fHit, Set.mem_image]
      rw [hImg]
      fin_cases j
      · exact isFSigma_of_rel_closed (IsFSigma.of_isClosed (hstay_cl (m + 1)).isClosed) (hold0_cl.preimage hc)
      · exact isFSigma_of_rel_closed (IsFSigma.of_isClosed (hstay_cl (m + 1)).isClosed) (hold1_cl.preimage hc)
      · exact isFSigma_of_rel_open hCantor (IsFSigma.of_isClosed (hstay_cl (m + 1)).isClosed) (hold2_op.preimage hc)
    have hHit_piece : ∀ (m : ℕ) (j : Fin 3), IsFSigma (hitOld m j ∩ {x : V | cbInst x r = a}) := fun m j => by
      have hD_iter : ∀ (t : ℕ) (p q : V × Fin k), iterPred t p = some q → (p ∈ D ↔ q ∈ D) := by
        intro t; induction t with
        | zero => intro p q h; simp [iterPred] at h; rw [h]
        | succ t iht =>
          intro p q h; rw [hiter_succ] at h
          cases hp : iterPred t p with
          | none => rw [hp] at h; cases h
          | some p' => rw [hp] at h; exact (iht p p' hp).trans (hD_pred p' q h)
      have hHit_sub_aux : hitOld m j ⊆ aux := fun x ⟨hx, _⟩ => by
        obtain ⟨q, hq, hqA⟩ := hx 0 (Nat.zero_lt_succ m)
        simp [iterPred] at hq; rw [← hq] at hqA; exact hqA
      have hHit_D_open : IsOpen {x : hitOld m j | (x.1, r) ∈ D} := by
        let toOld : hitOld m j → old j × Fin k := fun x =>
          (⟨(stayMap (m + 1) ⟨x.1, x.2.1⟩).1, x.2.2⟩, (stayMap (m + 1) ⟨x.1, x.2.1⟩).2)
        have htoOld_cont : Continuous toOld :=
          (Continuous.subtype_mk (continuous_fst.comp ((hstay_cont (m + 1)).comp
            (Continuous.subtype_mk continuous_subtypeVal _))) _).prodMk
            (continuous_snd.comp ((hstay_cont (m + 1)).comp (Continuous.subtype_mk continuous_subtypeVal _)))
        have hD_prod_open : IsOpen {z : old j × Fin k | (z.1.1, z.2) ∈ D} := by
          have hEq : {z : old j × Fin k | (z.1.1, z.2) ∈ D} =
              ⋃ r' : Fin k, ({y : old j | (y.1, r') ∈ D} ×ˢ ({r'} : Set (Fin k))) := by
            ext ⟨y, r'⟩; simp [Set.mem_iUnion]
          rw [hEq]
          exact isOpen_iUnion fun r' => (hD_old_open j r').prod (isOpen_discrete _)
        have hpre : {x : hitOld m j | (x.1, r) ∈ D} = toOld ⁻¹' {z : old j × Fin k | (z.1.1, z.2) ∈ D} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, toOld]
          exact hD_iter (m + 1) (x.1, r) (stayMap (m + 1) ⟨x.1, x.2.1⟩) (hstay_spec (m + 1) ⟨x.1, x.2.1⟩)
        rw [hpre]; exact hD_prod_open.preimage htoOld_cont
      have hincAux : Continuous (fun x : hitOld m j => (⟨x.1, hHit_sub_aux x.2⟩ : aux)) :=
        Continuous.subtype_mk continuous_subtypeVal _
      have hf_hit : IsLocallyConstant (fun x : hitOld m j => f x.1 r) :=
        (hf_aux.comp fun h => h r).comp_continuous hincAux
      have hg_hit : IsLocallyConstant (fun x : hitOld m j => gInst x.1 r) :=
        (hg_aux.comp fun h => h r).comp_continuous hincAux
      have hEq : hitOld m j ∩ {x : V | cbInst x r = a} =
          Subtype.val '' ({x : hitOld m j | (x.1, r) ∈ D} ∩ {x : hitOld m j | f x.1 r = a}) ∪
          Subtype.val '' ({x : hitOld m j | (x.1, r) ∉ D} ∩ {x : hitOld m j | gInst x.1 r = a}) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Subtype.exists]
        by_cases hD : (x, r) ∈ D
        · simp only [cbInst, hD, ↓reduceIte]
          exact ⟨fun ⟨hh, hf⟩ => Or.inl ⟨x, hh, ⟨hD, hf⟩, rfl⟩,
            fun h => by rcases h with ⟨_, hh, ⟨_, hf⟩, rfl⟩ | ⟨_, _, ⟨hn, _⟩, rfl⟩; exact ⟨hh, hf⟩; exact (hn hD).elim⟩
        · simp only [cbInst, hD, ↓reduceIte]
          exact ⟨fun ⟨hh, hg⟩ => Or.inr ⟨x, hh, ⟨hD, hg⟩, rfl⟩,
            fun h => by rcases h with ⟨_, _, ⟨hp, _⟩, rfl⟩ | ⟨_, hh, ⟨_, hg⟩, rfl⟩; exact (hD hp).elim; exact ⟨hh, hg⟩⟩
      rw [hEq]
      exact (isFSigma_of_rel_open hCantor (hHit_fSigma m j)
          (hHit_D_open.inter (hf_hit.isClopen_fiber a).isOpen)).union
        (isFSigma_of_rel_closed (hHit_fSigma m j)
          (hHit_D_open.isClosed_compl.inter (hg_hit.isClopen_fiber a).isClosed))
    let neverOld : Set V := ⋂ m : ℕ, stayAux (m + 1) r
    have hNever_closed : IsClosed neverOld := isClosed_iInter fun m => (hstay_cl (m + 1)).isClosed
    have hNever_sub_aux : neverOld ⊆ aux := fun x hx => by
      have h1 := Set.mem_iInter.mp hx 0
      obtain ⟨q, hq, hqA⟩ := h1 0 (Nat.zero_lt_succ 0)
      simp [iterPred] at hq; rw [← hq] at hqA; exact hqA
    have hNever_notD : ∀ x ∈ neverOld, (x, r) ∉ D := fun x hx ⟨n, q, hqn, hnone, _⟩ => by
      have h1 := Set.mem_iInter.mp hx n
      obtain ⟨q', hq', hqA⟩ := h1 n (Nat.lt_succ_self n)
      rw [hqn] at hq'; injection hq' with hEq; subst hEq
      have hsome := hpred_aux_isSome q hqA
      rw [hnone] at hsome; cases hsome
    have hNever_piece : IsFSigma (neverOld ∩ {x : V | cbInst x r = a}) := by
      have hincAux : Continuous (fun x : neverOld => (⟨x.1, hNever_sub_aux x.2⟩ : aux)) :=
        Continuous.subtype_mk continuous_subtypeVal _
      have hg_nev : IsLocallyConstant (fun x : neverOld => gInst x.1 r) :=
        (hg_aux.comp fun h => h r).comp_continuous hincAux
      have hEq : neverOld ∩ {x : V | cbInst x r = a} = Subtype.val '' {x : neverOld | gInst x.1 r = a} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨hn, hcb⟩
          have hnotD := hNever_notD x hn
          simp only [cbInst, hnotD, ↓reduceIte] at hcb
          exact ⟨x, hn, hcb, rfl⟩
        · rintro ⟨y, hn, hg, rfl⟩
          exact ⟨hn, by simp [cbInst, hNever_notD y hn, hg]⟩
      rw [hEq]
      exact isFSigma_of_rel_closed (IsFSigma.of_isClosed hNever_closed) (hg_nev.isClopen_fiber a).isClosed
    have hCover : {x : V | cbInst x r = a} =
        (⋃ j : Fin 3, old j ∩ {x : V | cbInst x r = a}) ∪
        (⋃ p : ℕ × Fin 3, hitOld p.1 p.2 ∩ {x : V | cbInst x r = a}) ∪
        (neverOld ∩ {x : V | cbInst x r = a}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hcb
        rcases hcover x with ⟨j, hj⟩ | haux
        · exact Or.inl (Or.inl ⟨j, hj, hcb⟩)
        · by_cases hnev : x ∈ neverOld
          · exact Or.inr ⟨hnev, hcb⟩
          · have hex_not : ∃ n : ℕ, x ∉ stayAux (n + 1) r := by
              by_contra hall; push Not at hall; exact hnev (Set.mem_iInter.mpr hall)
            let n0 := Nat.find hex_not
            have hn0_not : x ∉ stayAux (n0 + 1) r := Nat.find_spec hex_not
            have hstay1 : x ∈ stayAux 1 r := fun t ht => by
              have ht0 : t = 0 := by omega
              subst ht0; exact ⟨(x, r), rfl, haux⟩
            have hn0_pos : 0 < n0 := by
              by_contra h0; have : n0 = 0 := by omega
              rw [this] at hn0_not; exact hn0_not hstay1
            have hn0_prev : x ∈ stayAux n0 r := by
              have hlt : n0 - 1 < n0 := by omega
              have hprev := Nat.find_min hex_not hlt
              push Not at hprev
              rwa [show n0 - 1 + 1 = n0 by omega] at hprev
            have hnotA : (stayMap n0 ⟨x, hn0_prev⟩).1 ∉ aux := fun hqA => by
              apply hn0_not; intro t ht
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · exact hn0_prev t hlt
              · exact ⟨stayMap n0 ⟨x, hn0_prev⟩, hstay_spec n0 ⟨x, hn0_prev⟩, hqA⟩
            rcases hcover (stayMap n0 ⟨x, hn0_prev⟩).1 with ⟨j, hj⟩ | hA
            · refine Or.inl (Or.inr ⟨(n0 - 1, j), ?_, hcb⟩)
              have hEqN : n0 - 1 + 1 = n0 := by omega
              refine ⟨hEqN.symm ▸ hn0_prev, ?_⟩
              have hcast : ∀ a b, a = b → ∀ (ha : x ∈ stayAux a r) (hb : x ∈ stayAux b r),
                  stayMap a ⟨x, ha⟩ = stayMap b ⟨x, hb⟩ := by rintro _ _ rfl _ _; rfl
              rw [hcast (n0 - 1 + 1) n0 hEqN _ hn0_prev]; exact hj
            · exact (hnotA hA).elim
      · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, h⟩) <;> exact h
    rw [hCover]
    exact ((IsFSigma.iUnion hOld_piece).union (IsFSigma.iUnion fun (p : ℕ × Fin 3) => hHit_piece p.1 p.2)).union hNever_piece
  refine ⟨cbInst, hcb_perf, baireOne_of_fSigma_fibers hCantor.clopenBasis fun v => ?_⟩
  have hpre : cbInst ⁻¹' {v} = ⋂ r : Fin k, {x : V | cbInst x r = v r} := by
    ext x; simp [funext_iff]
  rw [hpre]
  have hfSigma_fin : ∀ (s : Finset (Fin k)), IsFSigma (⋂ r ∈ s, {x : V | cbInst x r = v r}) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]; exact IsFSigma.of_isClosed isClosed_univ
    | insert r s hr ih =>
      rw [Finset.set_biInter_insert]
      exact (hfib_r r (v r)).inter ih
  have hEq : (⋂ r : Fin k, {x : V | cbInst x r = v r}) = ⋂ r ∈ (Finset.univ : Finset (Fin k)), {x : V | cbInst x r = v r} := by
    ext x; simp
  rw [hEq]
  exact hfSigma_fin Finset.univ


end BaireOneAttainment
end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
