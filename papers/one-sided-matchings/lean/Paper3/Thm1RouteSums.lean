import Paper3.Thm1Routes

/-!
# Paper 3, §8.1: Vertex-sum evaluation formulas for auxiliary route loads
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

/-- Evaluate `∑ i, ∑ p, alphaCellLoad p.1 p.2 (wt p) x i` on every summand of `AssembledV`! -/
theorem sum_alpha_eval (wt : ColClass d hd → GBox g → ℕ)
    (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), ∑ p : ColClass d hd × GBox g, alphaCellLoad hd hm AF p.1 p.2 (wt p.1 p.2) x i) =
    match x with
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr tR0))) =>
        wt ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tR0, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tR0).1⟩ (visBoxZero g)
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl tJ0))) =>
        wt ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tJ0).1⟩
          (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0)
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr tJ1))) =>
        wt ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tJ1, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tJ1).1⟩
          (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1)
    | _ => 0 := by
  rw [Finset.sum_comm]
  dsimp only [alphaCellLoad]
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · -- `R₀`
    let p0 : ColClass d hd × GBox g :=
      (⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tR0, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tR0).1⟩, visBoxZero g)
    rw [Finset.sum_eq_single p0]
    · exact sum_matchingLoad_of_mem_dom _ _ _ _ (by simp only [p0, ↓reduceIte]; exact Or.inl ⟨tR0, rfl, rfl⟩)
    · intro p _ hp
      refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, _, h⟩; cases h)
      split_ifs with hz
      · rintro (⟨t', ht', hEq⟩ | ⟨_, _, hEq⟩)
        · have htt : t' = tR0 := (embR0 ..).inj hEq; subst htt
          exact hp (Prod.ext (Subtype.ext ht'.symm) hz)
        · cases hEq
      · rintro ⟨_, _, hEq⟩; cases hEq
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- `J₀`
    let p0 : ColClass d hd × GBox g :=
      (⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tJ0).1⟩,
       theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0)
    rw [Finset.sum_eq_single p0]
    · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_
      split_ifs
      · exact Or.inr ⟨tJ0, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨tJ0, ⟨rfl, rfl⟩, rfl⟩
    · intro p _ hp
      refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, _, h⟩; cases h)
      split_ifs with hz
      · rintro (⟨_, _, hEq⟩ | ⟨t', ht', hEq⟩)
        · cases hEq
        · have htt : t' = tJ0 := (embJ0 ..).inj hEq; subst htt
          exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
      · rintro ⟨t', ht', hEq⟩
        have htt : t' = tJ0 := (embJ0 ..).inj hEq; subst htt
        exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- `J₁`
    let p0 : ColClass d hd × GBox g :=
      (⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tJ1, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tJ1).1⟩,
       theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1)
    rw [Finset.sum_eq_single p0]
    · exact sum_matchingLoad_of_mem_rng _
        ((AF.G.sideSet_disjoint false).mono (alphaCell_dom_sub hd hm AF p0.1 p0.2) (alphaCell_rng_sub hd hm AF p0.1 p0.2))
        _ _ _ ⟨tJ1, ⟨rfl, rfl⟩, rfl⟩
    · intro p _ hp
      refine sum_matchingLoad_of_notMem _ _ _ _
        (by split_ifs
            · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
            · rintro ⟨_, _, h⟩; cases h) ?_
      rintro ⟨t', ht', hEq⟩
      have htt : t' = tJ1 := (embJ1 ..).inj hEq; subst htt
      exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)
  · exact Finset.sum_eq_zero fun p _ => sum_matchingLoad_of_notMem _ _ _ _
      (by split_ifs
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · rintro ⟨_, _, h⟩; cases h)
      (by rintro ⟨_, _, h⟩; cases h)

/-- Helper: evaluate `∑ i, term0Load w x i` on every summand! -/
theorem sum_term0Load_eval (w : Theta0 hd hm aT0 aT1 aU0 aU1 g → ℕ)
    (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), term0Load hd hm AF w x i) =
    match x with
    | Sum.inl (Sum.inl (Sum.inl xT0)) =>
        if h : xT0 ∈ termSetT hd hm aT0 aT1 g false then w (Sum.inl ⟨xT0, h⟩) else 0
    | Sum.inl (Sum.inr (Sum.inl xU0)) =>
        if h : xU0 ∈ termSetU hd hm aU0 aU1 g false then w (Sum.inr ⟨xU0, h⟩) else 0
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl tR1))) => w tR1
    | _ => 0 := by
  let e0 := embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  have hdj : Disjoint (Set.range e0.toFun) (Set.range e1.toFun) :=
    (AF.G.sideSet_disjoint false).mono (term0Load_dom_sub hd hm AF) (term0Load_rng_sub hd hm AF)
  dsimp only [term0Load]
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · by_cases h : xT0 ∈ termSetT hd hm aT0 aT1 g false
    · simp only [h, ↓reduceDIte]
      have hmem : (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0 ∈ Set.range e0.toFun :=
        ⟨Sum.inl ⟨xT0, h⟩, rfl⟩
      refine (sum_matchingLoad_of_mem_dom _ _ _ _ hmem).trans ?_
      congr 1; apply e0.homeoRange.injective; rw [e0.homeoRange.apply_symm_apply]; rfl
    · simp only [h, ↓reduceDIte]
      refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, h'⟩; cases h')
      rintro ⟨⟨a, ha⟩ | ⟨a, ha⟩, hEq⟩
      · exact h ((embT0 ..).inj hEq ▸ ha)
      · cases hEq
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · by_cases h : xU0 ∈ termSetU hd hm aU0 aU1 g false
    · simp only [h, ↓reduceDIte]
      have hmem : (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0 ∈ Set.range e0.toFun :=
        ⟨Sum.inr ⟨xU0, h⟩, rfl⟩
      refine (sum_matchingLoad_of_mem_dom _ _ _ _ hmem).trans ?_
      congr 1; apply e0.homeoRange.injective; rw [e0.homeoRange.apply_symm_apply]; rfl
    · simp only [h, ↓reduceDIte]
      refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, h'⟩; cases h')
      rintro ⟨⟨a, ha⟩ | ⟨a, ha⟩, hEq⟩
      · cases hEq
      · exact h ((embU0 ..).inj hEq ▸ ha)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · have hmem : e1.toFun tR1 ∈ Set.range e1.toFun := ⟨tR1, rfl⟩
    refine (sum_matchingLoad_of_mem_rng _ hdj _ _ _ hmem).trans ?_
    congr 1
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]
    apply e1.homeoRange.injective; rw [e1.homeoRange.apply_symm_apply]; rfl
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h) (by rintro ⟨_, h⟩; cases h)

/-- Helper: evaluate `∑ i, term1Load w x i` on every summand! -/
theorem sum_term1Load_eval (w : Theta1 hd hm aT0 aT1 aU0 aU1 g → ℕ)
    (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), term1Load hd hm AF w x i) =
    match x with
    | Sum.inl (Sum.inl (Sum.inr xT1)) =>
        if h : xT1 ∈ termSetT hd hm aT0 aT1 g true then w (Sum.inl ⟨xT1, h⟩) else 0
    | Sum.inl (Sum.inr (Sum.inr xU1)) =>
        if h : xU1 ∈ termSetU hd hm aU0 aU1 g true then w (Sum.inr ⟨xU1, h⟩) else 0
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr tR0))) => w tR0
    | _ => 0 := by
  let e0 := embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  have hdj : Disjoint (Set.range e0.toFun) (Set.range e1.toFun) :=
    (AF.G.sideSet_disjoint false).mono (term1Load_dom_sub hd hm AF) (term1Load_rng_sub hd hm AF)
  dsimp only [term1Load]
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · by_cases h : xT1 ∈ termSetT hd hm aT0 aT1 g true
    · simp only [h, ↓reduceDIte]
      have hmem : (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1 ∈ Set.range e1.toFun :=
        ⟨Sum.inl ⟨xT1, h⟩, rfl⟩
      refine (sum_matchingLoad_of_mem_rng _ hdj _ _ _ hmem).trans ?_
      congr 1
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]
      apply e1.homeoRange.injective; rw [e1.homeoRange.apply_symm_apply]; rfl
    · simp only [h, ↓reduceDIte]
      refine sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h'⟩; cases h') ?_
      rintro ⟨⟨a, ha⟩ | ⟨a, ha⟩, hEq⟩
      · exact h ((embT1 ..).inj hEq ▸ ha)
      · cases hEq
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · by_cases h : xU1 ∈ termSetU hd hm aU0 aU1 g true
    · simp only [h, ↓reduceDIte]
      have hmem : (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1 ∈ Set.range e1.toFun :=
        ⟨Sum.inr ⟨xU1, h⟩, rfl⟩
      refine (sum_matchingLoad_of_mem_rng _ hdj _ _ _ hmem).trans ?_
      congr 1
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]
      apply e1.homeoRange.injective; rw [e1.homeoRange.apply_symm_apply]; rfl
    · simp only [h, ↓reduceDIte]
      refine sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h'⟩; cases h') ?_
      rintro ⟨⟨a, ha⟩ | ⟨a, ha⟩, hEq⟩
      · cases hEq
      · exact h ((embU1 ..).inj hEq ▸ ha)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · have hmem : e0.toFun tR0 ∈ Set.range e0.toFun := ⟨tR0, rfl⟩
    refine (sum_matchingLoad_of_mem_dom _ _ _ _ hmem).trans ?_
    congr 1; apply e0.homeoRange.injective; rw [e0.homeoRange.apply_symm_apply]; rfl
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _
      (by rintro ⟨_, h⟩; cases h) (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, h⟩ <;> cases h)

/-- Helper: evaluate `∑ i, qIdLoad k x i` on every summand! -/
theorem sum_qIdLoad_eval (k : ℕ) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), qIdLoad hd hm AF k x i) =
    match x with
    | Sum.inr (Sum.inr _) => k
    | _ => 0 := by
  dsimp only [qIdLoad]
  have hqdj : Disjoint (Set.range (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun)
      (Set.range (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_; exact ⟨q0, rfl⟩
  · refine sum_matchingLoad_of_mem_rng _ hqdj _ _ _ ?_; exact ⟨q1, rfl⟩

/-- Helper: evaluate `∑ i, betaLoad k x i` on every summand! -/
theorem sum_betaLoad_eval (k : ℕ) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), betaLoad hd hm AF k x i) =
    match x with
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => k
    | Sum.inr (Sum.inr (Sum.inl _)) => k
    | _ => 0 := by
  dsimp only [betaLoad]
  have hbdj : Disjoint ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
      (((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 ∪
       ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_mem_rng _ hbdj _ _ _ (Or.inl ⟨tR1, rfl⟩)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · exact sum_matchingLoad_of_mem_rng _ hbdj _ _ _ (Or.inr ⟨tJ1, rfl⟩)
  · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_; exact ⟨q0, rfl⟩
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h)

/-- Helper: evaluate `∑ i, gammaLoad k x i` on every summand! -/
theorem sum_gammaLoad_eval (k : ℕ) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∑ i : Fin (d + 1), gammaLoad hd hm AF k x i) =
    match x with
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => k
    | Sum.inr (Sum.inr (Sum.inr _)) => k
    | _ => 0 := by
  dsimp only [gammaLoad]
  have hgdj : Disjoint ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1
      ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_; exact ⟨tJ0, rfl⟩
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
  · refine sum_matchingLoad_of_mem_rng _ hgdj _ _ _ ?_; exact ⟨q1, rfl⟩


end SpectraVerification
end Theorem1
end Paper3
