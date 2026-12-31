import Paper3.Thm1OneSided

/-!
# Paper 3, §8.2: Verification of the clopen perfect spectrum (`gen_mem_clopenPerfect`, `clopenPerfect_eq`)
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

/-! ### 4. §8.2 Verification of `C(G) = M` -/

/-- **§8.2 (positive)**: Every generator `g q` lies in `AF.G.clopenPerfect`! -/
theorem gen_mem_clopenPerfect (q : Fin d) : g q ∈ AF.G.clopenPerfect := by
  let oldG := combineOldLoads hd hm AF
    (coordLoadT hd hm (a0 := aT0) (a1 := aT1) (g := g) (i := false) (Sum.inr (Sum.inr q)))
    (coordLoadT hd hm (a0 := aT0) (a1 := aT1) (g := g) (i := true) (Sum.inr (Sum.inr q)))
    (coordLoadU hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := false) (Sum.inr (Sum.inr q)))
    (coordLoadU hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := true) (Sum.inr (Sum.inr q)))
  let t0G := term0Load hd hm AF (fun t => (theta0Deficit hd hm aT0 aT1 aU0 aU1 g t q).1)
  let t1G := term1Load hd hm AF (fun t => (theta1Deficit hd hm aT0 aT1 aU0 aU1 g t q).1)
  let rj0G : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
    fun x i => ∑ p : ColClass d hd × GBox g, rj0CellLoad hd hm AF p.1 p.2 (g q - (p.2 q).1) x i
  let rj1G : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
    fun x i => ∑ p : ColClass d hd × GBox g, rj1CellLoad hd hm AF p.1 p.2 (g q - (p.2 q).1) x i
  let alpG : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
    fun x i => ∑ p : ColClass d hd × GBox g, alphaCellLoad hd hm AF p.1 p.2 (p.2 q).1 x i
  let qG := qIdLoad hd hm AF (g q)
  let ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
    fun x i => oldG x i + t0G x i + t1G x i + rj0G x i + rj1G x i + alpG x i + qG x i
  -- Evaluate `rj0G` and `rj1G` sums on every summand:
  have hrj0_eval : ∀ x, (∑ i : Fin (d + 1), rj0G x i) =
      match x with
      | Sum.inr (Sum.inl (Sum.inl (Sum.inl tR1))) => g q - (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1 q).1
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl tJ0))) => g q - (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0 q).1
      | _ => 0 := fun x => by
    simp only [rj0G]; rw [Finset.sum_comm]
    dsimp only [rj0CellLoad]
    have hdj (p : ColClass d hd × GBox g) :
        Disjoint ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g p.1 p.2)).1
          ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g p.1 p.2)).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · let p0 : ColClass d hd × GBox g :=
        (⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tR1, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tR1).1⟩,
         theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1)
      rw [Finset.sum_eq_single p0]
      · exact sum_matchingLoad_of_mem_rng _ (hdj p0) _ _ _ ⟨tR1, ⟨rfl, rfl⟩, rfl⟩
      · intro p _ hp
        refine sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) ?_
        rintro ⟨t', ht', hEq⟩; have htt := (embR1 ..).inj hEq; subst htt
        exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · let p0 : ColClass d hd × GBox g :=
        (⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tJ0).1⟩,
         theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0)
      rw [Finset.sum_eq_single p0]
      · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_; exact ⟨tJ0, ⟨rfl, rfl⟩, rfl⟩
      · intro p _ hp
        refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, _, h⟩; cases h)
        rintro ⟨t', ht', hEq⟩; have htt := (embJ0 ..).inj hEq; subst htt
        exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
  have hrj1_eval : ∀ x, (∑ i : Fin (d + 1), rj1G x i) =
      match x with
      | Sum.inr (Sum.inl (Sum.inl (Sum.inr tR0))) => g q - (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0 q).1
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr tJ1))) => g q - (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1 q).1
      | _ => 0 := fun x => by
    simp only [rj1G]; rw [Finset.sum_comm]
    dsimp only [rj1CellLoad]
    have hdj (p : ColClass d hd × GBox g) :
        Disjoint ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g p.1 p.2)).1
          ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g p.1 p.2)).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · let p0 : ColClass d hd × GBox g :=
        (⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tR0, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tR0).1⟩,
         theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0)
      rw [Finset.sum_eq_single p0]
      · refine sum_matchingLoad_of_mem_dom _ _ _ _ ?_; exact ⟨tR0, ⟨rfl, rfl⟩, rfl⟩
      · intro p _ hp
        refine sum_matchingLoad_of_notMem _ _ _ _ ?_ (by rintro ⟨_, _, h⟩; cases h)
        rintro ⟨t', ht', hEq⟩; have htt := (embR0 ..).inj hEq; subst htt
        exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · let p0 : ColClass d hd × GBox g :=
        (⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tJ1, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tJ1).1⟩,
         theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1)
      rw [Finset.sum_eq_single p0]
      · exact sum_matchingLoad_of_mem_rng _ (hdj p0) _ _ _ ⟨tJ1, ⟨rfl, rfl⟩, rfl⟩
      · intro p _ hp
        refine sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) ?_
        rintro ⟨t', ht', hEq⟩; have htt := (embJ1 ..).inj hEq; subst htt
        exact hp (Prod.ext (Subtype.ext ht'.1.symm) ht'.2.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
    · exact Finset.sum_eq_zero fun _ _ => sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases h)
  rw [AF.G.mem_clopenPerfect_iff_load]
  refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
  · -- `ValidLoad ℓ`
    exact validLoad_add (validLoad_add (validLoad_add (validLoad_add (validLoad_add (validLoad_add
      (combineOldLoads_valid hd hm AF
        (coordLoadT_valid hd hm _) (coordLoadT_valid hd hm _)
        (coordLoadU_valid hd hm _) (coordLoadU_valid hd hm _))
      (term0Load_valid hd hm AF _)) (term1Load_valid hd hm AF _))
      (validLoad_sum Finset.univ _ fun p _ => rj0CellLoad_valid hd hm AF p.1 p.2 _))
      (validLoad_sum Finset.univ _ fun p _ => rj1CellLoad_valid hd hm AF p.1 p.2 _))
      (validLoad_sum Finset.univ _ fun p _ => alphaCellLoad_valid hd hm AF p.1 p.2 _))
      (qIdLoad_valid hd hm AF (g q))
  · -- Exact sum `= g q` at EVERY vertex `x`!
    intro x
    simp only [ℓ, Finset.sum_add_distrib, hrj0_eval, hrj1_eval]
    rw [sum_term0Load_eval, sum_term1Load_eval, sum_alpha_eval hd hm AF (fun _ z => (z q).1) x]
    have hold_aux : ∀ aux, ∑ c, oldG (Sum.inr aux) c = 0 := fun aux => by
      dsimp only [oldG, combineOldLoads]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [embedOldLoad_apply_notMem (embT0 ..) _ (x := Sum.inr aux) (fun _ h => by cases h),
          embedOldLoad_apply_notMem (embT1 ..) _ (x := Sum.inr aux) (fun _ h => by cases h),
          embedOldLoad_apply_notMem (embU0 ..) _ (x := Sum.inr aux) (fun _ h => by cases h),
          embedOldLoad_apply_notMem (embU1 ..) _ (x := Sum.inr aux) (fun _ h => by cases h)]; rfl
    have hq_eval : ∀ y, ∑ c, qG y c = match y with | Sum.inr (Sum.inr _) => g q | _ => 0 :=
      sum_qIdLoad_eval hd hm AF (g q)
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
    · -- `T₀`
      have hold : ∑ c, oldG (Sum.inl (Sum.inl (Sum.inl xT0))) c = starVisSum
          ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt xT0.1.1 RWord.nil) (Sum.inr (Sum.inr q)) := by
        change ∑ c, oldG ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = _
        dsimp only [oldG, combineOldLoads]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (sum_coordLoadT_eq_starVisSum hd hm (Sum.inr (Sum.inr q)) xT0)
        rw [embedOldLoad_apply_mem (embT0 ..),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      have hq0 : ∑ c, qG (Sum.inl (Sum.inl (Sum.inl xT0))) c = 0 := by
        dsimp only [qG, qIdLoad]
        exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      rw [hold, hq0]
      have hst := xT0.2.1.2.2.2.2 RWord.nil xT0.2.1.1
      by_cases htm : xT0 ∈ termSetT hd hm aT0 aT1 g false
      · have hle := hst.2.2.2.2.2 htm (Sum.inr (Sum.inr q))
        simp only [ThreeTotal, visTotal] at hle
        simp only [htm, ↓reduceDIte, theta0Deficit, termDeficit, add_zero]
        omega
      · have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT0.1.1 RWord.nil).2.1.2; have : (xT0.1.1 RWord.nil).2.1.1 ≠ 2 * m := htm; omega
        simp only [htm, ↓reduceDIte, add_zero]
        exact (hst.2.2.2.2.1 hnt).1 q
    · -- `T₁`
      have hold : ∑ c, oldG (Sum.inl (Sum.inl (Sum.inr xT1))) c = starVisSum
          ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt xT1.1.1 RWord.nil) (Sum.inr (Sum.inr q)) := by
        change ∑ c, oldG ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = _
        dsimp only [oldG, combineOldLoads]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (sum_coordLoadT_eq_starVisSum hd hm (Sum.inr (Sum.inr q)) xT1)
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embT1 ..),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      have hq0 : ∑ c, qG (Sum.inl (Sum.inl (Sum.inr xT1))) c = 0 := by
        dsimp only [qG, qIdLoad]
        exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      rw [hold, hq0]
      have hst := xT1.2.1.2.2.2.2 RWord.nil xT1.2.1.1
      by_cases htm : xT1 ∈ termSetT hd hm aT0 aT1 g true
      · have hle := hst.2.2.2.2.2 htm (Sum.inr (Sum.inr q))
        simp only [ThreeTotal, visTotal] at hle
        simp only [htm, ↓reduceDIte, theta1Deficit, termDeficit, add_zero]
        omega
      · have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT1.1.1 RWord.nil).2.1.2; have : (xT1.1.1 RWord.nil).2.1.1 ≠ 2 * m := htm; omega
        simp only [htm, ↓reduceDIte, add_zero]
        exact (hst.2.2.2.2.1 hnt).1 q
    · -- `U₀`
      have hold : ∑ c, oldG (Sum.inl (Sum.inr (Sum.inl xU0))) c = starVisSum
          ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
            ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt xU0.1.1 RWord.nil)) (Sum.inr (Sum.inr q)) := by
        change ∑ c, oldG ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = _
        dsimp only [oldG, combineOldLoads]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (sum_coordLoadU_eq_starVisSum hd hm (Sum.inr (Sum.inr q)) xU0)
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU0 ..),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      have hq0 : ∑ c, qG (Sum.inl (Sum.inr (Sum.inl xU0))) c = 0 := by
        dsimp only [qG, qIdLoad]
        exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      rw [hold, hq0]
      have hst := (xU0.2.1.2.2.2.2 RWord.nil xU0.2.1.1).1
      by_cases htm : xU0 ∈ termSetU hd hm aU0 aU1 g false
      · have hle := hst.2.2.2.2.2 htm (Sum.inr (Sum.inr q))
        simp only [ThreeTotal, visTotal] at hle
        simp only [htm, ↓reduceDIte, theta0Deficit, termDeficit, add_zero]
        omega
      · have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU0.1.1 RWord.nil).2.1.2; have : (xU0.1.1 RWord.nil).2.1.1 ≠ 2 * m := htm; omega
        simp only [htm, ↓reduceDIte, add_zero]
        exact (hst.2.2.2.2.1 hnt).1 q
    · -- `U₁`
      have hold : ∑ c, oldG (Sum.inl (Sum.inr (Sum.inr xU1))) c = starVisSum
          ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
            ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt xU1.1.1 RWord.nil)) (Sum.inr (Sum.inr q)) := by
        change ∑ c, oldG ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = _
        dsimp only [oldG, combineOldLoads]
        refine (Finset.sum_congr rfl fun c _ => ?_).trans (sum_coordLoadU_eq_starVisSum hd hm (Sum.inr (Sum.inr q)) xU1)
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU1 ..)]; omega
      have hq0 : ∑ c, qG (Sum.inl (Sum.inr (Sum.inr xU1))) c = 0 := by
        dsimp only [qG, qIdLoad]
        exact sum_matchingLoad_of_notMem _ _ _ _ (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
      rw [hold, hq0]
      have hst := (xU1.2.1.2.2.2.2 RWord.nil xU1.2.1.1).1
      by_cases htm : xU1 ∈ termSetU hd hm aU0 aU1 g true
      · have hle := hst.2.2.2.2.2 htm (Sum.inr (Sum.inr q))
        simp only [ThreeTotal, visTotal] at hle
        simp only [htm, ↓reduceDIte, theta1Deficit, termDeficit, add_zero]
        omega
      · have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU1.1.1 RWord.nil).2.1.2; have : (xU1.1.1 RWord.nil).2.1.1 ≠ 2 * m := htm; omega
        simp only [htm, ↓reduceDIte, add_zero]
        exact (hst.2.2.2.2.1 hnt).1 q
    · -- `R₁`: `z_q + (g_q - z_q) = g_q`
      rw [hold_aux, hq_eval]; dsimp only
      have hle : (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1 q).1 ≤ g q :=
        Nat.le_of_lt_succ (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tR1 q).2
      omega
    · -- `R₀`: `z_q + (g_q - z_q) + 0 = g_q`
      rw [hold_aux, hq_eval]; dsimp only
      have hle : (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0 q).1 ≤ g q :=
        Nat.le_of_lt_succ (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0 q).2
      have hz0 : ((visBoxZero g) q).1 = 0 := rfl
      omega
    · -- `J₀`: `(g_q - z_q) + z_q = g_q`
      rw [hold_aux, hq_eval]; dsimp only
      have hle : (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0 q).1 ≤ g q :=
        Nat.le_of_lt_succ (theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0 q).2
      omega
    · -- `J₁`: `(g_q - z_q) + z_q = g_q`
      rw [hold_aux, hq_eval]; dsimp only
      have hle : (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1 q).1 ≤ g q :=
        Nat.le_of_lt_succ (theta1Deficit hd hm aT0 aT1 aU0 aU1 g tJ1 q).2
      omega
    · -- `Q₀`: `g_q`
      rw [hold_aux, hq_eval]; dsimp only; omega
    · -- `Q₁`: `g_q`
      rw [hold_aux, hq_eval]; dsimp only; omega
  · -- `IsLocallyConstant ℓ`
    exact locallyConstant_add_load (locallyConstant_add_load (locallyConstant_add_load
      (locallyConstant_add_load (locallyConstant_add_load (locallyConstant_add_load
        (combineOldLoads_lc hd hm AF (coordLoadT_lc hd hm _) (coordLoadT_lc hd hm _)
          (coordLoadU_lc hd hm _) (coordLoadU_lc hd hm _))
        (term0Load_lc hd hm AF (((IsLocallyConstant.iff_continuous _).mpr
          (continuous_theta0Deficit hd hm aT0 aT1 aU0 aU1 g)).comp fun z => (z q).1)))
        (term1Load_lc hd hm AF (((IsLocallyConstant.iff_continuous _).mpr
          (continuous_theta1Deficit hd hm aT0 aT1 aU0 aU1 g)).comp fun z => (z q).1)))
        (locallyConstant_sum_load Finset.univ _ fun p _ => rj0CellLoad_lc hd hm AF p.1 p.2 _))
        (locallyConstant_sum_load Finset.univ _ fun p _ => rj1CellLoad_lc hd hm AF p.1 p.2 _))
        (locallyConstant_sum_load Finset.univ _ fun p _ => alphaCellLoad_lc hd hm AF p.1 p.2 _))
      (qIdLoad_lc hd hm AF (g q))

/-- **§8.2**: `C(G) = M` on the assembled forest! -/
theorem clopenPerfect_eq {M : AddSubmonoid ℕ} (hdM : d ∈ M)
    (AFg : AssembledForest hd hm aT0 aT1 aU0 aU1 (genVec d M)) :
    AFg.G.clopenPerfect = (M : Set ℕ) := by
  have hcl : AddSubmonoid.closure (insert d (Set.range (genVec d M))) = M :=
    closure_genVec_eq (by omega) hdM
  ext k
  constructor
  · -- `⊆`: double-counting equation `AFg.hDoubleCount` + `monoid_of_exact_box`!
    intro hk
    rw [AFg.G.mem_clopenPerfect_iff_load] at hk
    obtain ⟨ℓ, hp, hlc⟩ := hk
    have hDC := AFg.hDoubleCount ℓ hp.toValidLoad hlc hp.total
    let f : (Fin d → ℕ) → ℕ := fun v =>
      if hv : v ≤ genVec d M then ℓ (AFg.xStar (mkVisBox v hv)) (cStar d) else 0
    have hfull : ∀ F : Fin d → Fin d → ℕ, (∑ r : Fin d, F r) = genVec d M → ∑ r : Fin d, f (F r) = k := by
      intro F hF
      have hFle : ∀ r : Fin d, F r ≤ genVec d M := fun r b => by
        have h1 : F r b ≤ ∑ u : Fin d, F u b :=
          Finset.single_le_sum (f := fun u : Fin d => F u b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have h2 := congrFun hF b; rw [Finset.sum_apply] at h2; exact h1.trans h2.le
      let Fd : GDecomp (genVec d M) := ⟨fun r => mkVisBox (F r) (hFle r), by simpa using hF⟩
      have hQ := congrFun hDC Fd
      simp only [Pi.smul_apply, oneVec, smul_eq_mul, mul_one, Finset.sum_apply, bVec] at hQ
      have hNat : (k : ℚ) = ((∑ r : Fin d, f (F r) : ℕ) : ℚ) := by
        rw [hQ]
        push_cast
        have hfr : (∑ r : Fin d, (f (F r) : ℚ)) = ∑ r : Fin d, (ℓ (AFg.xStar (Fd.1 r)) (cStar d) : ℚ) :=
          Finset.sum_congr rfl fun r _ => by simp [f, hFle r, Fd]
        rw [hfr]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
          (t := (Finset.univ : Finset (GBox (genVec d M))))
          (g := Fd.1) (f := fun r : Fin d => (ℓ (AFg.xStar (Fd.1 r)) (cStar d) : ℚ))
          (fun _ _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hcon : (∑ r ∈ Finset.univ.filter (fun r : Fin d => Fd.1 r = z),
            (ℓ (AFg.xStar (Fd.1 r)) (cStar d) : ℚ)) =
            ((Finset.univ.filter (fun r : Fin d => Fd.1 r = z)).card : ℚ) * (ℓ (AFg.xStar z) (cStar d) : ℚ) := by
          rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
              Finset.sum_const, nsmul_eq_mul]
        rw [hcon, mul_comm]
      have hNat' : (∑ r : Fin d, f (F r)) = k := by
        have hcast : ((∑ r : Fin d, f (F r) : ℕ) : ℚ) = (k : ℚ) := hNat.symm
        exact_mod_cast hcast
      exact hNat'
    have hmem := monoid_of_exact_box hd (genVec d M) f hfull
    rwa [hcl] at hmem
  · -- `⊇`: `d ∈ C(G)` + `genVec d M q ∈ C(G)` + monoid closure!
    intro hk
    rw [← hcl] at hk
    have hle : AddSubmonoid.closure (insert d (Set.range (genVec d M))) ≤ AFg.G.clopenPerfectMonoid := by
      rw [AddSubmonoid.closure_le]
      rintro x (rfl | ⟨q, rfl⟩)
      · exact AFg.G.degree_mem_clopenPerfect AFg.hRegular
      · exact gen_mem_clopenPerfect hd hm AFg q
    exact hle hk


end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
