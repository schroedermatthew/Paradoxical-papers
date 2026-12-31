import Paper3.MarkovObs

/-!
# Paper 3, §6.2: Ball-to-subtree consistency and finite-observation representation of clopens
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov
open TreeSpec

namespace BalancedStars
variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

/-- Consistency from `ballFinset R` to ANY finite subtree `S₂ ⊇ ballFinset R`! -/
theorem sum_obsWeight_ball_to_subtree {R : ℕ} {S₂ : Finset (RWord spec.Col)} (hS₂ : IsFinSubtree S₂)
    (hsub : RWord.ballFinset R ⊆ S₂) (nbits nmarks : ℕ)
    (o : B.FullObs (RWord.ballFinset R) nbits nmarks) :
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ nbits nmarks =>
      B.restrictObs (isFinSubtree_ballFinset R) hsub le_rfl le_rfl o' = o), B.obsWeight o') = B.obsWeight o := by
  -- Induct on `(S₂ \ ballFinset R).card`!
  suffices ∀ (k : ℕ) (S₂ : Finset (RWord spec.Col)) (hS₂ : IsFinSubtree S₂)
      (hsub : RWord.ballFinset R ⊆ S₂), (S₂ \ RWord.ballFinset R).card = k →
      (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ nbits nmarks =>
        B.restrictObs (isFinSubtree_ballFinset R) hsub le_rfl le_rfl o' = o), B.obsWeight o') = B.obsWeight o by
    exact this (S₂ \ RWord.ballFinset R).card S₂ hS₂ hsub rfl
  intro k
  induction k with
  | zero =>
    intro S₂ hS₂ hsub hk
    have hEq : S₂ = RWord.ballFinset R :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) hsub
    subst hEq
    have hsing : Finset.univ.filter (fun o' : B.FullObs (RWord.ballFinset R) nbits nmarks =>
        B.restrictObs (isFinSubtree_ballFinset R) subset_rfl le_rfl le_rfl o' = o) = {o} := by
      ext o'; simp [B.restrictObs_id]
    rw [hsing, Finset.sum_singleton]
  | succ k ih =>
    intro S₂ hS₂ hsub hk
    have hne : (S₂ \ RWord.ballFinset R).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu_diff, hu_max_diff⟩ := (S₂ \ RWord.ballFinset R).exists_max_image (fun w => w.1.length) hne
    have huS₂ : u ∈ S₂ := (Finset.mem_sdiff.mp hu_diff).1
    have hu_notB : u ∉ RWord.ballFinset R := (Finset.mem_sdiff.mp hu_diff).2
    have hu_gt : R < u.1.length := by
      by_contra hle; exact hu_notB (RWord.mem_ballFinset (not_lt.mp hle))
    have hu0 : u ≠ RWord.nil := fun h => by rw [h] at hu_gt; simp [RWord.nil] at hu_gt
    have hu_max_all : ∀ z ∈ S₂, z.1.length ≤ u.1.length := fun z hz => by
      by_cases hzB : z ∈ RWord.ballFinset R
      · exact (length_le_of_mem_ballFinset hzB).trans hu_gt.le
      · exact hu_max_diff z (Finset.mem_sdiff.mpr ⟨hz, hzB⟩)
    let S₁ := S₂.erase u
    have hsub₁ : RWord.ballFinset R ⊆ S₁ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hu_notB (h ▸ hw), hsub hw⟩
    have hS₁ : IsFinSubtree S₁ := by
      refine ⟨hsub₁ (isFinSubtree_ballFinset R).1, fun w hw hw0 => ?_⟩
      have hwS₂ : w ∈ S₂ := Finset.mem_of_mem_erase hw
      have hpw : w.parent ∈ S₂ := hS₂.2 w hwS₂ hw0
      have hpne : w.parent ≠ u := fun h => by
        have hlen := hu_max_all w hwS₂
        have hpl : w.parent.1.length = w.1.length - 1 := RWord.parent_length w
        have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h' => hw0 (Subtype.ext h'))
        rw [h] at hpl; omega
      exact Finset.mem_erase.mpr ⟨hpne, hpw⟩
    have hup : u.parent ∈ S₁ := by
      have hpne : u.parent ≠ u := fun h => by
        have := congrArg (fun z : RWord spec.Col => z.1.length) h
        rw [RWord.parent_length] at this; omega
      exact Finset.mem_erase.mpr ⟨hpne, hS₂.2 u huS₂ hu0⟩
    have hS₂_eq : insert u S₁ = S₂ := Finset.insert_erase huS₂
    have hk₁ : (S₁ \ RWord.ballFinset R).card = k := by
      have h1 : S₁ \ RWord.ballFinset R = (S₂ \ RWord.ballFinset R).erase u := by
        ext w; simp [S₁]; tauto
      rw [h1, Finset.card_erase_of_mem hu_diff, hk]; omega
    -- Factor `S₂ → ballFinset R` through `S₁`:
    have hstep := fun o₁ => B.sum_obsWeight_insert_leaf hS₁ (Finset.notMem_erase u S₂) hu0 hup
      (fun z hz => hu_max_all z (Finset.mem_of_mem_erase hz)) nbits nmarks o₁
    have hcomp : ∀ (o' : B.FullObs (insert u S₁) nbits nmarks),
        B.restrictObs (isFinSubtree_ballFinset R) hsub₁ le_rfl le_rfl
          (B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o') =
        B.restrictObs (isFinSubtree_ballFinset R) (hS₂_eq.symm ▸ hsub) le_rfl le_rfl o' := fun _ => rfl
    have hEq_cast_gen : ∀ (S' : Finset (RWord spec.Col)) (hEq : S' = S₂),
        (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ nbits nmarks =>
          B.restrictObs (isFinSubtree_ballFinset R) hsub le_rfl le_rfl o' = o), B.obsWeight o') =
        ∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S' nbits nmarks =>
          B.restrictObs (isFinSubtree_ballFinset R) (hEq ▸ hsub) le_rfl le_rfl o' = o), B.obsWeight o' := by
      rintro _ rfl; rfl
    rw [hEq_cast_gen (insert u S₁) hS₂_eq, ← ih S₁ hS₁ hsub₁ hk₁]
    have hbiU : (Finset.univ.filter (fun o' : B.FullObs (insert u S₁) nbits nmarks =>
          B.restrictObs (isFinSubtree_ballFinset R) (hS₂_eq ▸ hsub) le_rfl le_rfl o' = o)) =
        (Finset.univ.filter (fun o₁ : B.FullObs S₁ nbits nmarks =>
          B.restrictObs (isFinSubtree_ballFinset R) hsub₁ le_rfl le_rfl o₁ = o)).biUnion
        (fun o₁ => Finset.univ.filter (fun o' : B.FullObs (insert u S₁) nbits nmarks =>
          B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o' = o₁)) := by
      ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o',
          (hcomp o').trans h, rfl⟩, fun ⟨o₁, h1, h2⟩ => by rw [← hcomp o', h2, h1]⟩
    rw [hbiU, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun o₁ _ => hstep o₁
    · intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro o' h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Full consistency from `(ballFinset R₁, B₁, J₁)` to `(S₂, B₂, J₂)` whenever `ballFinset R₁ ⊆ S₂`,
`B₁ ≤ B₂`, `J₁ ≤ J₂`! -/
theorem sum_obsWeight_consistent {R₁ : ℕ} {S₂ : Finset (RWord spec.Col)} (hS₂ : IsFinSubtree S₂)
    (hsub : RWord.ballFinset R₁ ⊆ S₂) {B₁ B₂ J₁ J₂ : ℕ} (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂)
    (P : B.FullObs (RWord.ballFinset R₁) B₁ J₁ → Prop) :
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ B₂ J₂ =>
      P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub hB hJ o')), B.obsWeight o') =
    ∑ o ∈ Finset.univ.filter P, B.obsWeight o := by
  -- Step 1: reduce `J₂ → J₁`, Step 2: reduce `B₂ → B₁`, Step 3: reduce `S₂ → ballFinset R₁`!
  have hredJ : ∀ (k : ℕ) (P₂ : B.FullObs S₂ B₂ J₁ → Prop),
      (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ B₂ (J₁ + k) =>
        P₂ (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ k) o')), B.obsWeight o') =
      ∑ o ∈ Finset.univ.filter P₂, B.obsWeight o := by
    intro k
    induction k with
    | zero =>
      intro P₂; refine Finset.sum_congr (by ext o; simp [B.restrictObs_id]) (fun _ _ => rfl)
    | succ k ih =>
      intro P₂
      have hcomp : ∀ o' : B.FullObs S₂ B₂ (J₁ + (k + 1)),
          B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ k)
            (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_succ (J₁ + k)) o') =
          B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ (k + 1)) o' := fun _ => rfl
      have hbiU : (Finset.univ.filter (fun o' : B.FullObs S₂ B₂ (J₁ + (k + 1)) =>
            P₂ (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ (k + 1)) o'))) =
          (Finset.univ.filter (fun o₁ : B.FullObs S₂ B₂ (J₁ + k) =>
            P₂ (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ k) o₁))).biUnion
          (fun o₁ => Finset.univ.filter (fun o' : B.FullObs S₂ B₂ (J₁ + (k + 1)) =>
            B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_succ (J₁ + k)) o' = o₁)) := by
        ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_succ (J₁ + k)) o', h, rfl⟩,
          fun ⟨o₁, h1, h2⟩ => by rw [← hcomp o', h2]; exact h1⟩
      rw [hbiU, Finset.sum_biUnion]
      · have hinner := Finset.sum_congr rfl fun o₁ (_ : o₁ ∈ Finset.univ.filter (fun o₁ : B.FullObs S₂ B₂ (J₁ + k) =>
            P₂ (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ k) o₁))) =>
          B.sum_obsWeight_succ_marks hS₂ B₂ (J₁ + k) o₁
        exact hinner.trans (ih P₂)
      · intro o₁ _ o₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro o' h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hredB : ∀ (k : ℕ) (P₂ : B.FullObs S₂ B₁ J₁ → Prop),
      (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ (B₁ + k) J₁ =>
        P₂ (B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ k) le_rfl o')), B.obsWeight o') =
      ∑ o ∈ Finset.univ.filter P₂, B.obsWeight o := by
    intro k
    induction k with
    | zero =>
      intro P₂; refine Finset.sum_congr (by ext o; simp [B.restrictObs_id]) (fun _ _ => rfl)
    | succ k ih =>
      intro P₂
      have hcomp : ∀ o' : B.FullObs S₂ (B₁ + (k + 1)) J₁,
          B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ k) le_rfl
            (B.restrictObs hS₂ subset_rfl (Nat.le_succ (B₁ + k)) le_rfl o') =
          B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ (k + 1)) le_rfl o' := fun _ => rfl
      have hbiU : (Finset.univ.filter (fun o' : B.FullObs S₂ (B₁ + (k + 1)) J₁ =>
            P₂ (B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ (k + 1)) le_rfl o'))) =
          (Finset.univ.filter (fun o₁ : B.FullObs S₂ (B₁ + k) J₁ =>
            P₂ (B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ k) le_rfl o₁))).biUnion
          (fun o₁ => Finset.univ.filter (fun o' : B.FullObs S₂ (B₁ + (k + 1)) J₁ =>
            B.restrictObs hS₂ subset_rfl (Nat.le_succ (B₁ + k)) le_rfl o' = o₁)) := by
        ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨B.restrictObs hS₂ subset_rfl (Nat.le_succ (B₁ + k)) le_rfl o', h, rfl⟩,
          fun ⟨o₁, h1, h2⟩ => by rw [← hcomp o', h2]; exact h1⟩
      rw [hbiU, Finset.sum_biUnion]
      · have hinner := Finset.sum_congr rfl fun o₁ (_ : o₁ ∈ Finset.univ.filter (fun o₁ : B.FullObs S₂ (B₁ + k) J₁ =>
            P₂ (B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ k) le_rfl o₁))) =>
          B.sum_obsWeight_succ_bits hS₂ (B₁ + k) J₁ o₁
        exact hinner.trans (ih P₂)
      · intro o₁ _ o₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro o' h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  obtain ⟨kJ, rfl⟩ := Nat.exists_eq_add_of_le hJ
  obtain ⟨kB, rfl⟩ := Nat.exists_eq_add_of_le hB
  change (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ (B₁ + kB) (J₁ + kJ) =>
      P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub (Nat.le_add_right B₁ kB) le_rfl
        (B.restrictObs hS₂ subset_rfl le_rfl (Nat.le_add_right J₁ kJ) o'))), B.obsWeight o') = _
  rw [hredJ kJ (fun o' => P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub (Nat.le_add_right B₁ kB) le_rfl o'))]
  change (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ (B₁ + kB) J₁ =>
      P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub le_rfl le_rfl
        (B.restrictObs hS₂ subset_rfl (Nat.le_add_right B₁ kB) le_rfl o'))), B.obsWeight o') = _
  rw [hredB kB (fun o' => P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub le_rfl le_rfl o'))]
  have hbiU : (Finset.univ.filter (fun o' : B.FullObs S₂ B₁ J₁ =>
        P (B.restrictObs (isFinSubtree_ballFinset R₁) hsub le_rfl le_rfl o'))) =
      (Finset.univ.filter P).biUnion (fun o => Finset.univ.filter (fun o' : B.FullObs S₂ B₁ J₁ =>
        B.restrictObs (isFinSubtree_ballFinset R₁) hsub le_rfl le_rfl o' = o)) := by
    ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨o, h1, h2⟩ => h2 ▸ h1⟩
  rw [hbiU, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun o _ => B.sum_obsWeight_ball_to_subtree hS₂ hsub B₁ J₁ o
  · intro o₁ _ o₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro o' h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-! ### 6. Clopen determination on `Supp B` and `mkTreeMarkovCharge` (§6.2) -/

/-- Every clopen set `U ⊆ FullTree spec` is determined on `B.Supp` by `readObs (ballFinset R) nbits nmarks`
for some finite `(R, nbits, nmarks)`! -/
theorem exists_finObs_of_isClopen {U : Set (FullTree spec)} (hU : IsClopen U) :
    ∃ (R nbits nmarks : ℕ) (P : B.FullObs (RWord.ballFinset R) nbits nmarks → Prop),
      ∀ (x : FullTree spec) (hx : x ∈ B.Supp),
        x ∈ U ↔ P (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx) := by
  -- For any `x ∈ B.Supp`, if `y ∈ B.Supp` has the same `readObs (ballFinset R) nbits nmarks`, then `y`
  -- agrees with `x` on ALL `FullRaw` coordinates in `ballFinset R`, bits `< nbits`, marks `< nmarks`!
  have hagree : ∀ (R nbits nmarks : ℕ) (x y : FullTree spec) (hx : x ∈ B.Supp) (hy : y ∈ B.Supp),
      B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks y hy =
      B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx →
      (∀ w ∈ RWord.ballFinset R, (y.1.1 w).1 = (x.1.1 w).1 ∧ (y.1.1 w).2.1 = (x.1.1 w).2.1 ∧
        (y.1.1 w).2.2.1 = (x.1.1 w).2.2.1 ∧ (0 < nbits → (y.1.1 w).2.2.2 = (x.1.1 w).2.2.2)) ∧
      (∀ w ∈ RWord.ballFinset R, ∀ k < nbits, y.1.2.1 w k = x.1.2.1 w k) ∧
      (∀ w ∈ RWord.ballFinset R, ∀ j < nmarks, y.1.2.2 w j = x.1.2.2 w j) := by
    intro R nbits nmarks x y hx hy hEq
    have hf := congrArg Sigma.fst hEq
    have hpres : ∀ w ∈ RWord.ballFinset R, (y.1.1 w).1 = (x.1.1 w).1 := fun w hw => by
      have hwEq := congrFun (congrArg Subtype.val hf) ⟨w, hw⟩
      by_cases h1 : (y.1.1 w).1 = true <;> by_cases h2 : (x.1.1 w).1 = true <;> simp [readObs, h1, h2] at hwEq
      · exact h1.trans h2.symm
      · exact (Bool.eq_false_iff.mpr h1).trans (Bool.eq_false_iff.mpr h2).symm
    have hstar : ∀ w ∈ RWord.ballFinset R, (x.1.1 w).1 = true →
        spec.bareStarAt y.1.1 w = spec.bareStarAt x.1.1 w := fun w hw hx1 => by
      have hy1 : (y.1.1 w).1 = true := (hpres w hw).trans hx1
      have hwEq := congrFun (congrArg Subtype.val hf) ⟨w, hw⟩
      simp only [readObs, hy1, hx1, ↓reduceDIte, Option.some.injEq] at hwEq
      exact congrArg Subtype.val hwEq
    have hbits_eq : ∀ w ∈ RWord.ballFinset R, ∀ k < nbits, y.1.2.1 w k = x.1.2.1 w k := fun w hw k hk => by
      by_cases hx1 : (x.1.1 w).1 = true
      · have hy1 : (y.1.1 w).1 = true := (hpres w hw).trans hx1
        have hwA_x : w ∈ B.activeSet (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx).1 :=
          B.mem_activeSet.mpr ⟨hw, by simp [readObs, hx1]⟩
        -- Extract from `hEq` using `Sigma.ext` congruence:
        have hval : ∀ (o₁ o₂ : B.FullObs (RWord.ballFinset R) nbits nmarks), o₁ = o₂ →
            ∀ (w : RWord spec.Col) (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1) (k : Fin nbits),
              o₁.2.1 ⟨w, h1⟩ k = o₂.2.1 ⟨w, h2⟩ k := by
          intro o₁ o₂ h; subst h; intro _ _ _ _; rfl
        exact hval _ _ hEq w (B.mem_activeSet.mpr ⟨hw, by simp [readObs, hy1]⟩) hwA_x ⟨k, hk⟩
      · have hx0 : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hx1
        have hy0 : (y.1.1 w).1 = false := (hpres w hw).trans hx0
        rw [(y.2.2.2.1 w hy0).1 k, (x.2.2.2.1 w hx0).1 k]
    have hdm_eq : ∀ w ∈ RWord.ballFinset R, ∀ j < nmarks, y.1.2.2 w j = x.1.2.2 w j := fun w hw j hj => by
      by_cases hx1 : (x.1.1 w).1 = true
      · have hy1 : (y.1.1 w).1 = true := (hpres w hw).trans hx1
        have hval : ∀ (o₁ o₂ : B.FullObs (RWord.ballFinset R) nbits nmarks), o₁ = o₂ →
            ∀ (w : RWord spec.Col) (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1) (j : Fin nmarks),
              (o₁.2.2 j).1 ⟨w, h1⟩ = (o₂.2.2 j).1 ⟨w, h2⟩ := by
          intro o₁ o₂ h; subst h; intro _ _ _ _; rfl
        exact hval _ _ hEq w (B.mem_activeSet.mpr ⟨hw, by simp [readObs, hy1]⟩)
          (B.mem_activeSet.mpr ⟨hw, by simp [readObs, hx1]⟩) ⟨j, hj⟩
      · have hx0 : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hx1
        have hy0 : (y.1.1 w).1 = false := (hpres w hw).trans hx0
        rw [(y.2.2.2.1 w hy0).2 j, (x.2.2.2.1 w hx0).2 j]
    refine ⟨fun w hw => ?_, hbits_eq, hdm_eq⟩
    refine ⟨hpres w hw, ?_, ?_, ?_⟩
    · by_cases hx1 : (x.1.1 w).1 = true
      · exact congrArg (fun s : spec.StarData => s.1) (hstar w hw hx1)
      · have hx0 : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hx1
        have hy0 : (y.1.1 w).1 = false := (hpres w hw).trans hx0
        rw [(y.2.1.2.2.2.1 w hy0).1, (x.2.1.2.2.2.1 w hx0).1]
    · by_cases hx1 : (x.1.1 w).1 = true
      · by_cases hw0 : w = RWord.nil
        · subst hw0; rw [y.2.1.2.1, x.2.1.2.1]
        · let c := lastColor w hw0
          have hnb := (neighbor_getLast_eq_parent (lastColor_spec w hw0)).1
          have hy1 : (y.1.1 w).1 = true := (hpres w hw).trans hx1
          have hxp : (x.1.1 w.parent).1 = true := x.2.1.2.2.1 w hw0 hx1
          have hyp : (y.1.1 w.parent).1 = true := y.2.1.2.2.1 w hw0 hy1
          have hew : w.edgeWord c = w := by
            unfold RWord.edgeWord
            rw [hnb, RWord.parent_length]
            have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hw0 (Subtype.ext h))
            rw [ite_eq_right (by omega)]
          have hs := congrFun (congrArg (fun s : spec.StarData => s.2) (hstar w hw hx1)) c
          change (if (y.1.1 (w.neighbor c)).1 = true then Sum.inr ((y.1.1 (w.neighbor c)).2.1, (y.1.1 (w.edgeWord c)).2.2.1) else Sum.inl ()) =
            (if (x.1.1 (w.neighbor c)).1 = true then Sum.inr ((x.1.1 (w.neighbor c)).2.1, (x.1.1 (w.edgeWord c)).2.2.1) else Sum.inl ()) at hs
          rw [hnb, hyp, hxp, hew] at hs
          simp only [↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hs
          exact hs.2
      · have hx0 : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hx1
        have hy0 : (y.1.1 w).1 = false := (hpres w hw).trans hx0
        rw [(y.2.1.2.2.2.1 w hy0).2.1, (x.2.1.2.2.2.1 w hx0).2.1]
    · intro h0
      rw [← y.2.2.1 w, ← x.2.2.1 w]
      exact hbits_eq w hw 0 h0
  -- For each `x ∈ B.Supp`, find `(R_x, B_x, J_x)` separating `x`'s membership in `U` on `B.Supp`!
  have hlocal : ∀ (x : FullTree spec) (hx : x ∈ B.Supp),
      ∃ (R nbits nmarks : ℕ), ∀ (y : FullTree spec) (hy : y ∈ B.Supp),
        B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks y hy =
        B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx →
        (y ∈ U ↔ x ∈ U) := by
    intro x hx
    let V : Set (FullTree spec) := if x ∈ U then U else Uᶜ
    have hVopen : IsOpen V := by by_cases h : x ∈ U <;> simp [V, h, hU.isOpen, hU.isClosed.isOpen_compl]
    have hxV : x ∈ V := by by_cases h : x ∈ U <;> simp [V, h]
    rw [isOpen_induced_iff] at hVopen
    rcases hVopen with ⟨W, hWopen, hWeq⟩
    have hxW : x.1 ∈ W := by change x ∈ Subtype.val ⁻¹' W; rw [hWeq]; exact hxV
    -- Extract finite product neighborhood of `x.1` in `FullRaw spec`:
    have hWnhds : W ∈ 𝓝 x.1 := hWopen.mem_nhds hxW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
    rcases hWnhds with ⟨W1, hW1, W23, hW23, hsubW⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW23
    rcases hW23 with ⟨W2, hW2, W3, hW3, hsubW23⟩
    rw [nhds_pi, Filter.mem_pi'] at hW1 hW2 hW3
    rcases hW1 with ⟨I1, t1, ht1, hsub1⟩
    rcases hW2 with ⟨I2, t2, ht2, hsub2⟩
    rcases hW3 with ⟨I3, t3, ht3, hsub3⟩
    have hI2_fin : ∀ w : RWord spec.Col, ∃ N2 : ℕ, ∀ f : ℕ → Bool,
        (∀ k < N2, f k = x.1.2.1 w k) → f ∈ t2 w := fun w => by
      have h := ht2 w; rw [nhds_pi, Filter.mem_pi'] at h
      rcases h with ⟨K, s, hs, hsubK⟩
      refine ⟨K.sup id + 1, fun f hf => hsubK fun k hk => ?_⟩
      have hlt : k < K.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      rw [hf k hlt]; exact mem_of_mem_nhds (hs k)
    have hI3_fin : ∀ w : RWord spec.Col, ∃ N3 : ℕ, ∀ f : (j : ℕ) → Fin (RWord.paletteSize d (j + 1)),
        (∀ j < N3, f j = x.1.2.2 w j) → f ∈ t3 w := fun w => by
      have h := ht3 w; rw [nhds_pi, Filter.mem_pi'] at h
      rcases h with ⟨K, s, hs, hsubK⟩
      refine ⟨K.sup id + 1, fun f hf => hsubK fun j hj => ?_⟩
      have hlt : j < K.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      rw [hf j hlt]; exact mem_of_mem_nhds (hs j)
    let R := (I1 ∪ I2 ∪ I3).sup (fun w => w.1.length)
    let nbits := max 1 (I2.sup fun w => Classical.choose (hI2_fin w))
    let nmarks := I3.sup fun w => Classical.choose (hI3_fin w)
    refine ⟨R, nbits, nmarks, fun y hy hobs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hagree R nbits nmarks x y hx hy hobs
    have hyW1 : y.1.1 ∈ W1 := hsub1 fun w hw => by
      have hwB : w ∈ RWord.ballFinset R :=
        RWord.mem_ballFinset (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
          (Finset.mem_union_left _ (Finset.mem_union_left _ hw)))
      have hweq := h1 w hwB
      have hEq_raw : y.1.1 w = x.1.1 w :=
        Prod.ext hweq.1 (Prod.ext hweq.2.1 (Prod.ext hweq.2.2.1 (hweq.2.2.2 (by omega))))
      rw [hEq_raw]; exact mem_of_mem_nhds (ht1 w)
    have hyW2 : y.1.2.1 ∈ W2 := hsub2 fun w hw => by
      have hwB : w ∈ RWord.ballFinset R :=
        RWord.mem_ballFinset (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
          (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))
      exact Classical.choose_spec (hI2_fin w) (y.1.2.1 w) fun k hk =>
        h2 w hwB k (hk.trans_le ((Finset.le_sup (f := fun u => Classical.choose (hI2_fin u)) hw).trans (le_max_right _ _)))
    have hyW3 : y.1.2.2 ∈ W3 := hsub3 fun w hw => by
      have hwB : w ∈ RWord.ballFinset R :=
        RWord.mem_ballFinset (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
          (Finset.mem_union_right _ hw))
      exact Classical.choose_spec (hI3_fin w) (y.1.2.2 w) fun j hj =>
        h3 w hwB j (hj.trans_le (Finset.le_sup (f := fun u => Classical.choose (hI3_fin u)) hw))
    have hyW : y.1 ∈ W := hsubW ⟨hyW1, hsubW23 ⟨hyW2, hyW3⟩⟩
    have hyV : y ∈ V := by rw [← hWeq]; exact hyW
    by_cases hxU : x ∈ U
    · simp only [V, hxU, ↓reduceIte] at hyV; exact ⟨fun _ => hxU, fun _ => hyV⟩
    · simp only [V, hxU, ↓reduceIte] at hyV; exact ⟨fun h => (hyV h).elim, fun h => (hxU h).elim⟩
  -- On `B.Supp`, `readObs (ballFinset R) nbits nmarks` is continuous into the discrete space `FullObs`:
  have hread_cont : ∀ (R nbits nmarks : ℕ),
      Continuous (fun x : B.Supp => B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x.1 x.2) := by
    intro R nbits nmarks
    rw [continuous_discrete_rng]
    intro o
    have hpre : (fun x : B.Supp => B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x.1 x.2) ⁻¹' {o} =
        (⋂ w : RWord.ballFinset R,
          match o.1.1 w with
          | none => {x : B.Supp | (x.1.1.1 w.1).1 = false}
          | some s => {x : B.Supp | (x.1.1.1 w.1).1 = true} ∩
              {x : B.Supp | spec.bareStarAt x.1.1.1 w.1 ∉ ((B.stars.erase s.1 : Finset spec.StarData) : Set spec.StarData)}) ∩
        (⋂ w : B.activeSet o.1, ⋂ k : Fin nbits, {x : B.Supp | x.1.1.2.1 w.1 k.1 = o.2.1 w k}) ∩
        (⋂ j : Fin nmarks, ⋂ w : B.activeSet o.1, {x : B.Supp | x.1.1.2.2 w.1 j.1 = (o.2.2 j).1 w}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      constructor
      · intro hEq
        have hf : (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x.1 x.2).1 = o.1 :=
          congrArg Sigma.fst hEq
        refine ⟨⟨fun w => ?_, fun w k => ?_⟩, fun j w => ?_⟩
        · have hw := congrFun (congrArg Subtype.val hf) w
          cases hfw : o.1.1 w with
          | none =>
            rw [hfw] at hw
            by_contra h1
            have ht : (x.1.1.1 w.1).1 = true := Bool.eq_true_of_not_eq_false h1
            simp [readObs, ht] at hw
          | some s =>
            rw [hfw] at hw
            by_cases ht : (x.1.1.1 w.1).1 = true
            · simp only [readObs, ht, ↓reduceDIte, Option.some.injEq] at hw
              have hst : spec.bareStarAt x.1.1.1 w.1 = s.1 := congrArg Subtype.val hw
              refine ⟨ht, ?_⟩
              simp only [Set.mem_ofPred_eq, hst, Finset.mem_coe, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]
            · simp [readObs, ht] at hw
        · have hval : ∀ (o₁ o₂ : B.FullObs (RWord.ballFinset R) nbits nmarks), o₁ = o₂ →
              ∀ (u : RWord spec.Col) (h1 : u ∈ B.activeSet o₁.1) (h2 : u ∈ B.activeSet o₂.1),
                o₁.2.1 ⟨u, h1⟩ k = o₂.2.1 ⟨u, h2⟩ k := by
            intro o₁ o₂ h; subst h; intro _ _ _; rfl
          exact hval _ _ hEq w.1 (hf.symm ▸ w.2) w.2
        · have hval : ∀ (o₁ o₂ : B.FullObs (RWord.ballFinset R) nbits nmarks), o₁ = o₂ →
              ∀ (u : RWord spec.Col) (h1 : u ∈ B.activeSet o₁.1) (h2 : u ∈ B.activeSet o₂.1),
                (o₁.2.2 j).1 ⟨u, h1⟩ = (o₂.2.2 j).1 ⟨u, h2⟩ := by
            intro o₁ o₂ h; subst h; intro _ _ _; rfl
          exact hval _ _ hEq w.1 (hf.symm ▸ w.2) w.2
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hf : (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x.1 x.2).1 = o.1 := by
          apply Subtype.ext; funext w
          have hw := h1 w
          cases hfw : o.1.1 w with
          | none =>
            rw [hfw] at hw
            change (x.1.1.1 w.1).1 = false at hw
            simp [readObs, hw]
          | some s =>
            rw [hfw] at hw
            change (x.1.1.1 w.1).1 = true ∧ spec.bareStarAt x.1.1.1 w.1 ∉ ((B.stars.erase s.1 : Finset spec.StarData) : Set spec.StarData) at hw
            have hst_mem : spec.bareStarAt x.1.1.1 w.1 ∈ B.stars := x.2 w.1 hw.1
            have hst_eq : spec.bareStarAt x.1.1.1 w.1 = s.1 := by
              by_contra hne
              exact hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hst_mem⟩))
            simp only [readObs, hw.1, ↓reduceDIte, Option.some.injEq]
            exact Subtype.ext hst_eq
        have hObs_ext : ∀ (o₁ o₂ : B.FullObs (RWord.ballFinset R) nbits nmarks), o₁.1 = o₂.1 →
            (∀ u (hu1 : u ∈ B.activeSet o₁.1) (hu2 : u ∈ B.activeSet o₂.1) k,
              o₁.2.1 ⟨u, hu1⟩ k = o₂.2.1 ⟨u, hu2⟩ k) →
            (∀ j u (hu1 : u ∈ B.activeSet o₁.1) (hu2 : u ∈ B.activeSet o₂.1),
              (o₁.2.2 j).1 ⟨u, hu1⟩ = (o₂.2.2 j).1 ⟨u, hu2⟩) →
            o₁ = o₂ := by
          rintro ⟨f₁, b₁, dm₁⟩ ⟨f₂, b₂, dm₂⟩ hf' hb' hdm'
          dsimp only at hf'; subst hf'
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · funext u k; exact hb' u.1 u.2 u.2 k
          · funext j; apply Subtype.ext; funext u; exact hdm' j u.1 u.2 u.2
        exact hObs_ext _ o hf (fun u _ hu k => h2 ⟨u, hu⟩ k) (fun j u _ hu => h3 j ⟨u, hu⟩)
    rw [hpre]
    have hcont_raw : Continuous (fun x : B.Supp => x.1.1) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    refine ((isOpen_iInter_of_finite fun w => ?_).inter
      (isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun k => ?_)).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun w => ?_)
    · cases hfw : o.1.1 w with
      | none =>
        exact (isOpen_discrete ({false} : Set Bool)).preimage
          (continuous_fst.comp ((continuous_apply w.1).comp (continuous_fst.comp hcont_raw)))
      | some s =>
        refine IsOpen.inter
          ((isOpen_discrete ({true} : Set Bool)).preimage
            (continuous_fst.comp ((continuous_apply w.1).comp (continuous_fst.comp hcont_raw))))
          (((B.stars.erase s.1).finite_toSet.isClosed.isOpen_compl).preimage
            ((spec.continuous_bareStarAt w.1).comp (continuous_fst.comp hcont_raw)))
    · exact (isOpen_discrete ({o.2.1 w k} : Set Bool)).preimage
        ((continuous_apply k.1).comp ((continuous_apply w.1).comp
          (continuous_fst.comp (continuous_snd.comp hcont_raw))))
    · exact (isOpen_discrete ({(o.2.2 j).1 w} : Set (Fin (RWord.paletteSize d (j.1 + 1))))).preimage
        ((continuous_apply j.1).comp ((continuous_apply w.1).comp
          (continuous_snd.comp (continuous_snd.comp hcont_raw))))
  have : CompactSpace B.Supp := isCompact_iff_compactSpace.mp B.isClosed_supp.isCompact
  let R_of (x : B.Supp) : ℕ := Classical.choose (hlocal x.1 x.2)
  let B_of (x : B.Supp) : ℕ := Classical.choose (Classical.choose_spec (hlocal x.1 x.2))
  let J_of (x : B.Supp) : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hlocal x.1 x.2)))
  have hloc_spec (x : B.Supp) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlocal x.1 x.2)))
  let cov (x : B.Supp) : Set B.Supp :=
    (fun y : B.Supp => B.readObs (RWord.ballFinset (R_of x)) (isFinSubtree_ballFinset _) (B_of x) (J_of x) y.1 y.2) ⁻¹'
      {B.readObs (RWord.ballFinset (R_of x)) (isFinSubtree_ballFinset _) (B_of x) (J_of x) x.1 x.2}
  have hcov_open : ∀ x : B.Supp, IsOpen (cov x) := fun x =>
    (isOpen_discrete _).preimage (hread_cont (R_of x) (B_of x) (J_of x))
  have hcov_univ : (Set.univ : Set B.Supp) ⊆ ⋃ x : B.Supp, cov x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, rfl⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover cov hcov_open hcov_univ
  let R := F.sup R_of
  let nbits := F.sup B_of
  let nmarks := F.sup J_of
  let P : B.FullObs (RWord.ballFinset R) nbits nmarks → Prop := fun o =>
    ∃ (x : FullTree spec) (hx : x ∈ B.Supp),
      B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx = o ∧ x ∈ U
  refine ⟨R, nbits, nmarks, P, fun y hy => ?_⟩
  constructor
  · intro hyU; exact ⟨y, hy, rfl, hyU⟩
  · rintro ⟨z, hz, hobs_eq, hzU⟩
    have hy_mem : (⟨y, hy⟩ : B.Supp) ∈ ⋃ x ∈ F, cov x := hFcov (Set.mem_univ _)
    simp only [Set.mem_iUnion, exists_prop] at hy_mem
    rcases hy_mem with ⟨x, hxF, hyx⟩
    have hRx : R_of x ≤ R := Finset.le_sup hxF
    have hBx : B_of x ≤ nbits := Finset.le_sup hxF
    have hJx : J_of x ≤ nmarks := Finset.le_sup hxF
    have hzx : B.readObs (RWord.ballFinset (R_of x)) (isFinSubtree_ballFinset _) (B_of x) (J_of x) z hz =
        B.readObs (RWord.ballFinset (R_of x)) (isFinSubtree_ballFinset _) (B_of x) (J_of x) x.1 x.2 := by
      rw [← B.readObs_restrict (isFinSubtree_ballFinset (R_of x)) (isFinSubtree_ballFinset R)
            (ballFinset_mono hRx) hBx hJx z hz,
          hobs_eq,
          B.readObs_restrict (isFinSubtree_ballFinset (R_of x)) (isFinSubtree_ballFinset R)
            (ballFinset_mono hRx) hBx hJx y hy]
      exact hyx
    have hyU_iff_x := hloc_spec x y hy hyx
    have hzU_iff_x := hloc_spec x z hz hzx
    exact hyU_iff_x.mpr (hzU_iff_x.mp hzU)


end BalancedStars
end TreeMarkov
end Paper3
