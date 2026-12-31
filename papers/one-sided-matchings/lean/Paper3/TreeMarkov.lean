import Paper3.MarkovClopen

/-!
# Paper 3, §6.2: Tree-Markov rational clopen charge `mkTreeMarkovCharge` and edge invariance
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov
open TreeSpec

namespace BalancedStars
variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

/-- Independence of the weighted sum from the choice of determining `(R, nbits, nmarks, P)`. -/
theorem sum_obsWeight_eq_of_determines {U : Set (FullTree spec)}
    {R₁ B₁ J₁ R₂ B₂ J₂ : ℕ}
    {P₁ : B.FullObs (RWord.ballFinset R₁) B₁ J₁ → Prop}
    {P₂ : B.FullObs (RWord.ballFinset R₂) B₂ J₂ → Prop}
    (h1 : ∀ x (hx : x ∈ B.Supp), x ∈ U ↔ P₁ (B.readObs (RWord.ballFinset R₁) (isFinSubtree_ballFinset R₁) B₁ J₁ x hx))
    (h2 : ∀ x (hx : x ∈ B.Supp), x ∈ U ↔ P₂ (B.readObs (RWord.ballFinset R₂) (isFinSubtree_ballFinset R₂) B₂ J₂ x hx)) :
    (∑ o ∈ Finset.univ.filter P₁, B.obsWeight o) = ∑ o ∈ Finset.univ.filter P₂, B.obsWeight o := by
  let Rm := max R₁ R₂
  let Bm := max B₁ B₂
  let Jm := max J₁ J₂
  rw [← B.sum_obsWeight_consistent (isFinSubtree_ballFinset Rm) (ballFinset_mono (le_max_left R₁ R₂))
        (le_max_left B₁ B₂) (le_max_left J₁ J₂) P₁,
      ← B.sum_obsWeight_consistent (isFinSubtree_ballFinset Rm) (ballFinset_mono (le_max_right R₁ R₂))
        (le_max_right B₁ B₂) (le_max_right J₁ J₂) P₂]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨x, hx, hro⟩ := B.exists_tree_realizing_obs (isFinSubtree_ballFinset Rm) o
  rw [← hro, B.readObs_restrict, B.readObs_restrict]
  exact (h1 x hx).symm.trans (h2 x hx)

/-- Raw evaluation function of `mkTreeMarkovCharge`. -/
def mkTreeMarkovVal (U : {S : Set (FullTree spec) // IsClopen S}) : ℚ :=
  let h := B.exists_finObs_of_isClopen U.2
  let P := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  ∑ o ∈ Finset.univ.filter P, B.obsWeight o

theorem mkTreeMarkovVal_eq (U : {S : Set (FullTree spec) // IsClopen S})
    {R nbits nmarks : ℕ} (P : B.FullObs (RWord.ballFinset R) nbits nmarks → Prop)
    (hdet : ∀ x (hx : x ∈ B.Supp), x ∈ U.1 ↔
      P (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx)) :
    B.mkTreeMarkovVal U = ∑ o ∈ Finset.univ.filter P, B.obsWeight o :=
  B.sum_obsWeight_eq_of_determines
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (B.exists_finObs_of_isClopen U.2)))))
    hdet

theorem mkTreeMarkovVal_empty : B.mkTreeMarkovVal ⟨∅, isClopen_empty⟩ = 0 := by
  obtain ⟨R, nbits, nmarks, _, _⟩ := B.exists_finObs_of_isClopen (isClopen_empty (X := FullTree spec))
  rw [B.mkTreeMarkovVal_eq ⟨∅, isClopen_empty⟩ (R := R) (nbits := nbits) (nmarks := nmarks)
    (fun _ => False) (fun _ _ => by simp)]
  simp

theorem mkTreeMarkovVal_add_disjoint (U V : {S : Set (FullTree spec) // IsClopen S})
    (hdisj : Disjoint U.1 V.1) :
    B.mkTreeMarkovVal ⟨U.1 ∪ V.1, U.2.union V.2⟩ = B.mkTreeMarkovVal U + B.mkTreeMarkovVal V := by
  obtain ⟨R₁, B₁, J₁, P₁, hP₁⟩ := B.exists_finObs_of_isClopen U.2
  obtain ⟨R₂, B₂, J₂, P₂, hP₂⟩ := B.exists_finObs_of_isClopen V.2
  let Rm := max R₁ R₂
  let Bm := max B₁ B₂
  let Jm := max J₁ J₂
  let Q₁ : B.FullObs (RWord.ballFinset Rm) Bm Jm → Prop := fun o =>
    P₁ (B.restrictObs (isFinSubtree_ballFinset R₁) (ballFinset_mono (le_max_left R₁ R₂))
      (le_max_left B₁ B₂) (le_max_left J₁ J₂) o)
  let Q₂ : B.FullObs (RWord.ballFinset Rm) Bm Jm → Prop := fun o =>
    P₂ (B.restrictObs (isFinSubtree_ballFinset R₂) (ballFinset_mono (le_max_right R₁ R₂))
      (le_max_right B₁ B₂) (le_max_right J₁ J₂) o)
  have hdetUV : ∀ x (hx : x ∈ B.Supp), x ∈ U.1 ∪ V.1 ↔
      (Q₁ (B.readObs (RWord.ballFinset Rm) (isFinSubtree_ballFinset Rm) Bm Jm x hx) ∨
       Q₂ (B.readObs (RWord.ballFinset Rm) (isFinSubtree_ballFinset Rm) Bm Jm x hx)) := fun x hx => by
    simp only [Set.mem_union, Q₁, Q₂]
    exact or_congr (hP₁ x hx) (hP₂ x hx)
  have h1 := B.mkTreeMarkovVal_eq ⟨U.1 ∪ V.1, U.2.union V.2⟩ (fun o => Q₁ o ∨ Q₂ o) hdetUV
  have h2 := B.mkTreeMarkovVal_eq U P₁ hP₁
  have h3 := B.mkTreeMarkovVal_eq V P₂ hP₂
  have h4 := B.sum_obsWeight_consistent (isFinSubtree_ballFinset Rm)
    (ballFinset_mono (le_max_left R₁ R₂)) (le_max_left B₁ B₂) (le_max_left J₁ J₂) P₁
  have h5 := B.sum_obsWeight_consistent (isFinSubtree_ballFinset Rm)
    (ballFinset_mono (le_max_right R₁ R₂)) (le_max_right B₁ B₂) (le_max_right J₁ J₂) P₂
  have hdisjQ : Disjoint (Finset.univ.filter Q₁) (Finset.univ.filter Q₂) := by
    rw [Finset.disjoint_left]; intro o ho1 ho2
    obtain ⟨x, hx, hro⟩ := B.exists_tree_realizing_obs (isFinSubtree_ballFinset Rm) o
    have hx1 : x ∈ U.1 := (hP₁ x hx).mpr (by
      have h : Q₁ o := (Finset.mem_filter.mp ho1).2
      dsimp only [Q₁] at h; rw [← hro, B.readObs_restrict] at h; exact h)
    have hx2 : x ∈ V.1 := (hP₂ x hx).mpr (by
      have h : Q₂ o := (Finset.mem_filter.mp ho2).2
      dsimp only [Q₂] at h; rw [← hro, B.readObs_restrict] at h; exact h)
    exact Set.disjoint_left.mp hdisj hx1 hx2
  rw [h1, h2, h3, ← h4, ← h5]
  trans (∑ o ∈ Finset.univ.filter Q₁ ∪ Finset.univ.filter Q₂, B.obsWeight o)
  · exact Finset.sum_congr (by ext o; simp [Q₁, Q₂]) (fun _ _ => rfl)
  · rw [Finset.sum_union hdisjQ]

/-- The generic Tree-Markov rational clopen charge `mkTreeMarkovCharge : ClopenCharge (FullTree spec) ℚ` (§6.2). -/
def mkTreeMarkovCharge : ClopenCharge (FullTree spec) ℚ where
  val := B.mkTreeMarkovVal
  empty := B.mkTreeMarkovVal_empty
  add_disjoint := B.mkTreeMarkovVal_add_disjoint

theorem mkTreeMarkovCharge_eval {U : Set (FullTree spec)} (hU : IsClopen U)
    {R nbits nmarks : ℕ} (P : B.FullObs (RWord.ballFinset R) nbits nmarks → Prop)
    (hdet : ∀ x (hx : x ∈ B.Supp), x ∈ U ↔
      P (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hx)) :
    B.mkTreeMarkovCharge.val ⟨U, hU⟩ = ∑ o ∈ Finset.univ.filter P, B.obsWeight o :=
  B.mkTreeMarkovVal_eq ⟨U, hU⟩ P hdet

theorem mkTreeMarkovCharge_nonneg (U : {S : Set (FullTree spec) // IsClopen S}) :
    0 ≤ B.mkTreeMarkovCharge.val U := by
  obtain ⟨R, nbits, nmarks, P, hdet⟩ := B.exists_finObs_of_isClopen U.2
  rw [B.mkTreeMarkovCharge_eval U.2 P hdet]
  exact Finset.sum_nonneg fun o _ => (B.obsWeight_pos (isFinSubtree_ballFinset R) o).le

theorem mkTreeMarkovCharge_pos_of_mem_supp {U : Set (FullTree spec)} (hU : IsClopen U)
    {x : FullTree spec} (hxU : x ∈ U) (hxS : x ∈ B.Supp) :
    0 < B.mkTreeMarkovCharge.val ⟨U, hU⟩ := by
  obtain ⟨R, nbits, nmarks, P, hdet⟩ := B.exists_finObs_of_isClopen hU
  rw [B.mkTreeMarkovCharge_eval hU P hdet]
  let o₀ := B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks x hxS
  have ho₀ : o₀ ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdet x hxS).mp hxU⟩
  exact lt_of_lt_of_le (B.obsWeight_pos (isFinSubtree_ballFinset R) o₀)
    (Finset.single_le_sum (fun o _ => (B.obsWeight_pos (isFinSubtree_ballFinset R) o).le) ho₀)

/-- Root-star marginal formula: on any clopen set determined by the root star `bareStarAt x.1.1 nil`,
`mkTreeMarkovCharge` equals the sum of `B.wStar` over matching stars! -/
theorem mkTreeMarkovCharge_rootStar (Q : spec.StarData → Prop)
    (hU : IsClopen {x : FullTree spec | Q (spec.bareStarAt x.1.1 RWord.nil)}) :
    B.mkTreeMarkovCharge.val ⟨{x : FullTree spec | Q (spec.bareStarAt x.1.1 RWord.nil)}, hU⟩ =
    ∑ s ∈ B.stars.filter Q, B.wStar s := by
  let P : B.FullObs (RWord.ballFinset 0) 0 0 → Prop := fun o =>
    Q (B.starOf o.1 RWord.nil (B.mem_activeSet.mpr o.1.2.1)).1
  have hdet : ∀ x (hx : x ∈ B.Supp),
      x ∈ {y : FullTree spec | Q (spec.bareStarAt y.1.1 RWord.nil)} ↔
      P (B.readObs (RWord.ballFinset 0) (isFinSubtree_ballFinset 0) 0 0 x hx) := fun x hx => by
    simp only [Set.mem_ofPred_eq, P]
    have hsp := B.starOf_spec (B.readObs (RWord.ballFinset 0) (isFinSubtree_ballFinset 0) 0 0 x hx).1
      (B.mem_activeSet.mpr (B.readObs (RWord.ballFinset 0) (isFinSubtree_ballFinset 0) 0 0 x hx).1.2.1)
    simp only [readObs, x.2.1.1, ↓reduceDIte, Option.some.injEq] at hsp
    have hst : (B.starOf (B.readObs (RWord.ballFinset 0) (isFinSubtree_ballFinset 0) 0 0 x hx).1
        RWord.nil _).1 = spec.bareStarAt x.1.1 RWord.nil := (congrArg Subtype.val hsp).symm
    rw [hst]
  rw [B.mkTreeMarkovCharge_eval hU P hdet]
  refine Finset.sum_bij (fun o _ => (B.starOf o.1 RWord.nil (B.mem_activeSet.mpr o.1.2.1)).1) ?_ ?_ ?_ ?_
  · intro o ho
    exact Finset.mem_filter.mpr ⟨(B.starOf o.1 RWord.nil (B.mem_activeSet.mpr o.1.2.1)).2, (Finset.mem_filter.mp ho).2⟩
  · intro o₁ _ o₂ _ hEq
    have hf : o₁.1 = o₂.1 := by
      apply Subtype.ext; funext w
      have hw0 : w.1 = RWord.nil := Finset.mem_singleton.mp ((ballFinset_zero (Col := spec.Col)) ▸ w.2)
      have hwEq : w = ⟨RWord.nil, o₁.1.2.1.1⟩ := Subtype.ext hw0
      rw [hwEq, B.starOf_spec o₁.1 (B.mem_activeSet.mpr o₁.1.2.1),
          B.starOf_spec o₂.1 (B.mem_activeSet.mpr o₂.1.2.1)]
      exact congrArg some (Subtype.ext hEq)
    rcases o₁ with ⟨f₁, b₁, dm₁⟩
    rcases o₂ with ⟨f₂, b₂, dm₂⟩
    dsimp only at hf; subst hf
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · funext _ k; exact Fin.elim0 k
    · funext j; exact Fin.elim0 j
  · intro s hs
    have hsB : s ∈ B.stars := (Finset.mem_filter.mp hs).1
    have hsQ : Q s := (Finset.mem_filter.mp hs).2
    let f : B.BareAssign (RWord.ballFinset 0) :=
      ⟨fun _ => some ⟨s, hsB⟩, by
        refine ⟨⟨RWord.mem_ballFinset (by simp [RWord.nil]), rfl⟩, fun w hw0 _ => ?_, fun w s' hs' c hnb => ?_⟩
        · exact (hw0 (Finset.mem_singleton.mp ((ballFinset_zero (Col := spec.Col)) ▸ w.2))).elim
        · have h1 : w.1 = RWord.nil := Finset.mem_singleton.mp ((ballFinset_zero (Col := spec.Col)) ▸ w.2)
          have h2 : w.1.neighbor c = RWord.nil := Finset.mem_singleton.mp ((ballFinset_zero (Col := spec.Col)) ▸ hnb)
          exact (RWord.neighbor_ne_self w.1 c (h2.trans h1.symm)).elim⟩
    let o : B.FullObs (RWord.ballFinset 0) 0 0 :=
      ⟨f, (fun _ k => Fin.elim0 k, fun j => Fin.elim0 j)⟩
    have hst : (B.starOf f RWord.nil (B.mem_activeSet.mpr f.2.1)).1 = s := by
      have h := B.starOf_spec f (B.mem_activeSet.mpr f.2.1)
      simp only [f, Option.some.injEq] at h
      exact (congrArg Subtype.val h).symm
    exact ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P, o, hst] using hsQ⟩, hst⟩
  · intro o _
    have hact_eq : B.activeSet o.1 = {RWord.nil} := by
      ext w; simp only [mem_activeSet, Finset.mem_singleton]
      exact ⟨fun h => Finset.mem_singleton.mp ((ballFinset_zero (Col := spec.Col)) ▸ h.1), fun h => h ▸ o.1.2.1⟩
    have hbm : B.bareMass o.1 = B.wStar (B.starOf o.1 RWord.nil (B.mem_activeSet.mpr o.1.2.1)).1 := by
      unfold bareMass
      have hden : (B.activeSet o.1).erase RWord.nil = ∅ := by rw [hact_eq]; simp
      rw [hden, Finset.prod_empty, div_one]
      have hsing : (B.activeSet o.1).attach = {⟨RWord.nil, B.mem_activeSet.mpr o.1.2.1⟩} := by
        ext w; simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Finset.mem_singleton.mp (hact_eq ▸ w.2))
      rw [hsing, Finset.prod_singleton]
    unfold obsWeight
    simp [hbm]

theorem mkTreeMarkovCharge_total :
    B.mkTreeMarkovCharge.total = ∑ s ∈ B.stars, B.wStar s := by
  have h := B.mkTreeMarkovCharge_rootStar (fun _ => True) isClopen_univ
  simpa [ClopenCharge.total] using h

/-- Peeling `ballFinset (R + 1)` down to `edgeBall R c`: every vertex in
`ballFinset (R + 1) \ edgeBall R c` has length `R + 1`, which is maximum in all of `ballFinset (R + 1)`! -/
theorem sum_obsWeight_edgeBall_to_ball_succ (R : ℕ) (c : spec.Col) (nbits nmarks : ℕ)
    (P : B.FullObs (edgeBall R c) nbits nmarks → Prop) :
    have hsub : edgeBall R c ⊆ RWord.ballFinset (R + 1) := by
      intro w hw
      simp only [edgeBall, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with hw | ⟨u, hu, rfl⟩
      · exact ballFinset_mono (Nat.le_succ R) hw
      · have hlu := length_le_of_mem_ballFinset hu
        have hstep : (u.step c).1.length ≤ u.1.length + 1 := by
          cases hu1 : u.1 with
          | nil => simp [RWord.step, RWord.stepList, hu1]
          | cons a rest =>
            by_cases hca : c = a
            · subst a; simp [RWord.step, RWord.stepList, hu1]; omega
            · simp [RWord.step, RWord.stepList, hu1, hca]
        exact RWord.mem_ballFinset (by omega)
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs (RWord.ballFinset (R + 1)) nbits nmarks =>
      P (B.restrictObs (isFinSubtree_edgeBall R c) hsub le_rfl le_rfl o')), B.obsWeight o') =
    ∑ o ∈ Finset.univ.filter P, B.obsWeight o := by
  intro hsub
  suffices ∀ (k : ℕ) (S₂ : Finset (RWord spec.Col)) (hS₂ : IsFinSubtree S₂)
      (h1 : edgeBall R c ⊆ S₂) (h2 : S₂ ⊆ RWord.ballFinset (R + 1)),
      (S₂ \ edgeBall R c).card = k →
      (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ nbits nmarks =>
        P (B.restrictObs (isFinSubtree_edgeBall R c) h1 le_rfl le_rfl o')), B.obsWeight o') =
      ∑ o ∈ Finset.univ.filter P, B.obsWeight o by
    exact this (RWord.ballFinset (R + 1) \ edgeBall R c).card (RWord.ballFinset (R + 1))
      (isFinSubtree_ballFinset (R + 1)) hsub subset_rfl rfl
  intro k
  induction k with
  | zero =>
    intro S₂ hS₂ h1 _ hk
    have hEq : S₂ = edgeBall R c :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) h1
    subst hEq
    refine Finset.sum_congr (by ext o; simp [B.restrictObs_id]) (fun _ _ => rfl)
  | succ k ih =>
    intro S₂ hS₂ h1 h2 hk
    have hne : (S₂ \ edgeBall R c).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu_diff⟩ := hne
    have huS₂ : u ∈ S₂ := (Finset.mem_sdiff.mp hu_diff).1
    have hu_notE : u ∉ edgeBall R c := (Finset.mem_sdiff.mp hu_diff).2
    have hu_len_ge : R + 1 ≤ u.1.length := by
      by_contra hlt
      exact hu_notE (Finset.mem_union_left _ (RWord.mem_ballFinset (by omega)))
    have hu_len : u.1.length = R + 1 :=
      le_antisymm (length_le_of_mem_ballFinset (h2 huS₂)) hu_len_ge
    have hu0 : u ≠ RWord.nil := fun h => by rw [h] at hu_len; simp [RWord.nil] at hu_len
    have hu_max_all : ∀ z ∈ S₂, z.1.length ≤ u.1.length := fun z hz => by
      rw [hu_len]; exact length_le_of_mem_ballFinset (h2 hz)
    let S₁ := S₂.erase u
    have h1' : edgeBall R c ⊆ S₁ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hu_notE (h ▸ hw), h1 hw⟩
    have h2' : S₁ ⊆ RWord.ballFinset (R + 1) := (Finset.erase_subset u S₂).trans h2
    have hS₁ : IsFinSubtree S₁ := by
      refine ⟨h1' (isFinSubtree_edgeBall R c).1, fun w hw hw0 => ?_⟩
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
    have hk₁ : (S₁ \ edgeBall R c).card = k := by
      have hdiff : S₁ \ edgeBall R c = (S₂ \ edgeBall R c).erase u := by
        ext w; simp [S₁]; tauto
      rw [hdiff, Finset.card_erase_of_mem hu_diff, hk]; omega
    have hEq_cast_gen : ∀ (S' : Finset (RWord spec.Col)) (hEq : S' = S₂),
        (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S₂ nbits nmarks =>
          P (B.restrictObs (isFinSubtree_edgeBall R c) h1 le_rfl le_rfl o')), B.obsWeight o') =
        ∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S' nbits nmarks =>
          P (B.restrictObs (isFinSubtree_edgeBall R c) (hEq ▸ h1) le_rfl le_rfl o')), B.obsWeight o' := by
      rintro _ rfl; rfl
    rw [hEq_cast_gen (insert u S₁) hS₂_eq, ← ih S₁ hS₁ h1' h2' hk₁]
    have hcomp : ∀ (o' : B.FullObs (insert u S₁) nbits nmarks),
        B.restrictObs (isFinSubtree_edgeBall R c) h1' le_rfl le_rfl
          (B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o') =
        B.restrictObs (isFinSubtree_edgeBall R c) (hS₂_eq ▸ h1) le_rfl le_rfl o' := fun _ => rfl
    have hbiU : (Finset.univ.filter (fun o' : B.FullObs (insert u S₁) nbits nmarks =>
          P (B.restrictObs (isFinSubtree_edgeBall R c) (hS₂_eq ▸ h1) le_rfl le_rfl o'))) =
        (Finset.univ.filter (fun o₁ : B.FullObs S₁ nbits nmarks =>
          P (B.restrictObs (isFinSubtree_edgeBall R c) h1' le_rfl le_rfl o₁))).biUnion
        (fun o₁ => Finset.univ.filter (fun o' : B.FullObs (insert u S₁) nbits nmarks =>
          B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o' = o₁)) := by
      ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨B.restrictObs hS₁ (Finset.subset_insert u S₁) le_rfl le_rfl o',
          by rwa [hcomp o'], rfl⟩, fun ⟨o₁, h1o, h2o⟩ => by rw [← hcomp o', h2o]; exact h1o⟩
    rw [hbiU, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun o₁ _ => B.sum_obsWeight_insert_leaf hS₁ (Finset.notMem_erase u S₂)
        hu0 hup (fun z hz => hu_max_all z (Finset.mem_of_mem_erase hz)) nbits nmarks o₁
    · intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro o' h1o h2o
      exact hne ((Finset.mem_filter.mp h1o).2.symm.trans (Finset.mem_filter.mp h2o).2)

/-- Active branch of `stepObs`, separated cleanly to avoid dependent-if rewrites. -/
def stepObsActive {S : Finset (RWord spec.Col)} (c : spec.Col) (hSinv : S.image (RWord.step c) = S)
    {nbits nmarks : ℕ} (o : B.FullObs S nbits nmarks)
    (hact : RWord.single c ∈ B.activeSet o.1) : B.FullObs S nbits nmarks :=
  let fc := B.stepBare c hSinv o.1 hact
  have hact_c : B.activeSet fc = (B.activeSet o.1).image (RWord.step c) :=
    B.activeSet_stepBare c hSinv o.1 hact
  have hback : ∀ w ∈ B.activeSet fc, w.step c ∈ B.activeSet o.1 := fun w hw => by
    rw [hact_c, Finset.mem_image] at hw; rcases hw with ⟨u, hu, rfl⟩; simpa using hu
  ⟨fc,
   (fun w k => o.2.1 ⟨w.1.step c, hback w.1 w.2⟩ k,
    fun j => ⟨fun w => (o.2.2 j).1 ⟨w.1.step c, hback w.1 w.2⟩, by
      simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v hpos hle
      exact (Finset.mem_filter.mp (o.2.2 j).2).2 ⟨u.1.step c, hback u.1 u.2⟩ ⟨v.1.step c, hback v.1 v.2⟩
        (by rwa [RWord.dist_step]) (by rwa [RWord.dist_step])⟩)⟩

/-- Reroot a full observation across `c` on a `step c`-invariant finite set `S`. -/
def stepObs {S : Finset (RWord spec.Col)} (c : spec.Col) (hSinv : S.image (RWord.step c) = S)
    {nbits nmarks : ℕ} (o : B.FullObs S nbits nmarks) : B.FullObs S nbits nmarks :=
  if hact : RWord.single c ∈ B.activeSet o.1 then B.stepObsActive c hSinv o hact else o

theorem stepObs_invol {S : Finset (RWord spec.Col)} (c : spec.Col)
    (hSinv : S.image (RWord.step c) = S) {nbits nmarks : ℕ} (o : B.FullObs S nbits nmarks) :
    B.stepObs c hSinv (B.stepObs c hSinv o) = o := by
  by_cases hact : RWord.single c ∈ B.activeSet o.1
  · have h1 : B.stepObs c hSinv o = B.stepObsActive c hSinv o hact := by simp only [stepObs, hact, ↓reduceDIte]
    have hact' : RWord.single c ∈ B.activeSet (B.stepObsActive c hSinv o hact).1 := by
      change RWord.single c ∈ B.activeSet (B.stepBare c hSinv o.1 hact)
      rw [B.activeSet_stepBare c hSinv o.1 hact]
      exact Finset.mem_image.mpr ⟨RWord.nil, B.mem_activeSet.mpr o.1.2.1, RWord.step_nil c⟩
    have h2 : B.stepObs c hSinv (B.stepObsActive c hSinv o hact) =
        B.stepObsActive c hSinv (B.stepObsActive c hSinv o hact) hact' := by
      simp only [stepObs, hact', ↓reduceDIte]
    rw [h1, h2]
    have hf : (B.stepObsActive c hSinv (B.stepObsActive c hSinv o hact) hact').1 = o.1 := by
      apply Subtype.ext; funext w; simp [stepObsActive, stepBare]
    have hObs_ext : ∀ (o₁ o₂ : B.FullObs S nbits nmarks), o₁.1 = o₂.1 →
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
    exact hObs_ext _ o hf
      (fun u _ _ k => by simp [stepObsActive])
      (fun j u _ _ => by simp [stepObsActive])
  · simp [stepObs, hact]

theorem obsWeight_stepObs {S : Finset (RWord spec.Col)} (c : spec.Col)
    (hSinv : S.image (RWord.step c) = S) {nbits nmarks : ℕ} (o : B.FullObs S nbits nmarks) :
    B.obsWeight (B.stepObs c hSinv o) = B.obsWeight o := by
  by_cases hact : RWord.single c ∈ B.activeSet o.1
  · have h1 : B.stepObs c hSinv o = B.stepObsActive c hSinv o hact := by simp only [stepObs, hact, ↓reduceDIte]
    rw [h1]
    unfold obsWeight
    dsimp only [stepObsActive]
    have hcard_m : ∀ j : Fin nmarks,
        (ValidMarks (d := d) (B.activeSet (B.stepBare c hSinv o.1 hact)) j.1).card =
        (ValidMarks (d := d) (B.activeSet o.1) j.1).card := fun j => by
      rw [B.activeSet_stepBare, card_validMarks_step]
    simp only [B.bareMass_stepBare, hcard_m, B.activeSet_stepBare,
      Finset.card_image_of_injective _ (RWord.step_injective c)]
  · simp [stepObs, hact]

theorem readObs_fullTurn {R : ℕ} (hR : 1 ≤ R) (c : spec.Col) (nbits nmarks : ℕ)
    (x : FullTree spec) (hx : x ∈ B.Supp) :
    B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks (spec.fullTurn c x) (B.supp_fullTurn hx) =
    B.stepObs c (image_step_edgeBall R c) (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx) := by
  have hscE : RWord.single c ∈ edgeBall R c :=
    Finset.mem_union_left _ (RWord.mem_ballFinset (by simp [RWord.single, hR]))
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · have hactA : RWord.single c ∈ B.activeSet
        (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx).1 :=
      B.mem_activeSet.mpr ⟨hscE, by simp [readObs, hact]⟩
    have hstep_eq : B.stepObs c (image_step_edgeBall R c)
          (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx) =
        B.stepObsActive c (image_step_edgeBall R c)
          (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx) hactA := by
      simp only [stepObs, hactA, ↓reduceDIte]
    rw [hstep_eq]
    have hval := spec.fullTurn_val_of_active c hact
    have hf : (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks (spec.fullTurn c x) (B.supp_fullTurn hx)).1 =
        (B.stepObsActive c (image_step_edgeBall R c) (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx) hactA).1 := by
      apply Subtype.ext; funext w
      simp only [stepObsActive, readObs, stepBare, hval, fullRerootRaw, bareRerootRaw]
      by_cases hw : (x.1.1 (w.1.step c)).1 = true
      · simp only [hw, ↓reduceDIte, Option.some.injEq]
        apply Subtype.ext
        refine Prod.ext rfl (funext fun c' => ?_)
        change (if (x.1.1 ((w.1.neighbor c').step c)).1 = true then
            Sum.inr ((x.1.1 ((w.1.neighbor c').step c)).2.1,
              RWord.rerootEdge default c (fun u => (x.1.1 u).2.2.1) (w.1.edgeWord c'))
          else Sum.inl ()) =
          (if (x.1.1 ((w.1.step c).neighbor c')).1 = true then
            Sum.inr ((x.1.1 ((w.1.step c).neighbor c')).2.1, (x.1.1 ((w.1.step c).edgeWord c')).2.2.1)
          else Sum.inl ())
        rw [RWord.step_neighbor_comm, RWord.rerootEdge_edgeWord]
      · simp [hw]
    have hObs_ext : ∀ (o₁ o₂ : B.FullObs (edgeBall R c) nbits nmarks), o₁.1 = o₂.1 →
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
    exact hObs_ext _ _ hf
      (fun u _ _ k => by simp only [stepObsActive, readObs, hval, fullRerootRaw])
      (fun j u _ _ => by simp only [stepObsActive, readObs, hval, fullRerootRaw])
  · have hnotA : RWord.single c ∉ B.activeSet
        (B.readObs (edgeBall R c) (isFinSubtree_edgeBall R c) nbits nmarks x hx).1 := by
      intro hmem; have hs := (B.mem_activeSet.mp hmem).2; simp [readObs, hact] at hs
    simp only [stepObs, hnotA, ↓reduceDIte, spec.fullTurn_of_not_active c hact]

/-- Old-edge invariance of `mkTreeMarkovCharge` under every `spec.fullTurn c` (§6.2)! -/
theorem mkTreeMarkovCharge_invariant (c : spec.Col) :
    B.mkTreeMarkovCharge.Preserves B.mkTreeMarkovCharge (spec.fullTurn c) := by
  intro U
  obtain ⟨R, nbits, nmarks, P, hdet⟩ := B.exists_finObs_of_isClopen U.2
  let R' := max R 1
  have hR1 : 1 ≤ R' := le_max_right R 1
  have hRR' : RWord.ballFinset R ⊆ edgeBall R' c :=
    (ballFinset_mono (le_max_left R 1)).trans Finset.subset_union_left
  have hsubE : edgeBall R' c ⊆ RWord.ballFinset (R' + 1) := by
    intro w hw
    simp only [edgeBall, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with hw | ⟨u, hu, rfl⟩
    · exact ballFinset_mono (Nat.le_succ R') hw
    · have hlu := length_le_of_mem_ballFinset hu
      have hstep : (u.step c).1.length ≤ u.1.length + 1 := by
        cases hu1 : u.1 with
        | nil => simp [RWord.step, RWord.stepList, hu1]
        | cons a rest =>
          by_cases hca : c = a
          · subst a; simp [RWord.step, RWord.stepList, hu1]; omega
          · simp [RWord.step, RWord.stepList, hu1, hca]
      exact RWord.mem_ballFinset (by omega)
  let PE : B.FullObs (edgeBall R' c) nbits nmarks → Prop := fun o =>
    P (B.restrictObs (isFinSubtree_ballFinset R) hRR' le_rfl le_rfl o)
  let PE' : B.FullObs (edgeBall R' c) nbits nmarks → Prop := fun o =>
    PE (B.stepObs c (image_step_edgeBall R' c) o)
  let Pnext : B.FullObs (RWord.ballFinset (R' + 1)) nbits nmarks → Prop := fun o =>
    PE' (B.restrictObs (isFinSubtree_edgeBall R' c) hsubE le_rfl le_rfl o)
  have hinvol : ∀ z, spec.fullTurn c (spec.fullTurn c z) = z := spec.toColorGraph.invol c
  have himg_eq : (spec.fullTurn c) '' U.1 = (spec.fullTurn c) ⁻¹' U.1 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [Set.mem_preimage, hinvol y]; exact hy
    · intro hx; exact ⟨spec.fullTurn c x, hx, hinvol x⟩
  have hdet_img : ∀ x (hx : x ∈ B.Supp), x ∈ (spec.fullTurn c) '' U.1 ↔
      Pnext (B.readObs (RWord.ballFinset (R' + 1)) (isFinSubtree_ballFinset (R' + 1)) nbits nmarks x hx) := fun x hx => by
    rw [himg_eq, Set.mem_preimage, hdet (spec.fullTurn c x) (B.supp_fullTurn hx)]
    simp only [Pnext, PE', PE, B.readObs_restrict, ← B.readObs_fullTurn hR1 c nbits nmarks x hx]
  have hclop_img : IsClopen ((spec.fullTurn c) '' U.1) :=
    ⟨(spec.fullTurn c).isClosedMap _ U.2.isClosed, (spec.fullTurn c).isOpenMap _ U.2.isOpen⟩
  rw [B.mkTreeMarkovCharge_eval hclop_img Pnext hdet_img,
      B.mkTreeMarkovCharge_eval U.2 P hdet,
      B.sum_obsWeight_edgeBall_to_ball_succ R' c nbits nmarks PE',
      ← B.sum_obsWeight_consistent (isFinSubtree_edgeBall R' c) hRR' le_rfl le_rfl P]
  refine Finset.sum_bij (fun o _ => B.stepObs c (image_step_edgeBall R' c) o) ?_ ?_ ?_ ?_
  · intro o ho; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2⟩
  · intro o₁ _ o₂ _ hEq
    have := congrArg (B.stepObs c (image_step_edgeBall R' c)) hEq
    rwa [B.stepObs_invol, B.stepObs_invol] at this
  · intro o ho
    exact ⟨B.stepObs c (image_step_edgeBall R' c) o,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [PE', B.stepObs_invol] using (Finset.mem_filter.mp ho).2⟩,
      B.stepObs_invol c (image_step_edgeBall R' c) o⟩
  · intro o _; exact (B.obsWeight_stepObs c (image_step_edgeBall R' c) o).symm

end BalancedStars
end TreeMarkov
end Paper3
