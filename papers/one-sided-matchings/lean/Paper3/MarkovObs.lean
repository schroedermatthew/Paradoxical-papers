import Mathlib.Algebra.BigOperators.Fin
import Paper3.MarkovConsistency

/-!
# Paper 3, §6.2: Full finite observations (stars, free bits, and distance marks)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov
open TreeSpec

namespace BalancedStars
variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

/-! ### 5. Full finite observations (`FullObs`) and consistency -/

/-- A full finite observation on `(S, nbits, nmarks)`: a valid bare assignment `f`, `nbits` free
bits at each active vertex, and valid `(j+1)`-distance markings for `j < nmarks` on `activeSet f`. -/
abbrev FullObs (S : Finset (RWord spec.Col)) (nbits nmarks : ℕ) :=
  Σ (f : B.BareAssign S),
    (B.activeSet f → Fin nbits → Bool) ×
    ((j : Fin nmarks) → {m // m ∈ ValidMarks (d := d) (B.activeSet f) j.1})

/-- Rational weight of a full finite observation `(f, bits, dm)`. -/
def obsWeight {S : Finset (RWord spec.Col)} {nbits nmarks : ℕ}
    (o : B.FullObs S nbits nmarks) : ℚ :=
  B.bareMass o.1 /
    ((2 : ℚ) ^ ((B.activeSet o.1).card * nbits) *
     ∏ j : Fin nmarks, ((ValidMarks (d := d) (B.activeSet o.1) j.1).card : ℚ))

theorem obsWeight_pos {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S) {nbits nmarks : ℕ}
    (o : B.FullObs S nbits nmarks) : 0 < B.obsWeight o := by
  unfold obsWeight
  refine div_pos (B.bareMass_pos o.1) (mul_pos (by positivity) ?_)
  exact Finset.prod_pos fun j _ => Nat.cast_pos.mpr (B.validMarks_pos_of_bareAssign hS o.1 j.1)

/-- Read the finite observation on `(S, nbits, nmarks)` of an actual tree `x ∈ B.Supp`. -/
def readObs (S : Finset (RWord spec.Col)) (hS : IsFinSubtree S) (nbits nmarks : ℕ)
    (x : FullTree spec) (hx : x ∈ B.Supp) : B.FullObs S nbits nmarks :=
  let f : B.BareAssign S :=
    ⟨fun w => if hp : (x.1.1 w.1).1 = true then some ⟨spec.bareStarAt x.1.1 w.1, hx w.1 hp⟩ else none, by
      refine ⟨⟨hS.1, by simp [x.2.1.1]⟩, fun w hw0 hsome => ?_, fun w s hfw c hnb => ?_⟩
      · have hp : (x.1.1 w.1).1 = true := by by_contra h; simp [h] at hsome
        exact ⟨hS.2 w.1 w.2 hw0, by simp [x.2.1.2.2.1 w.1 hw0 hp]⟩
      · have hp : (x.1.1 w.1).1 = true := by by_contra h; simp [h] at hfw
        simp only [hp, ↓reduceDIte, Option.some.injEq] at hfw
        have hst : s.1 = spec.bareStarAt x.1.1 w.1 := (congrArg Subtype.val hfw).symm
        by_cases hnbp : (x.1.1 (w.1.neighbor c)).1 = true
        · have hsc : s.1.2 c = Sum.inr ((x.1.1 (w.1.neighbor c)).2.1, (x.1.1 (w.1.edgeWord c)).2.2.1) := by
            rw [hst]; simp [bareStarAt, hnbp]
          rw [hsc]
          refine ⟨⟨spec.bareStarAt x.1.1 (w.1.neighbor c), hx _ hnbp⟩, by simp [hnbp], rfl, ?_⟩
          simp [bareStarAt, hp, RWord.edgeWord_symm, hst]
        · have hsc : s.1.2 c = Sum.inl () := by rw [hst]; simp [bareStarAt, hnbp]
          rw [hsc]; simp [hnbp]⟩
  have hact_iff : ∀ w (hw : w ∈ B.activeSet f), (x.1.1 w).1 = true := fun w hw => by
    have hsome := (B.mem_activeSet.mp hw).2
    by_contra h; simp [f, h] at hsome
  ⟨f,
   (fun w k => x.1.2.1 w.1 k.1,
    fun j => ⟨fun w => x.1.2.2 w.1 j.1, by
      simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v hpos hle
      exact x.2.2.2.2 u.1 v.1 j.1 (hact_iff u.1 u.2) (hact_iff v.1 v.2) hpos hle⟩)⟩

/-- Every valid finite observation `o : B.FullObs S nbits nmarks` is realized by an actual tree
`x ∈ B.Supp`! -/
theorem exists_tree_realizing_obs {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    {nbits nmarks : ℕ} (o : B.FullObs S nbits nmarks) :
    ∃ (x : FullTree spec) (hx : x ∈ B.Supp), B.readObs S hS nbits nmarks x hx = o := by
  let bits0 : RWord spec.Col → ℕ → Bool := fun w k =>
    if hw : w ∈ B.activeSet o.1 then
      if hk : k < nbits then o.2.1 ⟨w, hw⟩ ⟨k, hk⟩ else false
    else false
  -- For `j ≥ nmarks`, pick ANY valid `j`-marking on `activeSet o.1` using `validMarks_pos_of_bareAssign`!
  let anyMark (j : ℕ) : B.activeSet o.1 → Fin (RWord.paletteSize d (j + 1)) :=
    Classical.choose (Finset.card_pos.mp (B.validMarks_pos_of_bareAssign hS o.1 j))
  have hanyMark (j : ℕ) := Classical.choose_spec (Finset.card_pos.mp (B.validMarks_pos_of_bareAssign hS o.1 j))
  let dm1 : (j : ℕ) → RWord spec.Col → Fin (RWord.paletteSize d (j + 1)) := fun j w =>
    if hw : w ∈ B.activeSet o.1 then
      if hj : j < nmarks then (o.2.2 ⟨j, hj⟩).1 ⟨w, hw⟩ else anyMark j ⟨w, hw⟩
    else ⟨0, RWord.paletteSize_pos d (j + 1)⟩
  have hdm1 : ∀ (j : ℕ) (u v : RWord spec.Col), u ∈ B.activeSet o.1 → v ∈ B.activeSet o.1 →
      0 < RWord.dist u v → RWord.dist u v ≤ j + 1 → dm1 j u ≠ dm1 j v := by
    intro j u v hu hv hpos hle
    simp only [dm1, hu, hv, ↓reduceDIte]
    split_ifs with hj
    · exact (Finset.mem_filter.mp (o.2.2 ⟨j, hj⟩).2).2 ⟨u, hu⟩ ⟨v, hv⟩ hpos hle
    · exact (Finset.mem_filter.mp (hanyMark j)).2 ⟨u, hu⟩ ⟨v, hv⟩ hpos hle
  obtain ⟨x, hxS, hx_star, hx_bits, hx_dm⟩ := B.exists_fullTree_of_bareAssign hS o.1 bits0 dm1 hdm1
  refine ⟨x, hxS, ?_⟩
  have hf_eq : (B.readObs S hS nbits nmarks x hxS).1 = o.1 := by
    apply Subtype.ext; funext w
    have h := hx_star w.1 w.2
    cases hfw : o.1.1 w with
    | none => rw [hfw] at h; simp [readObs, h]
    | some s => rw [hfw] at h; simp [readObs, h.1, h.2]
  have hObs_ext : ∀ (o₁ o₂ : B.FullObs S nbits nmarks), o₁.1 = o₂.1 →
      (∀ w (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1) k,
        o₁.2.1 ⟨w, h1⟩ k = o₂.2.1 ⟨w, h2⟩ k) →
      (∀ j w (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1),
        (o₁.2.2 j).1 ⟨w, h1⟩ = (o₂.2.2 j).1 ⟨w, h2⟩) →
      o₁ = o₂ := by
    rintro ⟨f₁, b₁, dm₁⟩ ⟨f₂, b₂, dm₂⟩ hf hb hdm
    dsimp only at hf; subst hf
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · funext w k; exact hb w.1 w.2 w.2 k
    · funext j; apply Subtype.ext; funext w; exact hdm j w.1 w.2 w.2
  exact hObs_ext _ o hf_eq
    (fun w _ hw k => by
      change x.1.2.1 w k.1 = o.2.1 ⟨w, hw⟩ k
      rw [congrFun (hx_bits w hw) k.1]; simp [bits0, hw, k.2])
    (fun j w _ hw => by
      change x.1.2.2 w j.1 = (o.2.2 j).1 ⟨w, hw⟩
      rw [hx_dm w hw j.1]; simp [dm1, hw, j.2])

/-- Helper: restrict a full observation from `(S₂, B₂, J₂)` to `(S₁, B₁, J₁)`. -/
def restrictObs {S₁ S₂ : Finset (RWord spec.Col)} (hS₁ : IsFinSubtree S₁) (hsub : S₁ ⊆ S₂)
    {B₁ B₂ J₁ J₂ : ℕ} (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂)
    (o : B.FullObs S₂ B₂ J₂) : B.FullObs S₁ B₁ J₁ :=
  let f₁ := B.restrictBare hS₁ hsub o.1
  have hact_sub : B.activeSet f₁ ⊆ B.activeSet o.1 := fun w hw => by
    obtain ⟨hw₁, hsome⟩ := B.mem_activeSet.mp hw
    exact B.mem_activeSet.mpr ⟨hsub hw₁, hsome⟩
  ⟨f₁,
   (fun w k => o.2.1 ⟨w.1, hact_sub w.2⟩ ⟨k.1, k.2.trans_le hB⟩,
    fun j => ⟨fun w => (o.2.2 ⟨j.1, j.2.trans_le hJ⟩).1 ⟨w.1, hact_sub w.2⟩, by
      simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v hpos hle
      exact (Finset.mem_filter.mp (o.2.2 ⟨j.1, j.2.trans_le hJ⟩).2).2
        ⟨u.1, hact_sub u.2⟩ ⟨v.1, hact_sub v.2⟩ hpos hle⟩)⟩

theorem readObs_restrict {S₁ S₂ : Finset (RWord spec.Col)} (hS₁ : IsFinSubtree S₁)
    (hS₂ : IsFinSubtree S₂) (hsub : S₁ ⊆ S₂) {B₁ B₂ J₁ J₂ : ℕ} (hB : B₁ ≤ B₂) (hJ : J₁ ≤ J₂)
    (x : FullTree spec) (hx : x ∈ B.Supp) :
    B.restrictObs hS₁ hsub hB hJ (B.readObs S₂ hS₂ B₂ J₂ x hx) = B.readObs S₁ hS₁ B₁ J₁ x hx := by
  rfl

theorem restrictObs_id {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S) {nbits nmarks : ℕ}
    (o : B.FullObs S nbits nmarks) :
    B.restrictObs hS subset_rfl le_rfl le_rfl o = o := by
  rcases o with ⟨⟨f, hf⟩, b, dm⟩
  rfl

/-- Adding 1 bit preserves `obsWeight` sums over fibers! -/
theorem sum_obsWeight_succ_bits {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    (nbits nmarks : ℕ) (o : B.FullObs S nbits nmarks) :
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S (nbits + 1) nmarks =>
      B.restrictObs hS subset_rfl (Nat.le_succ nbits) le_rfl o' = o), B.obsWeight o') = B.obsWeight o := by
  rcases o with ⟨⟨f, hf⟩, b, dm⟩
  let fB : B.BareAssign S := ⟨f, hf⟩
  let mkB (last : B.activeSet fB → Bool) : B.FullObs S (nbits + 1) nmarks :=
    ⟨fB, (fun w k => if hk : k.1 < nbits then b w ⟨k.1, hk⟩ else last w, dm)⟩
  have hbij : (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S (nbits + 1) nmarks =>
        B.restrictObs hS subset_rfl (Nat.le_succ nbits) le_rfl o' = ⟨fB, b, dm⟩), B.obsWeight o') =
      ∑ last : B.activeSet fB → Bool, B.obsWeight (mkB last) := by
    symm
    refine Finset.sum_bij (fun last _ => mkB last) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro last _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
      funext w k; simp [restrictObs, mkB]; rfl
    · intro l₁ _ l₂ _ hEq
      have h1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)).1
      funext w
      have hw := congrFun (congrFun h1 w) ⟨nbits, Nat.lt_succ_self nbits⟩
      simpa [mkB] using hw
    · intro o' ho'
      have hres := (Finset.mem_filter.mp ho').2
      rcases o' with ⟨f', b', dm'⟩
      have hf' : f' = fB := congrArg Sigma.fst hres
      subst hf'
      have hp' : (fun w (k : Fin nbits) => b' w ⟨k.1, k.2.trans_le (Nat.le_succ nbits)⟩) = b ∧ dm' = dm := by
        have h := eq_of_heq (Sigma.mk.inj_iff.mp hres).2
        exact Prod.mk.inj h
      refine ⟨fun w => b' w ⟨nbits, Nat.lt_succ_self nbits⟩, Finset.mem_univ _, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ hp'.2.symm))
      funext w k
      by_cases hk : k.1 < nbits
      · simp only [mkB, hk, ↓reduceDIte, ← hp'.1]
      · have hkeq : k = ⟨nbits, Nat.lt_succ_self nbits⟩ := by
          ext; dsimp only; have h1 := k.2; have h2 := not_lt.mp hk; omega
        simp [mkB, hkeq]
  rw [hbij]
  have hconst : ∀ last : B.activeSet fB → Bool,
      B.obsWeight (mkB last) = B.obsWeight (⟨fB, b, dm⟩ : B.FullObs S nbits nmarks) / (2 : ℚ) ^ (B.activeSet fB).card := by
    intro last
    unfold obsWeight
    simp only [mkB]
    rw [Nat.mul_succ, pow_add]
    field_simp
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul]
  push_cast
  have h2ne : ((2 : ℚ) ^ (B.activeSet fB).card) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2ne]

/-- Adding 1 distance-mark level preserves `obsWeight` sums over fibers! -/
theorem sum_obsWeight_succ_marks {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    (nbits nmarks : ℕ) (o : B.FullObs S nbits nmarks) :
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S nbits (nmarks + 1) =>
      B.restrictObs hS subset_rfl le_rfl (Nat.le_succ nmarks) o' = o), B.obsWeight o') = B.obsWeight o := by
  rcases o with ⟨⟨f, hf⟩, b, dm⟩
  let fB : B.BareAssign S := ⟨f, hf⟩
  let mkM (mNew : {m // m ∈ ValidMarks (d := d) (B.activeSet fB) nmarks}) : B.FullObs S nbits (nmarks + 1) :=
    ⟨fB, (b, fun j => if hj : j.1 < nmarks then dm ⟨j.1, hj⟩ else
      (by have hjeq : nmarks = j.1 := by have h1 := j.2; have h2 := not_lt.mp hj; omega
          exact hjeq ▸ mNew))⟩
  have hbij : (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs S nbits (nmarks + 1) =>
        B.restrictObs hS subset_rfl le_rfl (Nat.le_succ nmarks) o' = ⟨fB, b, dm⟩), B.obsWeight o') =
      ∑ mNew : {m // m ∈ ValidMarks (d := d) (B.activeSet fB) nmarks}, B.obsWeight (mkM mNew) := by
    symm
    refine Finset.sum_bij (fun mNew _ => mkM mNew) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro mNew _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
      funext j; apply Subtype.ext; funext w; simp [restrictObs, mkM]; rfl
    · intro m₁ _ m₂ _ hEq
      have h1 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have h2 := congrFun (Prod.mk.inj h1).2 ⟨nmarks, Nat.lt_succ_self nmarks⟩
      simpa [mkM] using h2
    · intro o' ho'
      have hres := (Finset.mem_filter.mp ho').2
      rcases o' with ⟨f', b', dm'⟩
      have hf' : f' = fB := congrArg Sigma.fst hres
      subst hf'
      have hp' := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hres).2)
      refine ⟨dm' ⟨nmarks, Nat.lt_succ_self nmarks⟩, Finset.mem_univ _, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (Prod.ext hp'.1.symm ?_))
      funext j
      by_cases hj : j.1 < nmarks
      · simp only [mkM, hj, ↓reduceDIte, ← hp'.2]; rfl
      · have hjeq : j = ⟨nmarks, Nat.lt_succ_self nmarks⟩ := by
          ext; dsimp only; have h1 := j.2; have h2 := not_lt.mp hj; omega
        subst hjeq; simp [mkM]
  rw [hbij]
  have hconst : ∀ mNew : {m // m ∈ ValidMarks (d := d) (B.activeSet fB) nmarks},
      B.obsWeight (mkM mNew) =
        B.obsWeight (⟨fB, b, dm⟩ : B.FullObs S nbits nmarks) / ((ValidMarks (d := d) (B.activeSet fB) nmarks).card : ℚ) := by
    intro mNew
    unfold obsWeight
    simp only [mkM, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hpos : (0 : ℚ) < ((ValidMarks (d := d) (B.activeSet fB) nmarks).card : ℚ) :=
      Nat.cast_pos.mpr (B.validMarks_pos_of_bareAssign hS fB nmarks)
    field_simp
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hne : ((ValidMarks (d := d) (B.activeSet fB) nmarks).card : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (B.validMarks_pos_of_bareAssign hS fB nmarks)).ne'
  rw [mul_div_cancel₀ _ hne]

/-- Adding 1 max-depth leaf `u` preserves `obsWeight` sums over fibers! -/
theorem sum_obsWeight_insert_leaf {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    {u : RWord spec.Col} (hu_not : u ∉ S) (hu0 : u ≠ RWord.nil) (hup : u.parent ∈ S)
    (hmax : ∀ z ∈ S, z.1.length ≤ u.1.length)
    (nbits nmarks : ℕ) (o : B.FullObs S nbits nmarks) :
    (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
      B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = o), B.obsWeight o') = B.obsWeight o := by
  rcases o with ⟨f, b, dm⟩
  have hS' : IsFinSubtree (insert u S) :=
    ⟨Finset.mem_insert_of_mem hS.1, fun w hw hw0 => by
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact Finset.mem_insert_of_mem hup
      · exact Finset.mem_insert_of_mem (hS.2 w hwS hw0)⟩
  -- Split the fiber sum by the bare assignment `f'` extending `f`!
  let Fext : Finset (B.BareAssign (insert u S)) :=
    Finset.univ.filter fun f' => B.restrictBare hS (Finset.subset_insert u S) f' = f
  have hsplit : (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
        B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩), B.obsWeight o') =
      ∑ f' ∈ Fext, ∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
        o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩), B.obsWeight o' := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Fext]
      exact ⟨fun h => ⟨o'.1, congrArg Sigma.fst h, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · intro f₁ _ f₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro o' h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hsplit]
  -- For EACH `f' ∈ Fext`, the inner sum over `(b', dm')` equals `bareMass f' / (denom of f)`!
  have hinner : ∀ f' ∈ Fext,
      (∑ o' ∈ Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
        o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩), B.obsWeight o') =
      B.bareMass f' /
        ((2 : ℚ) ^ ((B.activeSet f).card * nbits) *
         ∏ j : Fin nmarks, ((ValidMarks (d := d) (B.activeSet f) j.1).card : ℚ)) := by
    intro f' hf'
    have hres : B.restrictBare hS (Finset.subset_insert u S) f' = f := (Finset.mem_filter.mp hf').2
    have hact_old : ∀ w ∈ S, w ∈ B.activeSet f' ↔ w ∈ B.activeSet f := fun w hwS => by
      simp only [mem_activeSet]
      have hEq : f'.1 ⟨w, Finset.mem_insert_of_mem hwS⟩ = f.1 ⟨w, hwS⟩ :=
        congrFun (congrArg Subtype.val hres) ⟨w, hwS⟩
      exact ⟨fun ⟨_, hs⟩ => ⟨hwS, hEq ▸ hs⟩, fun ⟨_, hs⟩ => ⟨Finset.mem_insert_of_mem hwS, hEq.symm ▸ hs⟩⟩
    by_cases huA : u ∈ B.activeSet f'
    · -- `u` is active in `f'`: `activeSet f' = insert u (activeSet f)`!
      have hact_eq : B.activeSet f' = insert u (B.activeSet f) := by
        ext w; simp only [Finset.mem_insert]
        constructor
        · intro hw
          by_cases hwu : w = u
          · exact Or.inl hwu
          · have hwS : w ∈ S := (Finset.mem_insert.mp (B.activeSet_subset f' hw)).resolve_left hwu
            exact Or.inr ((hact_old w hwS).mp hw)
        · rintro (rfl | hwA)
          · exact huA
          · exact (hact_old w (B.activeSet_subset f hwA)).mpr hwA
      have hu_notA : u ∉ B.activeSet f := fun h => hu_not (B.activeSet_subset f h)
      have hmaxA : ∀ z ∈ B.activeSet f, z.1.length ≤ u.1.length :=
        fun z hz => hmax z (B.activeSet_subset f hz)
      -- Count fibers: `b'` extends in `2^nbits` ways, each `dm' j` extends in `palette - |nbhd|` ways!
      let ExtDM (j : Fin nmarks) :=
        (ValidMarks (d := d) (insert u (B.activeSet f)) j.1).filter fun m' =>
          ∀ (v : B.activeSet f), m' ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = (dm j).1 v
      let ExtType := (Fin nbits → Bool) × ((j : Fin nmarks) → ExtDM j)
      have hcard_ext : (Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
          o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩)).card =
          2 ^ nbits * ∏ j : Fin nmarks, (RWord.paletteSize d (j.1 + 1) - (markNbhd (B.activeSet f) u j.1).card) := by
        have hbij : (Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
            o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩)).card =
            Fintype.card ExtType := by
          symm
          refine Finset.card_bij
            (fun (p : ExtType) _ =>
              (⟨f',
                (fun w k => if hwu : w.1 = u then p.1 k
                  else b ⟨w.1, (Finset.mem_insert.mp (hact_eq ▸ w.2)).resolve_left hwu⟩ k,
                 fun j => ⟨fun w => (p.2 j).1 ⟨w.1, hact_eq ▸ w.2⟩, by
                   have hm := (Finset.mem_filter.mp (p.2 j).2).1
                   simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                   intro v₁ v₂ hpos hle
                   exact hm ⟨v₁.1, hact_eq ▸ v₁.2⟩ ⟨v₂.1, hact_eq ▸ v₂.2⟩ hpos hle⟩)⟩ :
                B.FullObs (insert u S) nbits nmarks)) ?_ ?_ ?_
          · intro p _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hObs_ext : ∀ (o₁ o₂ : B.FullObs S nbits nmarks), o₁.1 = o₂.1 →
                (∀ w (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1) k,
                  o₁.2.1 ⟨w, h1⟩ k = o₂.2.1 ⟨w, h2⟩ k) →
                (∀ j w (h1 : w ∈ B.activeSet o₁.1) (h2 : w ∈ B.activeSet o₂.1),
                  (o₁.2.2 j).1 ⟨w, h1⟩ = (o₂.2.2 j).1 ⟨w, h2⟩) →
                o₁ = o₂ := by
              rintro ⟨f₁, b₁, dm₁⟩ ⟨f₂, b₂, dm₂⟩ hf' hb' hdm'
              dsimp only at hf'; subst hf'
              refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
              · funext w k; exact hb' w.1 w.2 w.2 k
              · funext j; apply Subtype.ext; funext w; exact hdm' j w.1 w.2 w.2
            exact hObs_ext _ _ hres
              (fun w _ hw k => by
                have hwu : w ≠ u := fun h => hu_notA (h ▸ hw)
                simp [restrictObs, hwu])
              (fun j w _ hw => by
                change (p.2 j).1 ⟨w, Finset.mem_insert_of_mem hw⟩ = (dm j).1 ⟨w, hw⟩
                exact (Finset.mem_filter.mp (p.2 j).2).2 ⟨w, hw⟩)
          · intro p₁ _ p₂ _ hEq
            have h2 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
            refine Prod.ext ?_ ?_
            · funext k
              have hk := congrFun (congrFun h2.1 ⟨u, huA⟩) k
              simpa using hk
            · funext j; apply Subtype.ext; funext ⟨w, hw⟩
              have hj := congrFun (congrArg Subtype.val (congrFun h2.2 j)) ⟨w, hact_eq.symm ▸ hw⟩
              exact hj
          · intro o' ho'
            rcases Finset.mem_filter.mp ho' with ⟨_, hf'eq, hro'⟩
            rcases o' with ⟨f'', b', dm'⟩
            dsimp only at hf'eq; subst hf'eq
            have hb_dm : (∀ (w : B.activeSet f) k, b' ⟨w.1, (hact_old w.1 (B.activeSet_subset f w.2)).mpr w.2⟩ k = b w k) ∧
                (∀ (j : Fin nmarks) (w : B.activeSet f), (dm' j).1 ⟨w.1, (hact_old w.1 (B.activeSet_subset f w.2)).mpr w.2⟩ = (dm j).1 w) := by
              cases hres
              have h2 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hro').2)
              exact ⟨fun w k => congrFun (congrFun h2.1 w) k,
                fun j w => congrFun (congrArg Subtype.val (congrFun h2.2 j)) w⟩
            refine ⟨(fun k => b' ⟨u, huA⟩ k, fun j => ⟨fun w => (dm' j).1 ⟨w.1, hact_eq.symm ▸ w.2⟩, by
              refine Finset.mem_filter.mpr ⟨?_, fun v => hb_dm.2 j v⟩
              simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
              intro v₁ v₂ hpos hle
              exact (Finset.mem_filter.mp (dm' j).2).2 ⟨v₁.1, hact_eq.symm ▸ v₁.2⟩ ⟨v₂.1, hact_eq.symm ▸ v₂.2⟩ hpos hle⟩),
              Finset.mem_univ _, ?_⟩
            refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
            · funext w k
              by_cases hwu : w.1 = u
              · simp only [hwu, ↓reduceDIte]
                have : w = ⟨u, huA⟩ := Subtype.ext hwu
                rw [this]
              · simp only [hwu, ↓reduceDIte]
                have hw2 : w.1 ∈ insert u (B.activeSet f) := (Finset.ext_iff.mp hact_eq w.1).mp w.2
                have hwA : w.1 ∈ B.activeSet f := (Finset.mem_insert.mp hw2).resolve_left hwu
                exact (hb_dm.1 ⟨w.1, hwA⟩ k).symm
            · funext j; apply Subtype.ext; funext w; rfl
        rw [hbij]
        simp only [ExtType, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_pi, Fintype.card_coe]
        congr 1
        refine Finset.prod_congr rfl fun j _ => card_mark_extensions hu_notA hmaxA j.1 (dm j).1 (dm j).2
      have hconst : ∀ o' ∈ Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
          o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩),
          B.obsWeight o' = B.bareMass f' /
            ((2 : ℚ) ^ (((B.activeSet f).card + 1) * nbits) *
             ∏ j : Fin nmarks, ((ValidMarks (d := d) (insert u (B.activeSet f)) j.1).card : ℚ)) := by
        intro o' ho'
        have hf'eq : o'.1 = f' := (Finset.mem_filter.mp ho').2.1
        unfold obsWeight
        rw [hf'eq, hact_eq, Finset.card_insert_of_notMem hu_notA]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_ext, nsmul_eq_mul]
      have hprod_eq : (∏ j : Fin nmarks, ((ValidMarks (d := d) (insert u (B.activeSet f)) j.1).card : ℚ)) =
          (∏ j : Fin nmarks, ((RWord.paletteSize d (j.1 + 1) - (markNbhd (B.activeSet f) u j.1).card : ℕ) : ℚ)) *
          (∏ j : Fin nmarks, ((ValidMarks (d := d) (B.activeSet f) j.1).card : ℚ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [card_validMarks_insert hu_notA hmaxA j.1, Nat.cast_mul]
      have hpos_m : ∀ j : Fin nmarks,
          0 < ((RWord.paletteSize d (j.1 + 1) - (markNbhd (B.activeSet f) u j.1).card : ℕ) : ℚ) := fun j => by
        have hpos_ins := B.validMarks_pos_of_bareAssign hS' f' j.1
        rw [hact_eq, card_validMarks_insert hu_notA hmaxA j.1] at hpos_ins
        exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hpos_ins)
      rw [hprod_eq, add_mul, one_mul, pow_add]
      have hne1 : (∏ j : Fin nmarks, ((RWord.paletteSize d (j.1 + 1) - (markNbhd (B.activeSet f) u j.1).card : ℕ) : ℚ)) ≠ 0 :=
        (Finset.prod_pos fun j _ => hpos_m j).ne'
      have hne2 : ((2 : ℚ) ^ nbits) ≠ 0 := by positivity
      have hne3 : (∏ j : Fin nmarks, ((ValidMarks (d := d) (B.activeSet f) j.1).card : ℚ)) ≠ 0 :=
        (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (B.validMarks_pos_of_bareAssign hS f j.1)).ne'
      have hne4 : ((2 : ℚ) ^ ((B.activeSet f).card * nbits)) ≠ 0 := by positivity
      push_cast
      field_simp
    · -- `u` is NOT active in `f'`: `activeSet f' = activeSet f`, unique extension!
      have hact_eq : B.activeSet f' = B.activeSet f := by
        ext w
        constructor
        · intro hw
          have hwu : w ≠ u := fun h => huA (h ▸ hw)
          exact (hact_old w ((Finset.mem_insert.mp (B.activeSet_subset f' hw)).resolve_left hwu)).mp hw
        · intro hw
          exact (hact_old w (B.activeSet_subset f hw)).mpr hw
      let o_uniq : B.FullObs (insert u S) nbits nmarks :=
        ⟨f', (fun w => b ⟨w.1, hact_eq ▸ w.2⟩,
          fun j => ⟨fun w => (dm j).1 ⟨w.1, hact_eq ▸ w.2⟩, by
            simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
            intro v₁ v₂ hpos hle
            exact (Finset.mem_filter.mp (dm j).2).2 ⟨v₁.1, hact_eq ▸ v₁.2⟩ ⟨v₂.1, hact_eq ▸ v₂.2⟩ hpos hle⟩)⟩
      have hsing : Finset.univ.filter (fun o' : B.FullObs (insert u S) nbits nmarks =>
          o'.1 = f' ∧ B.restrictObs hS (Finset.subset_insert u S) le_rfl le_rfl o' = ⟨f, b, dm⟩) = {o_uniq} := by
        ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hf'eq, hro'⟩
          rcases o' with ⟨f'', b', dm'⟩; dsimp only at hf'eq; subst hf'eq
          cases hres
          have h2 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hro').2)
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · funext w k; exact congrFun (congrFun h2.1 ⟨w.1, hact_eq ▸ w.2⟩) k
          · funext j; apply Subtype.ext; funext w
            exact congrFun (congrArg Subtype.val (congrFun h2.2 j)) ⟨w.1, hact_eq ▸ w.2⟩
        · rintro rfl
          refine ⟨rfl, ?_⟩
          cases hres
          exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl rfl))
      rw [hsing, Finset.sum_singleton]
      unfold obsWeight
      dsimp only [o_uniq]
      rw [hact_eq]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, B.sum_bareMass_insert_leaf hS hu_not hu0 hup hmax f]
  rfl


end BalancedStars
end TreeMarkov
end Paper3
