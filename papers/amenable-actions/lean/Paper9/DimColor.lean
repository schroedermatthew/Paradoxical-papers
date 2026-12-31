import Paper9.EmbedDimension

/-! A finite clopen coloring of the finite-step graph of a free action.
First color by the shortest distinguishing prefix. Recolor these
countably many independent layers greedily using a finite palette. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
open Embed

variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    [ContinuousConstSMul H X]

def first (U : ℕ → X → Prop) (h : ∀ x, ∃ n, U n x) (x : X) := Nat.find (h x)

omit [TopologicalSpace X] in
theorem first_spec (U : ℕ → X → Prop) (h : ∀ x, ∃ n, U n x) (x : X) :
    U (first U h x) x := Nat.find_spec (h x)

theorem first_lc (U : ℕ → X → Prop) (l : ∀ n, LC (U n)) (h : ∀ x, ∃ n, U n x) :
    LC (first U h) := by
  unfold first
  intro x
  let r := Nat.find (h x)
  filter_upwards [(range (r+1)).eventually_all.mpr fun n _ => l n x] with y he
  have le : Nat.find (h y) ≤ r := Nat.find_min' _ (Eq.mpr
    (he r (mem_range.mpr (Nat.lt_succ_self r))) (Nat.find_spec (h x)))
  exact le_antisymm le (Nat.find_min' _ (Eq.mp
    (he _ (mem_range.mpr (Nat.lt_succ_of_le le))) (Nat.find_spec (h y))))

theorem priority [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    (free : Free H X) (C : Finset H) :
    ∃ f : X → ℕ, LC f ∧ ∀ g ∈ C, ∀ x, f (g • x) = f x → g = 1 := by
  let d := digits X
  let U (n : ℕ) (x : X) := ∀ g ∈ C, g ≠ 1 → d.code n (g • x) ≠ d.code n x
  have cov (x : X) : ∃ n, U n x := by
    apply Eventually.exists (f := atTop)
    apply C.eventually_all.mpr
    intro g _
    by_cases a : g = 1
    · exact Eventually.of_forall fun _ hn => (hn a).elim
    have ne : g • x ≠ x := fun eq => a (free x (eq.trans (one_smul H x).symm))
    exact (d.separate ne).mono fun _ he _ => he
  have lc (n : ℕ) : LC (U n) := by
    intro x
    filter_upwards [d.lc n x,C.eventually_all.mpr fun g _ =>
      (d.lc n).comp (continuous_const_smul g) x] with y e he
    apply propext
    constructor
    · intro h g hg hne
      rw [← he g hg,← e]
      exact h g hg hne
    · intro h g hg hne
      rw [he g hg,e]
      exact h g hg hne
  let k := first U cov
  refine ⟨fun x => Nat.pair (k x) (d.code (k x) x),?_,?_⟩
  · intro x
    filter_upwards [first_lc U lc cov x,d.lc (k x) x] with y h e
    change k y = k x at h
    rw [h,e]
  · intro g hg x e
    have q := congrArg Nat.unpair e
    rw [Nat.unpair_pair,Nat.unpair_pair] at q
    have u := congrArg Prod.fst q
    have v := congrArg Prod.snd q
    change k (g • x) = k x at u
    change d.code (k (g • x)) (g • x) = d.code (k x) x at v
    rw [u] at v
    by_contra hn
    exact first_spec U cov x g hg hn v

variable (B : Finset H)

omit [Group H] in
private theorem missing (f : ↥B → Fin (B.card+1)) :
    ∃ i : Fin (B.card+1), ∀ g, f g ≠ i := by
  have lt : (univ.image f).card < (univ : Finset (Fin (B.card+1))).card := by
    simpa using (Nat.lt_succ_of_le (card_image_le (f := f) (s := univ)))
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i,fun g e => hi (mem_image.mpr ⟨g,mem_univ _,e⟩)⟩

private def fresh (f : ↥B → Fin (B.card+1)) := (missing B f).choose

private def paint (r : X → ℕ) : ℕ → X → Fin (B.card+1)
  | 0 => fun _ => 0
  | n+1 => fun x => if r x = n then
      fresh B (fun g => paint r n (g.val • x)) else paint r n x

private theorem paint_lc {r : X → ℕ} (h : LC r) (n : ℕ) : LC (paint B r n) := by
  induction n with
  | zero => intro x; exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    intro x
    filter_upwards [h x,ih x,B.eventually_all.mpr fun g _ =>
      ih.comp (continuous_const_smul g) x] with y e v w
    have a : (fun g : ↥B => paint B r n (g.val • y)) =
        (fun g : ↥B => paint B r n (g.val • x)) := funext fun g => w g.val g.property
    simp only [paint,e,v,a]

private def finalColor (r : X → ℕ) (x : X) := paint B r (r x + 1) x

omit [TopologicalSpace X] [ContinuousConstSMul H X] in
private theorem stable (r : X → ℕ) (x : X) (n : ℕ) (h : r x < n) :
    paint B r n x = finalColor B r x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : r x = n
    · subst n; rfl
    simp only [paint,q,ite_false]
    exact ih (by omega)

omit [TopologicalSpace X] [ContinuousConstSMul H X] in
private theorem diff (r : X → ℕ) (g : H) (hg : g ∈ B) (x : X) (h : r (g • x) < r x) :
    finalColor B r (g • x) ≠ finalColor B r x := by
  rw [← stable B r _ _ h]
  unfold finalColor
  conv_rhs => simp only [paint,ite_true]
  exact (missing B (fun a => paint B r (r x) (a.val • x))).choose_spec ⟨g,hg⟩

theorem coloring [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    (free : Free H X) (C : Finset H) :
    ∃ (b : ℕ) (f : X → Fin b), IsLocallyConstant f ∧ ∀ g ∈ C, ∀ x, f (g • x) = f x → g = 1 := by
  let A := C ∪ C⁻¹
  obtain ⟨r,hr,sep⟩ := priority free C
  refine ⟨_,finalColor A r,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,?_⟩
  · intro x
    filter_upwards [hr x,paint_lc A hr (r x + 1) x] with y e v
    unfold finalColor
    rw [e,v]
  · intro g hg x eq
    rcases lt_trichotomy (r (g • x)) (r x) with h|h|h
    · exact (diff A r g (mem_union_left _ hg) x h eq).elim
    · exact sep g hg x h
    have k := diff A r g⁻¹ (mem_union_right _ (by simpa using hg : g⁻¹ ∈ C⁻¹)) (g • x)
    rw [inv_smul_smul] at k
    exact (k h eq.symm).elim

end Paper9.Dim
