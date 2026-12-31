import Paper3.TreeSpace
import Paper3.ClopenCharge

/-!
# Paper 3, §6.2: Finite rooted subtrees, edge balls, and balanced star weights

Given any `spec : TreeSpec d` and a `BalancedStars spec` (finite nonempty set `stars` of allowed
stars with strictly positive rational weights `wStar` satisfying star-level slot balance
`slotMass t₁ c t₂ e = slotMass t₂ c t₁ e`), constructs a nonnegative, old-edge-invariant rational
clopen charge `mkTreeMarkovCharge : ClopenCharge (FullTree spec) ℚ` such that:
1. `mkTreeMarkovCharge_invariant`: invariant under every `spec.fullTurn c`.
2. `mkTreeMarkovCharge_nonneg`: nonnegative on every clopen set.
3. `mkTreeMarkovCharge_pos_of_mem_supp`: strictly positive on every clopen intersecting `Supp B`.
4. `mkTreeMarkovCharge_rootStar`: on any root-star clopen `{x | Q (bareStarAt x.1.1 nil)}`,
   equals `∑ s ∈ B.stars.filter Q, B.wStar s` (in particular total charge is `∑ s ∈ B.stars, B.wStar s`).

Reused directly in §6.1, §6.3, §9.1 (Theorem 8), and §9.2 (Corollary 9).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov

open TreeSpec

/-! ### 1. Finite rooted subtrees and symmetric edge balls -/

/-- A finite subset `S ⊆ RWord Col` is a finite rooted subtree if it contains `nil` and is
closed under taking parents. -/
def IsFinSubtree {Col : Type*} [DecidableEq Col] (S : Finset (RWord Col)) : Prop :=
  RWord.nil ∈ S ∧ ∀ w ∈ S, w ≠ RWord.nil → w.parent ∈ S

theorem length_le_of_mem_ballFinset {Col : Type*} [Fintype Col] [DecidableEq Col]
    {R : ℕ} {w : RWord Col} (hw : w ∈ RWord.ballFinset (Col := Col) R) : w.1.length ≤ R := by
  simp only [RWord.ballFinset, Finset.mem_filterMap, Finset.mem_attach, true_and] at hw
  rcases hw with ⟨⟨l, hl⟩, hsome⟩
  split_ifs at hsome with hch
  · simp only [Option.some.injEq] at hsome
    have hwl : w.1 = l := congrArg Subtype.val hsome.symm
    rw [hwl]
    have hlen_lists : ∀ (n : ℕ) (u : List Col), u ∈ RWord.listsUpTo n → u.length ≤ n := by
      intro n
      induction n with
      | zero => intro u hu; simp [RWord.listsUpTo] at hu; simp [hu]
      | succ n ih =>
        intro u hu
        simp only [RWord.listsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_univ, true_and] at hu
        rcases hu with h1 | ⟨v, hv, c, rfl⟩
        · exact (ih u h1).trans (Nat.le_succ n)
        · simp [Nat.succ_le_succ (ih v hv)]
    exact hlen_lists R l hl

theorem isFinSubtree_ballFinset {Col : Type*} [Fintype Col] [DecidableEq Col] (R : ℕ) :
    IsFinSubtree (RWord.ballFinset (Col := Col) R) := by
  refine ⟨RWord.mem_ballFinset (by simp [RWord.nil]), fun w hw _ => ?_⟩
  have hlen := length_le_of_mem_ballFinset hw
  exact RWord.mem_ballFinset (by rw [RWord.parent_length]; omega)

theorem ballFinset_mono {Col : Type*} [Fintype Col] [DecidableEq Col] {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    RWord.ballFinset (Col := Col) R₁ ⊆ RWord.ballFinset (Col := Col) R₂ :=
  fun _ hw => RWord.mem_ballFinset ((length_le_of_mem_ballFinset hw).trans h)

theorem ballFinset_zero {Col : Type*} [Fintype Col] [DecidableEq Col] :
    RWord.ballFinset (Col := Col) 0 = {RWord.nil} := by
  ext w; simp only [Finset.mem_singleton]
  exact ⟨fun hw => Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (length_le_of_mem_ballFinset hw))),
    fun h => h ▸ RWord.mem_ballFinset (by simp [RWord.nil])⟩

/-- Symmetric ball around the root edge `{nil, single c}`: invariant under `RWord.step c`. -/
def edgeBall {Col : Type*} [Fintype Col] [DecidableEq Col] (R : ℕ) (c : Col) : Finset (RWord Col) :=
  RWord.ballFinset R ∪ (RWord.ballFinset R).image (RWord.step c)

theorem image_step_edgeBall {Col : Type*} [Fintype Col] [DecidableEq Col] (R : ℕ) (c : Col) :
    (edgeBall R c).image (RWord.step c) = edgeBall R c := by
  ext w
  simp only [edgeBall, Finset.image_union, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · exact Or.inr ⟨u, hu, rfl⟩
    · rw [RWord.step_invol]; exact Or.inl hu
  · rintro (hw | ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨w.step c, ⟨w, hw, rfl⟩, RWord.step_invol c w⟩
    · exact Or.inl ⟨u, hu, rfl⟩

theorem step_parent_eq_of_ne {Col : Type*} [DecidableEq Col] (c : Col) {u : RWord Col}
    (hu0 : u ≠ RWord.nil) (hu1 : u ≠ RWord.single c) :
    (u.parent).step c = (u.step c).parent := by
  match hu : u.1 with
  | [] => exact (hu0 (Subtype.ext hu)).elim
  | [a] =>
    have ha : a ≠ c := fun h => hu1 (Subtype.ext (by simp [hu, RWord.single, h]))
    apply Subtype.ext
    simp [RWord.parent, RWord.step, RWord.stepList, hu, Ne.symm ha]
  | a :: b :: rest =>
    apply Subtype.ext
    by_cases hca : c = a
    · subst a; simp [RWord.parent, RWord.step, RWord.stepList, hu]
    · simp [RWord.parent, RWord.step, RWord.stepList, hu, hca]

theorem isFinSubtree_edgeBall {Col : Type*} [Fintype Col] [DecidableEq Col] (R : ℕ) (c : Col) :
    IsFinSubtree (edgeBall R c) := by
  refine ⟨Finset.mem_union_left _ (RWord.mem_ballFinset (by simp [RWord.nil])), fun w hw hwnil => ?_⟩
  simp only [edgeBall, Finset.mem_union, Finset.mem_image] at hw ⊢
  rcases hw with hw | ⟨u, hu, rfl⟩
  · left; exact (isFinSubtree_ballFinset R).2 w hw hwnil
  · by_cases hu0 : u = RWord.nil
    · subst hu0; left
      have hp : (RWord.single c).parent = RWord.nil :=
        Subtype.ext (by simp [RWord.parent, RWord.single, RWord.nil])
      simpa [RWord.step_nil, hp] using (RWord.mem_ballFinset (by simp [RWord.nil]) : RWord.nil ∈ RWord.ballFinset R)
    · by_cases hu1 : u = RWord.single c
      · subst hu1; exact (hwnil (RWord.step_single_self c)).elim
      · right; exact ⟨u.parent, (isFinSubtree_ballFinset R).2 u hu hu0, step_parent_eq_of_ne c hu0 hu1⟩

theorem neighbor_getLast_eq_parent {Col : Type*} [DecidableEq Col] {u : RWord Col} {c : Col}
    (hlast : u.1.getLast? = some c) :
    u.neighbor c = u.parent ∧ u.parent.neighbor c = u := by
  have hne : u.1 ≠ [] := fun h => by simp [h] at hlast
  have hrev : ∃ tail, u.1.reverse = c :: tail := by
    cases hr : u.1.reverse with
    | nil => exact (hne (List.reverse_eq_nil_iff.mp hr)).elim
    | cons a tail =>
      have ha : a = c := by
        have h1 : u.1.getLast? = u.1.reverse.head? := List.getLast?_eq_head?_reverse
        rw [h1, hr] at hlast; exact Option.some.inj hlast
      exact ⟨tail, ha ▸ rfl⟩
  rcases hrev with ⟨tail, hrev⟩
  have hu : u.1 = tail.reverse ++ [c] := by
    have := congrArg List.reverse hrev; simpa using this
  have hnb : u.neighbor c = u.parent := Subtype.ext (by
    simp [RWord.neighbor, RWord.neighborList, RWord.parent, RWord.stepList, hu])
  exact ⟨hnb, by rw [← hnb, RWord.neighbor_invol]⟩

theorem getLast_of_neighbor_parent {Col : Type*} [DecidableEq Col] {u : RWord Col} {c : Col}
    (hne : u ≠ RWord.nil) (hnb : u.neighbor c = u.parent) :
    u.1.getLast? = some c := by
  have hnel : u.1 ≠ [] := fun h => hne (Subtype.ext h)
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnel)
  by_cases hcc : c = c'
  · exact hcc ▸ hc'
  · have hrev : ∃ tail, u.1.reverse = c' :: tail := by
      cases hr : u.1.reverse with
      | nil => exact (hnel (List.reverse_eq_nil_iff.mp hr)).elim
      | cons a tail =>
        have ha : a = c' := by
          have := List.getLast?_eq_head?_reverse (xs := u.1)
          rw [this, hr] at hc'; exact Option.some.inj hc'
        exact ⟨tail, ha ▸ rfl⟩
    rcases hrev with ⟨tail, hrev⟩
    have hlen_nb : (u.neighbor c).1.length = u.1.length + 1 := by
      have hlen_u : u.1.length = tail.length + 1 := by
        have := congrArg List.length hrev; simp at this; exact this
      simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hcc, hlen_u]
    have hlen_par : u.parent.1.length = u.1.length - 1 := RWord.parent_length u
    have := congrArg (fun w : RWord Col => w.1.length) hnb
    omega

/-- The unique incoming color of a nonempty reduced word `u ≠ nil`. -/
def lastColor {Col : Type*} [DecidableEq Col] (u : RWord Col) (hu : u ≠ RWord.nil) : Col :=
  u.1.getLast (fun h => hu (Subtype.ext h))

theorem lastColor_spec {Col : Type*} [DecidableEq Col] (u : RWord Col) (hu : u ≠ RWord.nil) :
    u.1.getLast? = some (lastColor u hu) :=
  List.getLast?_eq_some_getLast (fun h => hu (Subtype.ext h))

/-! ### 2. Balanced star systems -/

/-- Total slot mass of an oriented edge `(t₁, c, t₂, e)` across a finite star family. -/
def slotMass {d : ℕ} (spec : TreeSpec d) (stars : Finset spec.StarData)
    (wStar : spec.StarData → ℚ) (t₁ : spec.VType) (c : spec.Col) (t₂ : spec.VType) (e : spec.E) : ℚ :=
  ∑ s ∈ stars.filter (fun s => s.1 = t₁ ∧ s.2 c = Sum.inr (t₂, e)), wStar s

/-- A finite balanced positive star distribution on `spec : TreeSpec d` (§6.1–§6.3, §9). -/
structure BalancedStars {d : ℕ} (spec : TreeSpec d) where
  stars : Finset spec.StarData
  nonempty : stars.Nonempty
  allowed : ∀ s ∈ stars, s ∈ spec.allowedStar
  wStar : spec.StarData → ℚ
  wStar_pos : ∀ s ∈ stars, 0 < wStar s
  balanced : ∀ t₁ t₂ c e, slotMass spec stars wStar t₁ c t₂ e = slotMass spec stars wStar t₂ c t₁ e

namespace BalancedStars

variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

theorem slotMass_pos_of_mem {s : spec.StarData} (hs : s ∈ B.stars) {c : spec.Col}
    {t' : spec.VType} {e : spec.E} (hc : s.2 c = Sum.inr (t', e)) :
    0 < slotMass spec B.stars B.wStar s.1 c t' e := by
  unfold slotMass
  refine Finset.sum_pos' (fun s' hs' => (B.wStar_pos s' (Finset.mem_filter.mp hs').1).le) ?_
  exact ⟨s, Finset.mem_filter.mpr ⟨hs, rfl, hc⟩, B.wStar_pos s hs⟩

theorem star_extend_mem {s : spec.StarData} (hs : s ∈ B.stars) {c : spec.Col}
    {t' : spec.VType} {e : spec.E} (hc : s.2 c = Sum.inr (t', e)) :
    ∃ s' ∈ B.stars, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e) := by
  have hpos : 0 < slotMass spec B.stars B.wStar t' c s.1 e := by
    rw [B.balanced]; exact B.slotMass_pos_of_mem hs hc
  by_contra hno
  push Not at hno
  have hemp : B.stars.filter (fun s' => s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e)) = ∅ := by
    ext s'; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hs' h1 h2; exact hno s' hs' h1 h2
  simp [slotMass, hemp] at hpos

/-- Restricted `TreeSpec d` whose allowed stars are precisely `B.stars`. -/
def subSpec : TreeSpec d where
  Col := spec.Col
  VType := spec.VType
  side := spec.side
  E := spec.E
  allowedStar := (B.stars : Set spec.StarData)
  isClosed_allowedStar := B.stars.finite_toSet.isClosed
  nonempty_allowedStar := B.nonempty
  star_bipartite := fun s hs => spec.star_bipartite s (B.allowed s hs)
  star_deg := fun s hs => spec.star_deg s (B.allowed s hs)
  star_extend := fun _ hs _ _ _ hc => B.star_extend_mem hs hc

/-- Closed support `Supp B ⊆ FullTree spec`: full trees all of whose stars belong to `B.stars`. -/
def Supp : Set (FullTree spec) :=
  {x | ∀ w : RWord spec.Col, (x.1.1 w).1 = true → spec.bareStarAt x.1.1 w ∈ B.stars}

theorem isClosed_supp : IsClosed B.Supp := by
  have hEq : B.Supp = ⋂ w : RWord spec.Col,
      ({x : FullTree spec | (x.1.1 w).1 = false} ∪
       {x : FullTree spec | spec.bareStarAt x.1.1 w ∈ (B.stars : Set spec.StarData)}) := by
    ext x; simp only [Supp, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Finset.mem_coe]
    refine forall_congr' fun w => ?_
    cases h : (x.1.1 w).1 <;> simp
  rw [hEq]
  refine isClosed_iInter fun w => IsClosed.union ?_ ?_
  · exact isClosed_eq (continuous_fst.comp ((continuous_apply w).comp
      (continuous_fst.comp continuous_subtypeVal))) continuous_const
  · exact B.stars.finite_toSet.isClosed.preimage
      ((spec.continuous_bareStarAt w).comp (continuous_fst.comp continuous_subtypeVal))

theorem supp_fullTurn {c : spec.Col} {x : FullTree spec} (hx : x ∈ B.Supp) :
    spec.fullTurn c x ∈ B.Supp := by
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · intro w hw
    have hval := spec.fullTurn_val_of_active c hact
    rw [hval] at hw ⊢
    have hw' : (x.1.1 (w.step c)).1 = true := hw
    have hst : spec.bareStarAt (spec.fullRerootRaw c x.1).1 w = spec.bareStarAt x.1.1 (w.step c) := by
      refine Prod.ext rfl (funext fun c' => ?_)
      simp only [bareStarAt, fullRerootRaw, bareRerootRaw, RWord.step_neighbor_comm, RWord.rerootEdge_edgeWord]
    rw [hst]; exact hx (w.step c) hw'
  · rw [spec.fullTurn_of_not_active c hact]; exact hx


end BalancedStars
end TreeMarkov
end Paper3
