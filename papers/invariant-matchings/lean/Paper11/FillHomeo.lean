import Paper11.Fill
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Paper 11: homeomorphisms between spaces with filling pairs (rule 2 of Section 4.1)

Two spaces with filling pairs of equal totals have a homeomorphism that carries one pair to the other. The proof goes back and forth through
the countably many clopen sets of the two spaces. At each stage there is a finite clopen partition of each side. The cells carry labels, and
cells with equal labels have equal values. A label is the list of the answers to the tests used so far.
-/

namespace Paper11

open Set Function TopologicalSpace

section Tests

variable {Z : Type*} [TopologicalSpace Z]

open Classical in
theorem locallyConstant_test {V : Set Z} (hV : IsClopen V) : IsLocallyConstant fun z => decide (z ∈ V) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  by_cases hz : z ∈ V
  · filter_upwards [hV.2.mem_nhds hz] with z' hz'
    simp [hz, hz']
  · filter_upwards [hV.1.isOpen_compl.mem_nhds hz] with z' hz'
    simp [hz, show z' ∉ V from hz']

open Classical in
theorem test_nil (V : Set Z) (c : Z → List Bool) : (fun z => decide (z ∈ V) :: c z) ⁻¹' {[]} = ∅ := by ext z; simp

open Classical in
theorem test_true (V : Set Z) (c : Z → List Bool) (t : List Bool) : (fun z => decide (z ∈ V) :: c z) ⁻¹' {true :: t} = c ⁻¹' {t} ∩ V := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, List.cons.injEq, decide_eq_true_eq, mem_inter_iff]
  tauto

open Classical in
theorem test_false (V : Set Z) (c : Z → List Bool) (t : List Bool) : (fun z => decide (z ∈ V) :: c z) ⁻¹' {false :: t} = c ⁻¹' {t} \ V := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, List.cons.injEq, decide_eq_false_iff_not, mem_sdiff]
  tauto

end Tests

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]
  {κ : Charge X (F × Γ)} {ν : Charge Y (F × Γ)}

/-- Two labeled partitions in which cells with equal labels have equal values. -/
structure Labels (κ : Charge X (F × Γ)) (ν : Charge Y (F × Γ)) where
  a : X → List Bool
  b : Y → List Bool
  lc : IsLocallyConstant a
  lc' : IsLocallyConstant b
  eq : ∀ t, κ (a ⁻¹' {t}) = ν (b ⁻¹' {t})

namespace Labels

/-- The two sides exchanged. -/
def swap (s : Labels κ ν) : Labels ν κ := ⟨s.b, s.a, s.lc', s.lc, fun t => (s.eq t).symm⟩

/-- A cell on one side can be cut like a given cell of equal value on the other side. -/
theorem exists_cut (h : FillsOn κ univ) (h' : FillsOn ν univ) {A W : Set X} {B : Set Y} (hA : IsClopen A) (hB : IsClopen B)
    (e : κ A = ν B) (hW : IsClopen W) : ∃ W' ⊆ B, IsClopen W' ∧ ν W' = κ (A ∩ W) := by
  rcases (A ∩ W).eq_empty_or_nonempty with h1 | h1
  · exact ⟨∅, empty_subset _, isClopen_empty, by rw [h1, ν.empty, κ.empty]⟩
  rcases (A \ W).eq_empty_or_nonempty with h2 | h2
  · exact ⟨B, subset_rfl, hB, by rw [inter_eq_left.2 (sdiff_eq_empty.1 h2), e]⟩
  have h3 := h.pos _ (subset_univ _) (hA.inter hW) h1
  have h4 := h.pos _ (subset_univ _) (hA.diff hW) h2
  have h5 := congrArg Prod.fst (κ.inter_add_diff hA hW)
  rw [Prod.fst_add] at h5
  obtain ⟨W', h6, h7, h8⟩ := h'.fill B (subset_univ _) hB (κ (A ∩ W)).1 h3 (by rw [← e]; linarith) (κ (A ∩ W)).2
  exact ⟨W', h6, h7, h8⟩

open Classical in
/-- One more test on the first side can be answered on the second side. -/
theorem exists_test [CompactSpace Y] (h : FillsOn κ univ) (h' : FillsOn ν univ) (s : Labels κ ν) {W : Set X} (hW : IsClopen W) :
    ∃ (s' : Labels κ ν) (W' : Set Y), IsClopen W' ∧ (∀ x, s'.a x = decide (x ∈ W) :: s.a x) ∧ ∀ y, s'.b y = decide (y ∈ W') :: s.b y := by
  choose R h1 h2 h3 using fun t => exists_cut h h' (s.lc.isClopen_fiber t) (s.lc'.isClopen_fiber t) (s.eq t) hW
  let W' : Set Y := {y | y ∈ R (s.b y)}
  have h4 : ∀ t, s.b ⁻¹' {t} ∩ W' = R t := fun t => by
    ext y
    constructor
    · rintro ⟨h5, h6⟩
      have h7 : s.b y = t := h5
      exact h7 ▸ h6
    · intro h5
      have h7 : s.b y = t := h1 t h5
      exact ⟨h7, show y ∈ R (s.b y) from h7.symm ▸ h5⟩
  have h5 : IsClopen W' := by
    have h6 : W' = ⋃ t ∈ s.lc'.range_finite.toFinset, R t := by
      ext y
      simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
      constructor
      · exact fun h7 => ⟨s.b y, ⟨y, rfl⟩, h7⟩
      · rintro ⟨t, -, h7⟩
        exact ((h4 t).symm ▸ h7 : y ∈ s.b ⁻¹' {t} ∩ W').2
    rw [h6]
    exact isClopen_biUnion_finset fun t _ => h2 t
  refine ⟨⟨fun x => decide (x ∈ W) :: s.a x, fun y => decide (y ∈ W') :: s.b y, ?_, ?_, fun t => ?_⟩, W', h5, fun _ => rfl, fun _ => rfl⟩
  · exact ((locallyConstant_test hW).prodMk s.lc).comp fun q : Bool × List Bool => q.1 :: q.2
  · exact ((locallyConstant_test h5).prodMk s.lc').comp fun q : Bool × List Bool => q.1 :: q.2
  · have h10 : ∀ t, κ (s.a ⁻¹' {t} ∩ W) = ν (s.b ⁻¹' {t} ∩ W') := fun t => by rw [h4]; exact (h3 t).symm
    rcases t with _ | ⟨_ | _, t⟩
    · rw [test_nil, test_nil, κ.empty, ν.empty]
    · have h8 := κ.inter_add_diff (s.lc.isClopen_fiber t) hW
      have h9 := ν.inter_add_diff (s.lc'.isClopen_fiber t) h5
      have h11 : κ (s.a ⁻¹' {t}) = ν (s.b ⁻¹' {t}) := s.eq t
      rw [test_false, test_false]
      have h12 : κ (s.a ⁻¹' {t} ∩ W) + κ (s.a ⁻¹' {t} \ W) = κ (s.a ⁻¹' {t}) := h8
      have h13 : ν (s.b ⁻¹' {t} ∩ W') + ν (s.b ⁻¹' {t} \ W') = ν (s.b ⁻¹' {t}) := h9
      rw [← h11, ← h12, h10] at h13
      exact (add_left_cancel h13).symm
    · rw [test_true, test_true]; exact h10 t

open Classical in
/-- One stage of the back and forth: a test on the first side, and then a test on the second side. -/
theorem exists_stage [CompactSpace X] [CompactSpace Y] (h : FillsOn κ univ) (h' : FillsOn ν univ) (s : Labels κ ν) {W : Set X} (hW : IsClopen W)
    {V : Set Y} (hV : IsClopen V) : ∃ (s' : Labels κ ν) (W' : Set Y) (V' : Set X), IsClopen W' ∧ IsClopen V' ∧
      (∀ x, s'.a x = decide (x ∈ V') :: decide (x ∈ W) :: s.a x) ∧ ∀ y, s'.b y = decide (y ∈ V) :: decide (y ∈ W') :: s.b y := by
  obtain ⟨s₁, W', h1, h2, h3⟩ := s.exists_test h h' hW
  obtain ⟨s₂, V', h4, h5, h6⟩ := s₁.swap.exists_test h' h hV
  exact ⟨s₂.swap, W', V', h1, h4, fun x => (h6 x).trans (congrArg _ (h2 x)), fun y => (h5 y).trans (congrArg _ (h3 y))⟩

end Labels

/-- Points that lie in the same clopen sets are equal. -/
theorem eq_of_clopens {Z : Type*} [TopologicalSpace Z] [TotallySeparatedSpace Z] {x x' : Z} (h : ∀ W, IsClopen W → x ∈ W → x' ∈ W) : x = x' := by
  by_contra hne
  obtain ⟨W, hW, h1, h2⟩ := exists_isClopen_of_totally_separated hne
  exact h2 (h W hW h1)

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [TotallyDisconnectedSpace Y]

open Classical in
/-- **Rule 2 of Section 4.1 (matching).** Two spaces with filling pairs of equal totals have a homeomorphism that carries one pair to the
other. -/
theorem FillsOn.exists_homeo (h : FillsOn κ univ) (h' : FillsOn ν univ) (e : κ univ = ν univ) :
    ∃ f : X ≃ₜ Y, ∀ U, IsClopen U → ν (f '' U) = κ U := by
  -- the clopen sets of both sides in sequences
  have hX : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  have hY : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨cX, hcX⟩ := exists_surjective_nat (Clopens X)
  obtain ⟨cY, hcY⟩ := exists_surjective_nat (Clopens Y)
  choose next W' V' hW' hV' h1 h2 using fun (n : ℕ) (s : Labels κ ν) => s.exists_stage h h' (cX n).isClopen (cY n).isClopen
  let s₀ : Labels κ ν := ⟨fun _ => [], fun _ => [], IsLocallyConstant.const _, IsLocallyConstant.const _, fun t => by
    by_cases ht : t = []
    · subst ht
      have h3 : (fun _ : X => ([] : List Bool)) ⁻¹' {[]} = univ := by ext; simp
      have h4 : (fun _ : Y => ([] : List Bool)) ⁻¹' {[]} = univ := by ext; simp
      rw [h3, h4, e]
    · have h3 : (fun _ : X => ([] : List Bool)) ⁻¹' {t} = ∅ := by ext; simpa using Ne.symm ht
      have h4 : (fun _ : Y => ([] : List Bool)) ⁻¹' {t} = ∅ := by ext; simpa using Ne.symm ht
      rw [h3, h4, κ.empty, ν.empty]⟩
  let s : ℕ → Labels κ ν := fun n => Nat.rec s₀ next n
  -- the labels of two points agree at a stage if they agree at a later stage
  let R : ℕ → X → Y → Prop := fun n x y => (s n).a x = (s n).b y
  have hR : ∀ n x y, R (n + 1) x y → R n x y ∧ (x ∈ cX n ↔ y ∈ W' n (s n)) ∧ (x ∈ V' n (s n) ↔ y ∈ cY n) := fun n x y hxy => by
    have h3 : (next n (s n)).a x = (next n (s n)).b y := hxy
    rw [h1, h2, List.cons.injEq, List.cons.injEq, decide_eq_decide, decide_eq_decide] at h3
    exact ⟨h3.2.2, h3.2.1, h3.1⟩
  have hne : ∀ n t, ((s n).a ⁻¹' {t}).Nonempty ↔ ((s n).b ⁻¹' {t}).Nonempty := fun n t => by
    have h3 := (s n).eq t
    constructor
    · intro h4
      refine Charge.nonempty_of_pos (κ := ν) ?_
      rw [← h3]
      exact h.pos _ (subset_univ _) ((s n).lc.isClopen_fiber t) h4
    · intro h4
      refine Charge.nonempty_of_pos (κ := κ) ?_
      rw [h3]
      exact h'.pos _ (subset_univ _) ((s n).lc'.isClopen_fiber t) h4
  -- every point has a partner with the same labels at all stages
  have hex : ∀ x, ∃ y, ∀ n, R n x y := fun x => by
    have h3 : (⋂ n, {y | R n x y}).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n y hy => (hR n x y hy).1) (fun n => by
        obtain ⟨y, hy⟩ := (hne n ((s n).a x)).1 ⟨x, rfl⟩
        exact ⟨y, Eq.symm hy⟩)
      (by
        have h4 : {y | R 0 x y} = (s 0).b ⁻¹' {(s 0).a x} := ext fun y => eq_comm
        rw [h4]; exact ((s 0).lc'.isClosed_fiber _).isCompact)
      (fun n => by
        have h4 : {y | R n x y} = (s n).b ⁻¹' {(s n).a x} := ext fun y => eq_comm
        rw [h4]; exact (s n).lc'.isClosed_fiber _)
    obtain ⟨y, hy⟩ := h3
    exact ⟨y, fun n => mem_iInter.1 hy n⟩
  have hex' : ∀ y, ∃ x, ∀ n, R n x y := fun y => by
    have h3 : (⋂ n, {x | R n x y}).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n x hx => (hR n x y hx).1) (fun n => (hne n ((s n).b y)).2 ⟨y, rfl⟩)
      (((s 0).lc.isClosed_fiber _).isCompact) (fun n => (s n).lc.isClosed_fiber _)
    obtain ⟨x, hx⟩ := h3
    exact ⟨x, fun n => mem_iInter.1 hx n⟩
  -- the partner is unique on both sides
  have huniq : ∀ x y y', (∀ n, R n x y) → (∀ n, R n x y') → y = y' := fun x y y' hy hy' => eq_of_clopens fun V hV hyV => by
    obtain ⟨n, hn⟩ := hcY ⟨V, hV⟩
    have h3 := (hR n x y (hy (n + 1))).2.2
    have h4 := (hR n x y' (hy' (n + 1))).2.2
    rw [hn] at h3 h4
    exact h4.1 (h3.2 hyV)
  have huniq' : ∀ x x' y, (∀ n, R n x y) → (∀ n, R n x' y) → x = x' := fun x x' y hx hx' => eq_of_clopens fun V hV hxV => by
    obtain ⟨n, hn⟩ := hcX ⟨V, hV⟩
    have h3 := (hR n x y (hx (n + 1))).2.1
    have h4 := (hR n x' y (hx' (n + 1))).2.1
    rw [hn] at h3 h4
    exact h4.2 (h3.1 hxV)
  choose f hf using hex
  choose g hg using hex'
  have hgf : LeftInverse g f := fun x => huniq' _ _ (f x) (hg (f x)) (hf x)
  have hfg : RightInverse g f := fun y => huniq (g y) _ _ (hf (g y)) (hg y)
  -- preimages and images of clopen sets
  have hpre : ∀ n, f ⁻¹' (cY n) = V' n (s n) := fun n => ext fun x => ((hR n x (f x) (hf x (n + 1))).2.2).symm
  have him : ∀ n, g ⁻¹' (cX n) = W' n (s n) := fun n => ext fun y => (hR n (g y) y (hg y (n + 1))).2.1
  have hcont : Continuous f := by
    refine (isTopologicalBasis_isClopen (X := Y)).continuous_iff.2 fun V hV => ?_
    obtain ⟨n, hn⟩ := hcY ⟨V, hV⟩
    have h3 : V = cY n := by rw [hn]; rfl
    rw [h3, hpre]
    exact (hV' n (s n)).2
  have hcont' : Continuous g := by
    refine (isTopologicalBasis_isClopen (X := X)).continuous_iff.2 fun V hV => ?_
    obtain ⟨n, hn⟩ := hcX ⟨V, hV⟩
    have h3 : V = cX n := by rw [hn]; rfl
    rw [h3, him]
    exact (hW' n (s n)).2
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hcont, hcont'⟩, fun U hU => ?_⟩
  obtain ⟨n, hn⟩ := hcX ⟨U, hU⟩
  have h3 : U = cX n := by rw [hn]; rfl
  have h4 : f '' U = W' n (s n) := by
    rw [← him, ← h3]
    exact congrFun (image_eq_preimage_of_inverse hgf hfg) U
  change ν (f '' U) = κ U
  -- both sets are unions of cells with the same labels
  have h5 : ∀ t : List Bool, κ ((s (n + 1)).a ⁻¹' {t}) = ν ((s (n + 1)).b ⁻¹' {t}) := (s (n + 1)).eq
  let T : Finset (List Bool) := ((s (n + 1)).lc.range_finite.toFinset ∪ (s (n + 1)).lc'.range_finite.toFinset).filter fun t => t[1]? = some true
  have h6 : U = ⋃ t ∈ T, (s (n + 1)).a ⁻¹' {t} := by
    ext x
    have h7 : (s (n + 1)).a x = decide (x ∈ V' n (s n)) :: decide (x ∈ cX n) :: (s n).a x := h1 n (s n) x
    simp only [T, mem_iUnion, Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      refine ⟨_, ⟨Or.inl ⟨x, rfl⟩, ?_⟩, rfl⟩
      rw [h7]
      have h8 : x ∈ cX n := by rw [h3] at hx; exact hx
      simp [h8]
    · rintro ⟨t, ⟨-, h8⟩, h9⟩
      rw [← h9, h7] at h8
      rw [h3]
      simpa using h8
  have h7 : f '' U = ⋃ t ∈ T, (s (n + 1)).b ⁻¹' {t} := by
    rw [h4]
    ext y
    have h7 : (s (n + 1)).b y = decide (y ∈ cY n) :: decide (y ∈ W' n (s n)) :: (s n).b y := h2 n (s n) y
    simp only [T, mem_iUnion, Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, exists_prop]
    constructor
    · intro hy
      refine ⟨_, ⟨Or.inr ⟨y, rfl⟩, ?_⟩, rfl⟩
      rw [h7]
      simp [hy]
    · rintro ⟨t, ⟨-, h8⟩, h9⟩
      rw [← h9, h7] at h8
      simpa using h8
  have h8 := κ.biUnion T (fun t => (s (n + 1)).a ⁻¹' {t}) (fun t _ => (s (n + 1)).lc.isClopen_fiber t) fun t _ t' _ htt' =>
    disjoint_left.2 fun x hx hx' => htt' (Eq.trans (Eq.symm hx) hx')
  have h9 := ν.biUnion T (fun t => (s (n + 1)).b ⁻¹' {t}) (fun t _ => (s (n + 1)).lc'.isClopen_fiber t) fun t _ t' _ htt' =>
    disjoint_left.2 fun x hx hx' => htt' (Eq.trans (Eq.symm hx) hx')
  rw [h7, h9]
  conv_rhs => rw [h6, h8]
  exact Finset.sum_congr rfl fun t _ => (h5 t).symm

end Paper11
