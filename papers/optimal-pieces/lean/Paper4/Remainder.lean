import Paper4.Rows
import Mathlib.Algebra.CharP.Defs
import Mathlib.Analysis.Real.Cardinality

/-!
# Paper 4: a remainder costs nothing (Section 13.2, Lemma 20)
-/

namespace Paper4

open Topology

/-! ### The path of free places -/

section Path

variable {X : Type*}

/-- The sets `E_k` of the proof: `E_0 = L`, and `E_{k+1}` is the image of `E_k` under `f_0` or `f_1`. -/
def pathSet (f : Bool → X → X) (L : Set X) (e : ℕ → Bool) : ℕ → Set X
  | 0 => L
  | k + 1 => f (e k) '' pathSet f L e k

open Classical in
/-- One step of the way back: `f b x ↦ x`. Outside the two images the point stays where it is. -/
noncomputable def back (f : Bool → X → X) (x : X) : X := if h : ∃ p : Bool × X, f p.1 p.2 = x then h.choose.2 else x

/-- The number of the image that contains the point, as a truth value: it lies in the image of `f true`. -/
def InOne (f : Bool → X → X) (x : X) : Prop := x ∈ Set.range (f true)

open Classical in
/-- The number of ones among the first `N` numbers on the way back from `x`. -/
noncomputable def ones (f : Bool → X → X) (x : X) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range N, if InOne f ((back f)^[i] x) then 1 else 0

variable {f : Bool → X → X} {L : Set X} {e : ℕ → Bool}

theorem back_apply (hinj : ∀ b, Function.Injective (f b)) (hd : ∀ x y, f false x ≠ f true y) (b : Bool)
    (x : X) : back f (f b x) = x := by
  have h : ∃ p : Bool × X, f p.1 p.2 = f b x := ⟨(b, x), rfl⟩
  have h1 : back f (f b x) = h.choose.2 := dif_pos h
  have h2 := h.choose_spec
  rw [h1]
  generalize h.choose = p at h2
  obtain ⟨b', x'⟩ := p
  cases b <;> cases b'
  · exact hinj _ h2
  · exact absurd h2.symm (hd _ _)
  · exact absurd h2 (hd _ _)
  · exact hinj _ h2

theorem inOne_apply (hd : ∀ x y, f false x ≠ f true y) (b : Bool) (x : X) :
    InOne f (f b x) ↔ b = true := by
  cases b
  · exact ⟨fun ⟨y, hy⟩ => absurd hy.symm (hd _ _), fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩

/-- The way back from a point of `E_k` reads the numbers `e (k-1), …, e 0`. -/
theorem back_pathSet (hinj : ∀ b, Function.Injective (f b)) (hd : ∀ x y, f false x ≠ f true y) :
    ∀ (i k : ℕ) (x : X), x ∈ pathSet f L e (k + i + 1) →
      (InOne f ((back f)^[i] x) ↔ e k = true) := by
  intro i
  induction i with
  | zero =>
    rintro k _ ⟨x, _, rfl⟩
    exact inOne_apply hd _ x
  | succ i ih =>
    rintro k _ ⟨x, hx, rfl⟩
    rw [Function.iterate_succ_apply, back_apply hinj hd]
    exact ih k x hx

theorem pathSet_disjoint (hinj : ∀ b, Function.Injective (f b)) (hd : ∀ x y, f false x ≠ f true y)
    (hLf : ∀ b x, f b x ∉ L) : ∀ (k l : ℕ) (x : X), x ∈ pathSet f L e k → x ∈ pathSet f L e l → k = l := by
  intro k
  induction k with
  | zero =>
    rintro (_ | l) x h1 h2
    · rfl
    · obtain ⟨y, _, rfl⟩ := h2
      exact absurd h1 (hLf _ _)
  | succ k ih =>
    rintro (_ | l) x h1 h2
    · obtain ⟨y, _, rfl⟩ := h1
      exact absurd h2 (hLf _ _)
    · obtain ⟨y, hy, rfl⟩ := h1
      obtain ⟨z, hz, hzy⟩ := h2
      have h3 := congrArg (back f) hzy
      rw [back_apply hinj hd, back_apply hinj hd] at h3
      rw [h3] at hz
      rw [ih l y hy hz]

variable [TopologicalSpace X]

theorem continuous_back (hf : ∀ b, IsOpenEmbedding (f b)) (hcl : ∀ b, IsClosed (Set.range (f b)))
    (hd : ∀ x y, f false x ≠ f true y) : Continuous (back f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∃ p : Bool × X, f p.1 p.2 = x
  · obtain ⟨⟨b, y⟩, rfl⟩ := h
    refine (hf b).continuousAt_iff.1 ?_
    have h1 : back f ∘ f b = id := funext fun z => back_apply (fun b => (hf b).injective) hd b z
    rw [h1]
    exact continuousAt_id
  · have h1 : ∀ᶠ y in 𝓝 x, y ∉ Set.range (f false) ∧ y ∉ Set.range (f true) :=
      Filter.Eventually.and ((hcl false).isOpen_compl.mem_nhds fun ⟨y, hy⟩ => h ⟨(false, y), hy⟩)
        ((hcl true).isOpen_compl.mem_nhds fun ⟨y, hy⟩ => h ⟨(true, y), hy⟩)
    have h2 : back f =ᶠ[𝓝 x] id := by
      filter_upwards [h1] with y hy
      refine dif_neg ?_
      rintro ⟨⟨_ | _, z⟩, hz⟩
      · exact hy.1 ⟨z, hz⟩
      · exact hy.2 ⟨z, hz⟩
    exact continuousAt_id.congr h2.symm

/-- Nearby points have the same first `N` numbers on their way back. -/
theorem eventually_ones (hf : ∀ b, IsOpenEmbedding (f b)) (hcl : ∀ b, IsClosed (Set.range (f b)))
    (hd : ∀ x y, f false x ≠ f true y) (N : ℕ) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, (InOne f ((back f)^[i] y) ↔ InOne f ((back f)^[i] x)) := by
  rw [Filter.eventually_all_finset]
  intro i _
  have h1 := ((continuous_back hf hcl hd).iterate i).tendsto x
  by_cases h : InOne f ((back f)^[i] x)
  · filter_upwards [h1.eventually ((hf true).isOpen_range.mem_nhds h)] with y hy
    exact iff_of_true hy h
  · filter_upwards [h1.eventually ((hcl true).isOpen_compl.mem_nhds h)] with y hy
    exact iff_of_false hy h

theorem isClopen_pathSet (hf : ∀ b, IsOpenEmbedding (f b)) (hcl : ∀ b, IsClosed (Set.range (f b)))
    (hL : IsClopen L) : ∀ k, IsClopen (pathSet f L e k)
  | 0 => hL
  | k + 1 => ⟨(IsClosedEmbedding.mk (hf _).isEmbedding (hcl _)).isClosedMap _
      (isClopen_pathSet hf hcl hL k).1, (hf _).isOpenMap _ (isClopen_pathSet hf hcl hL k).2⟩

/-! ### A sequence with a prescribed density -/

/-- The sequence with density `θ`: the number `k` is a one if `⌊(k+1) θ⌋` differs from `⌊k θ⌋`. -/
noncomputable def density (θ : ℝ) (k : ℕ) : Bool := decide (⌊((k : ℝ) + 1) * θ⌋ ≠ ⌊(k : ℝ) * θ⌋)

theorem density_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (k : ℕ) :
    (if density θ k = true then (1 : ℤ) else 0) = ⌊((k : ℝ) + 1) * θ⌋ - ⌊(k : ℝ) * θ⌋ := by
  have h2 : ⌊(k : ℝ) * θ⌋ ≤ ⌊((k : ℝ) + 1) * θ⌋ := Int.floor_le_floor (by nlinarith)
  have h3 : ⌊((k : ℝ) + 1) * θ⌋ < ⌊(k : ℝ) * θ⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    nlinarith [Int.lt_floor_add_one ((k : ℝ) * θ)]
  unfold density
  by_cases h : ⌊((k : ℝ) + 1) * θ⌋ = ⌊(k : ℝ) * θ⌋
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true]
    omega

/-- **(93)** The number of ones among `N` consecutive terms differs from `N θ` by less than one. Here the
terms are read backwards from the place `k + N`. -/
theorem abs_sum_density_lt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (k N : ℕ) :
    |((∑ i ∈ Finset.range N, if density θ (k + N - 1 - i) = true then (1 : ℤ) else 0 : ℤ) : ℝ) - N * θ| < 1 := by
  have h2 : (∑ i ∈ Finset.range N, if density θ (k + N - 1 - i) = true then (1 : ℤ) else 0) =
      ⌊((k + N : ℕ) : ℝ) * θ⌋ - ⌊(k : ℝ) * θ⌋ := by
    have h3 : (∑ i ∈ Finset.range N, if density θ (k + N - 1 - i) = true then (1 : ℤ) else 0) =
        ∑ i ∈ Finset.range N, if density θ (k + i) = true then (1 : ℤ) else 0 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      have h4 : k + N - 1 - (N - 1 - i) = k + i := by omega
      rw [h4]
    rw [h3]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih (by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        have h4 : k + N - 1 - (N - 1 - i) = k + i := by omega
        rw [h4]), density_eq h0 h1]
      push_cast
      ring_nf
  rw [h2]
  push_cast
  have h3 := Int.floor_le (((k : ℝ) + N) * θ)
  have h4 := Int.lt_floor_add_one (((k : ℝ) + N) * θ)
  have h5 := Int.floor_le ((k : ℝ) * θ)
  have h6 := Int.lt_floor_add_one ((k : ℝ) * θ)
  rw [abs_lt]
  constructor <;> nlinarith

/-- If `x` lies in the closure of the path of density `θ` but not on the path, then the numbers on its way
back have density `θ`. -/
theorem abs_ones_lt (hf : ∀ b, IsOpenEmbedding (f b)) (hcl : ∀ b, IsClosed (Set.range (f b)))
    (hd : ∀ x y, f false x ≠ f true y) (hL : IsClopen L) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {x : X}
    (hx : x ∉ ⋃ k, pathSet f L (density θ) k) (hx' : x ∈ closure (⋃ k, pathSet f L (density θ) k)) (N : ℕ) :
    |(ones f x N : ℝ) - N * θ| < 1 := by
  classical
  -- a point of some `E_k`, `k ≥ N`, with the same first `N` numbers
  have h2 : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, y ∉ pathSet f L (density θ) k := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact (isClopen_pathSet hf hcl hL k).1.isOpen_compl.mem_nhds fun h => hx (Set.mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨y, hy, h3, h4⟩ := ((mem_closure_iff_frequently.1 hx').and_eventually
    ((eventually_ones hf hcl hd N x).and h2)).exists
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  have h5 : N ≤ n := by
    by_contra h
    exact h4 n (Finset.mem_range.2 (not_le.1 h)) hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h5
  have h6 : ones f x N = ∑ i ∈ Finset.range N, if density θ (k + N - 1 - i) = true then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h7 := Finset.mem_range.1 hi
    have h8 := back_pathSet (L := L) (e := density θ) (fun b => (hf b).injective) hd i (k + N - 1 - i) y (by
      have h9 : k + N - 1 - i + i + 1 = k + N := by omega
      rw [h9]
      exact hn)
    have h9 := (h3 i hi).symm.trans h8
    by_cases h10 : density θ (k + N - 1 - i) = true
    · rw [if_pos h10, if_pos (h9.2 h10)]
    · rw [if_neg h10, if_neg fun h => h10 (h9.1 h)]
  rw [h6]
  exact abs_sum_density_lt h0 h1 k N

/-- **The choices.** On a countable space some path of free places is closed. The set `E b` consists of
the free places that move on along `f b`. -/
theorem exists_closed_path [Countable X] (hf : ∀ b, IsOpenEmbedding (f b))
    (hcl : ∀ b, IsClosed (Set.range (f b))) (hd : ∀ x y, f false x ≠ f true y) (hL : IsClopen L)
    (hLf : ∀ b x, f b x ∉ L) :
    ∃ E : Bool → Set X, (∀ b, IsClopen (E b)) ∧ (∀ x, x ∈ E false → x ∉ E true) ∧
      ∀ x, (x ∈ E false ∨ x ∈ E true) ↔ (x ∈ L ∨ ∃ b, ∃ y ∈ E b, f b y = x) := by
  classical
  have hinj : ∀ b, Function.Injective (f b) := fun b => (hf b).injective
  -- each point excludes at most one density
  let bad : X → Set ℝ := fun x => {θ | (0 < θ ∧ θ < 1) ∧ x ∉ ⋃ k, pathSet f L (density θ) k ∧
    x ∈ closure (⋃ k, pathSet f L (density θ) k)}
  have hbad : ∀ x, (bad x).Subsingleton := by
    rintro x θ ⟨⟨h1, h2⟩, h3, h4⟩ θ' ⟨⟨h1', h2'⟩, h3', h4'⟩
    by_contra hne
    have h5 : 0 < |θ - θ'| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / |θ - θ'|)
    rw [div_lt_iff₀ h5] at hN
    have h6 := abs_ones_lt hf hcl hd hL h1 h2 h3 h4 N
    have h7 := abs_ones_lt hf hcl hd hL h1' h2' h3' h4' N
    have h8 : (N : ℝ) * |θ - θ'| = |N * θ - N * θ'| := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
    rw [h8] at hN
    have h9 : |N * θ - N * θ'| ≤ |(ones f x N : ℝ) - N * θ| + |(ones f x N : ℝ) - N * θ'| := by
      have : N * θ - N * θ' = -((ones f x N : ℝ) - N * θ) + ((ones f x N : ℝ) - N * θ') := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    linarith
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ : ∃ θ : ℝ, (0 < θ ∧ θ < 1) ∧ ∀ x, θ ∉ bad x := by
    by_contra hall
    push Not at hall
    have h2 : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ x, bad x := fun θ hθ => by
      obtain ⟨x, hx⟩ := hall θ hθ
      exact Set.mem_iUnion.2 ⟨x, hx⟩
    have h3 : (Set.Ioo (0 : ℝ) 1).Countable :=
      (Set.countable_iUnion fun x => (hbad x).countable).mono h2
    have h4 := Cardinal.Real.Ioo_countable_iff.1 h3
    norm_num at h4
  set e := density θ with he
  have hclosed : IsClosed (⋃ k, pathSet f L e k) := by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    by_contra hx'
    exact hθ x ⟨⟨h0, h1⟩, hx', hx⟩
  let E : Bool → Set X := fun b => ⋃ k, {x | x ∈ pathSet f L e k ∧ e k = b}
  have hE : ∀ b x, x ∈ E b ↔ ∃ k, x ∈ pathSet f L e k ∧ e k = b := fun b x => Set.mem_iUnion
  have hopen : ∀ b, IsOpen (E b) := fun b => isOpen_iUnion fun k => by
    by_cases h : e k = b
    · have h2 : {x | x ∈ pathSet f L e k ∧ e k = b} = pathSet f L e k := by
        ext x
        simp [h]
      rw [h2]
      exact (isClopen_pathSet hf hcl hL k).2
    · have h2 : {x | x ∈ pathSet f L e k ∧ e k = b} = ∅ := by
        ext x
        simp [h]
      rw [h2]
      exact isOpen_empty
  have hunion : ∀ x, (x ∈ E false ∨ x ∈ E true) ↔ x ∈ ⋃ k, pathSet f L e k := by
    intro x
    rw [hE, hE, Set.mem_iUnion]
    constructor
    · rintro (⟨k, h, _⟩ | ⟨k, h, _⟩) <;> exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      cases h2 : e k
      · exact Or.inl ⟨k, h, h2⟩
      · exact Or.inr ⟨k, h, h2⟩
  have hdisj : ∀ x, x ∈ E false → x ∉ E true := by
    intro x h2 h3
    obtain ⟨k, hk, hk'⟩ := (hE _ _).1 h2
    obtain ⟨l, hl, hl'⟩ := (hE _ _).1 h3
    rw [pathSet_disjoint hinj hd hLf k l x hk hl, hl'] at hk'
    exact absurd hk' (by simp)
  refine ⟨E, fun b => ⟨?_, hopen b⟩, hdisj, fun x => ?_⟩
  · have h2 : (E b)ᶜ = (⋃ k, pathSet f L e k)ᶜ ∪ E (!b) := by
      ext x
      rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, ← hunion]
      have h3 := hdisj x
      cases b <;> simp only [Bool.not_false, Bool.not_true] <;> tauto
    rw [← isOpen_compl_iff, h2]
    exact hclosed.isOpen_compl.union (hopen _)
  · rw [hunion, Set.mem_iUnion]
    constructor
    · rintro ⟨_ | k, hk⟩
      · exact Or.inl hk
      · obtain ⟨y, hy, rfl⟩ := hk
        exact Or.inr ⟨e k, y, (hE _ _).2 ⟨k, hy, rfl⟩, rfl⟩
    · rintro (h | ⟨b, y, hy, rfl⟩)
      · exact ⟨0, h⟩
      · obtain ⟨k, hk, rfl⟩ := (hE _ _).1 hy
        exact ⟨k + 1, y, hk, rfl⟩

end Path

/-! ### The new pieces -/

section Pieces

variable {Γ X ι J : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X]
  {row : ι → J} {s : ι → Γ} {P : ι → Set X}

/-- The place from which copy `j` gets the point `y`. -/
theorem exists_place (h : IsPacking Set.univ row s P) (hP : ∀ i, IsClopen (P i)) [Finite ι] (j : J) :
    ∃ μ : X → X, IsOpenEmbedding μ ∧ IsClosed (Set.range μ) ∧
      ∀ i y, row i = j → (s i)⁻¹ • y ∈ P i → μ y = (s i)⁻¹ • y := by
  choose c hc hu using fun y => h.target j y (Set.mem_univ y)
  let μ : X → X := fun y => (s (c y))⁻¹ • y
  have hμ : ∀ i y, row i = j → (s i)⁻¹ • y ∈ P i → μ y = (s i)⁻¹ • y := fun i y h1 h2 => by
    change (s (c y))⁻¹ • y = _
    rw [← hu y i ⟨h1, h2⟩]
  have hnear : ∀ y, ∀ᶠ z in 𝓝 y, μ z = (s (c y))⁻¹ • z := fun y => by
    have h1 : ∀ᶠ z in 𝓝 y, (s (c y))⁻¹ • z ∈ P (c y) :=
      ((hP (c y)).2.preimage (continuous_const_smul _)).mem_nhds (hc y).2
    filter_upwards [h1] with z hz
    exact hμ _ _ (hc y).1 hz
  have hcont : Continuous μ := continuous_iff_continuousAt.2 fun y =>
    (continuous_const_smul (s (c y))⁻¹).continuousAt.congr ((hnear y).mono fun z hz => hz.symm)
  have hinj : Function.Injective μ := by
    intro y z hyz
    have h1 : c y = c z := h.disjoint (μ y) _ _ (hc y).2 (by rw [hyz]; exact (hc z).2)
    change (s (c y))⁻¹ • y = (s (c z))⁻¹ • z at hyz
    rw [h1] at hyz
    exact smul_left_cancel _ hyz
  have hopen : IsOpenMap μ := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ∀ᶠ z in 𝓝 (μ y), z ∈ P (c y) := (hP _).2.mem_nhds (hc y).2
    have h2 : ∀ᶠ z in 𝓝 (μ y), s (c y) • z ∈ U :=
      (hU.preimage (continuous_const_smul _)).mem_nhds (by
        change s (c y) • (s (c y))⁻¹ • y ∈ U
        rwa [smul_inv_smul])
    filter_upwards [h1, h2] with z hz hz'
    refine ⟨_, hz', ?_⟩
    rw [hμ (c y) _ (hc y).1 (by rwa [inv_smul_smul]), inv_smul_smul]
  refine ⟨μ, .of_continuous_injective_isOpenMap hcont hinj hopen, ?_, hμ⟩
  have hrange : Set.range μ = ⋃ i : {i // row i = j}, P i := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨c y, (hc y).1⟩, (hc y).2⟩
    · rintro ⟨⟨i, hi⟩, hx⟩
      exact ⟨s i • x, by rw [hμ i _ hi (by rwa [inv_smul_smul]), inv_smul_smul]⟩
  rw [hrange]
  exact isClosed_iUnion_of_finite fun i => (hP i).1

/-- **The free places.** Take a label `idx false` in one row and `idx true` in another. There are disjoint
clopen sets `E false` and `E true` that together contain the remainder. A place `x ∈ P i` belongs to one of
them exactly when the point `s i • x` that it serves can instead be served by a point of `E b` with the
motion `s (idx b)` in the same row. -/
theorem exists_free_places [Countable X] [Finite ι] (h : IsPacking Set.univ row s P)
    (hP : ∀ i, IsClopen (P i)) {idx : Bool → ι} (hidx : row (idx false) ≠ row (idx true)) :
    ∃ E : Bool → Set X, (∀ b, IsClopen (E b)) ∧ (∀ x, x ∈ E false → x ∉ E true) ∧
      (∀ x, (∀ i, x ∉ P i) → x ∈ E false ∨ x ∈ E true) ∧
      ∀ i x, x ∈ P i → ((x ∈ E false ∨ x ∈ E true) ↔
        ∃ b, row i = row (idx b) ∧ (s (idx b))⁻¹ • s i • x ∈ E b) := by
  -- the maps `f_0` and `f_1`
  choose μ hμ hμc hμs using fun b : Bool => exists_place h hP (row (idx b))
  have hmem : ∀ b y, ∃ i, row i = row (idx b) ∧ μ b y ∈ P i := by
    intro b y
    obtain ⟨i, ⟨h1, h2⟩, _⟩ := h.target (row (idx b)) y (Set.mem_univ _)
    exact ⟨i, h1, by rw [hμs b i y h1 h2]; exact h2⟩
  obtain ⟨f, hfdef⟩ : ∃ f : Bool → X → X, ∀ b x, f b x = μ b (s (idx b) • x) := ⟨_, fun _ _ => rfl⟩
  have hf' : ∀ b, f b = μ b ∘ Homeomorph.smul (s (idx b)) := fun b => funext fun x => hfdef b x
  have hf : ∀ b, IsOpenEmbedding (f b) := fun b => by
    rw [hf']
    exact (hμ b).comp (Homeomorph.smul (s (idx b))).isOpenEmbedding
  have hrange : ∀ b, IsClosed (Set.range (f b)) := fun b => by
    rw [hf', (Homeomorph.smul (s (idx b))).surjective.range_comp]
    exact hμc b
  have hd : ∀ x y, f false x ≠ f true y := by
    intro x y e
    rw [hfdef, hfdef] at e
    obtain ⟨i, h1, h2⟩ := hmem false (s (idx false) • x)
    obtain ⟨i', h3, h4⟩ := hmem true (s (idx true) • y)
    rw [e] at h2
    rw [h.disjoint _ _ _ h2 h4] at h1
    exact hidx (h1.symm.trans h3)
  -- the remainder
  have hL : IsClopen (⋃ i, P i)ᶜ := (isClopen_iUnion_of_finite hP).compl
  have hLf : ∀ b x, f b x ∉ (⋃ i, P i)ᶜ := by
    intro b x hx
    rw [hfdef] at hx
    obtain ⟨i, _, h2⟩ := hmem b (s (idx b) • x)
    exact hx (Set.mem_iUnion.2 ⟨i, h2⟩)
  obtain ⟨E, hE, hEd, hEu⟩ := exists_closed_path hf hrange hd hL hLf
  refine ⟨E, hE, hEd, fun x hx => (hEu x).2 (Or.inl fun h1 => ?_), fun i x hx => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    exact hx i hi
  · rw [hEu]
    constructor
    · rintro (h1 | ⟨b, y, hy, rfl⟩)
      · exact absurd (Set.mem_iUnion.2 ⟨i, hx⟩) h1
      · rw [hfdef] at hx ⊢
        obtain ⟨i', h3, h4⟩ := hmem b (s (idx b) • y)
        have h5 := h.disjoint _ _ _ hx h4
        subst h5
        refine ⟨b, h3, ?_⟩
        have h6 : s i • μ b (s (idx b) • y) = s (idx b) • y := by
          obtain ⟨i', ⟨h7, h8⟩, _⟩ := h.target (row (idx b)) (s (idx b) • y) (Set.mem_univ _)
          have h9 := hμs b i' _ h7 h8
          rw [h9] at hx ⊢
          rw [h.disjoint _ _ _ hx h8, smul_inv_smul]
        rw [h6, inv_smul_smul]
        exact hy
    · rintro ⟨b, h1, h2⟩
      refine Or.inr ⟨b, _, h2, ?_⟩
      rw [hfdef, smul_inv_smul, hμs b i _ h1 (by rwa [inv_smul_smul]), inv_smul_smul]

end Pieces

section Fill

variable {Γ X ι J : Type*} [Group Γ] [MulAction Γ X] {row : ι → J} {s : ι → Γ} {P : ι → Set X}

/-- **The new pieces.** The places in `E false` and `E true` leave their old pieces and join the pieces with
the labels `idx false` and `idx true`. -/
def fill (P : ι → Set X) (idx : Bool → ι) (E : Bool → Set X) (i : ι) : Set X :=
  {x | (x ∈ P i ∧ ¬(x ∈ E false ∨ x ∈ E true)) ∨ ∃ b, i = idx b ∧ x ∈ E b}

theorem IsPacking.fill (h : IsPacking Set.univ row s P) {idx : Bool → ι}
    (hidx : row (idx false) ≠ row (idx true)) {E : Bool → Set X} (hEd : ∀ x, x ∈ E false → x ∉ E true)
    (hL : ∀ x, (∀ i, x ∉ P i) → x ∈ E false ∨ x ∈ E true)
    (hkey : ∀ i x, x ∈ P i → ((x ∈ E false ∨ x ∈ E true) ↔
      ∃ b, row i = row (idx b) ∧ (s (idx b))⁻¹ • s i • x ∈ E b)) :
    IsSolution Set.univ row s (fill P idx E) := by
  have hrow : ∀ b b', row (idx b) = row (idx b') → b = b' := by
    rintro (_ | _) (_ | _) h1
    · rfl
    · exact absurd h1 hidx
    · exact absurd h1.symm hidx
    · rfl
  have hE : ∀ b x, x ∈ E b → x ∈ E false ∨ x ∈ E true := by
    rintro (_ | _) x h1
    · exact Or.inl h1
    · exact Or.inr h1
  have hEE : ∀ b b' x, x ∈ E b → x ∈ E b' → b = b' := by
    rintro (_ | _) (_ | _) x h1 h2
    · rfl
    · exact absurd h2 (hEd x h1)
    · exact absurd h1 (hEd x h2)
    · rfl
  refine ⟨⟨fun i => Set.subset_univ _, ?_, fun _ _ _ => Set.mem_univ _, ?_⟩, ?_⟩
  · rintro x i i' (⟨h1, h2⟩ | ⟨b, rfl, h2⟩) (⟨h3, h4⟩ | ⟨b', rfl, h4⟩)
    · exact h.disjoint x _ _ h1 h3
    · exact absurd (hE _ _ h4) h2
    · exact absurd (hE _ _ h2) h4
    · rw [hEE b b' x h2 h4]
  · intro j y _
    obtain ⟨i, ⟨rfl, h2⟩, hu⟩ := h.target j y (Set.mem_univ _)
    have h3 := hkey i _ h2
    rw [smul_inv_smul] at h3
    by_cases hz : (s i)⁻¹ • y ∈ E false ∨ (s i)⁻¹ • y ∈ E true
    · -- the old place is used otherwise
      obtain ⟨b, h4, h5⟩ := h3.1 hz
      refine ⟨idx b, ⟨h4.symm, Or.inr ⟨b, rfl, h5⟩⟩, ?_⟩
      rintro i' ⟨h6, ⟨h7, h8⟩ | ⟨b', rfl, h7⟩⟩
      · rw [hu i' ⟨h6, h7⟩] at h8
        exact absurd hz h8
      · rw [hrow b' b (h6.trans h4)]
    · -- the old place is still used
      refine ⟨i, ⟨rfl, Or.inl ⟨h2, hz⟩⟩, ?_⟩
      rintro i' ⟨h6, ⟨h7, _⟩ | ⟨b', rfl, h7⟩⟩
      · exact hu i' ⟨h6, h7⟩
      · exact absurd (h3.2 ⟨b', h6.symm, h7⟩) hz
  · intro x _
    by_cases hx : x ∈ E false ∨ x ∈ E true
    · rcases hx with hx | hx
      · exact ⟨_, Or.inr ⟨_, rfl, hx⟩⟩
      · exact ⟨_, Or.inr ⟨_, rfl, hx⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, x ∈ P i := by
        by_contra h1
        push Not at h1
        exact hx (hL x h1)
      exact ⟨i, Or.inl ⟨hi, hx⟩⟩

variable [TopologicalSpace X]

theorem isClopen_fill (hP : ∀ i, IsClopen (P i)) {idx : Bool → ι} {E : Bool → Set X}
    (hE : ∀ b, IsClopen (E b)) (i : ι) : IsClopen (fill P idx E i) := by
  have h1 : fill P idx E i = (P i \ (E false ∪ E true)) ∪ ⋃ b, {x | i = idx b ∧ x ∈ E b} := by
    ext x
    simp [Paper4.fill]
  have h2 : ∀ b, IsClopen {x | i = idx b ∧ x ∈ E b} := by
    intro b
    by_cases hp : i = idx b
    · simpa [hp] using hE b
    · simpa [hp] using isClopen_empty (X := X)
  rw [h1]
  exact ((hP i).diff ((hE _).union (hE _))).union (isClopen_iUnion_of_finite h2)

/-- **Lemma 20 (a remainder costs nothing).** A group acts by homeomorphisms on a countable space. Finitely
many pairwise disjoint clopen sets `P i` are arranged in at least two rows, and in each row their images
partition the space. The sets `P i` need not cover the space. Then there are clopen sets `Q i` with the same
motions in the same rows that also partition the space. -/
theorem lemma20 [ContinuousConstSMul Γ X] [Countable X] [Finite ι] [Nontrivial J]
    (h : IsPacking Set.univ row s P) (hP : ∀ i, IsClopen (P i)) :
    ∃ Q : ι → Set X, IsSolution Set.univ row s Q ∧ ∀ i, IsClopen (Q i) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨y₀⟩⟩
  · exact ⟨P, ⟨h, fun x => isEmptyElim x⟩, hP⟩
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne J
  obtain ⟨i₁, ⟨hi₁, _⟩, _⟩ := h.target j₁ y₀ (Set.mem_univ _)
  obtain ⟨i₂, ⟨hi₂, _⟩, _⟩ := h.target j₂ y₀ (Set.mem_univ _)
  obtain ⟨idx, hidx⟩ : ∃ idx : Bool → ι, row (idx false) ≠ row (idx true) :=
    ⟨fun b => cond b i₂ i₁, by
      change row i₁ ≠ row i₂
      rwa [hi₁, hi₂]⟩
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_free_places h hP hidx
  exact ⟨_, h.fill hidx h2 h3 h4, isClopen_fill hP h1⟩

end Fill

end Paper4
