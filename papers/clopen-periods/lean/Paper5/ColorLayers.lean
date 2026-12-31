import Mathlib.Algebra.BigOperators.Ring.Finset
import Paper5.ColorBuffer

/-!
# Separated families of good sets (Lemma 14(c))

At radius `r` assign each vertex to the unique first-layer hole within
distance `r`, or to the remaining region. Each oriented edge internal to U crosses
between parts at most once as `r` increases. Summing the estimates over
all radii gives the stated loss.
-/

noncomputable section
namespace Paper5.Cayley

open Set
open scoped Classical

variable {Γ : Type*} [Group Γ] (S : Finset Γ)

def contribution (C : ℝ) (U : Finset Γ) (P : Set Γ) (x : Γ) : ℝ :=
  ∑ s ∈ S, ((if x * s ∈ U then 0 else C) - (if x * s ∈ P then 2 * C else 0))

theorem edges_sum (U : Finset Γ) (P : Set Γ) :
    edges S U P = ∑ x ∈ U, ∑ s ∈ S, (if x * s ∈ P then (1 : ℝ) else 0) := by
  rw [← Finset.sum_product']
  simp only [edges, arcs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem spare_sum (C : ℝ) (U : Finset Γ) (P : Set Γ) :
    spareBoundary S C U P = ∑ x ∈ U, contribution S C U P x := by
  simp only [spareBoundary, boundary, edges_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    contribution, mem_compl_iff, Finset.mem_coe, ite_not, mul_ite, mul_one, mul_zero]

variable {S} {ι : Type*}

def cross (p : Γ → ι) (x y : Γ) : ℝ := if p x = p y then 0 else 1

theorem partition_estimate [DecidableEq ι] (C l : ℝ) (hC : 0 ≤ C)
    (U : Finset Γ) (P : Set Γ) (p : Γ → ι)
    (h : ∀ i, l * (U.filter fun x => p x = i).card ≤
      spareBoundary S C (U.filter fun x => p x = i) P) :
    l * U.card ≤ spareBoundary S C U P + C * ∑ x ∈ U, ∑ s ∈ S, (if x * s ∈ U then cross p x (x * s) else 0) := by
  let f (x : Γ) := contribution S C U P x + C * ∑ s ∈ S, (if x * s ∈ U then cross p x (x * s) else 0)
  have hh (i : ι) : ∑ _ ∈ U.filter (fun x => p x = i), l ≤
      ∑ x ∈ U.filter (fun x => p x = i), f x := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply le_trans (h i)
    rw [spare_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have he := (Finset.mem_filter.mp hx).2
    unfold f contribution
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [Finset.mem_filter, cross, he]
    split_ifs <;> first | linarith | grind
  have hp : ∀ x ∈ U, p x ∈ U.image p := fun _ hx => Finset.mem_image_of_mem p hx
  have ht := Finset.sum_le_sum (s := U.image p) fun i _ => hh i
  rw [Finset.sum_fiberwise_of_maps_to hp, Finset.sum_fiberwise_of_maps_to hp] at ht
  simp only [f, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← spare_sum] at ht
  simpa only [mul_comm l] using ht

/-- The union of one layer of finite holes. -/
def holes (P : Set (Finset Γ)) : Set Γ := {x | ∃ A ∈ P, x ∈ A}

def near (D : Distance S) (A : Finset Γ) (x : Γ) (r : ℕ) : Prop :=
  ∃ a ∈ A, D.d x a ≤ r

def label (D : Distance S) (P : Set (Finset Γ)) (r : ℕ) (x : Γ) : Option (Finset Γ) :=
  if h : ∃ A ∈ P, near D A x r then some h.choose else none

theorem label_some {D : Distance S} {P : Set (Finset Γ)} {r : ℕ} {x : Γ} {A : Finset Γ}
    (h : label D P r x = some A) : A ∈ P ∧ near D A x r := by
  unfold label at h
  split at h
  next he =>
    exact (Option.some.inj h) ▸ he.choose_spec
  next => contradiction

theorem of_label_none {D : Distance S} {P : Set (Finset Γ)} {r : ℕ} {x : Γ}
    (h : label D P r x = none) : ¬ ∃ A ∈ P, near D A x r := by
  intro he
  simp [label, he] at h

def Separated (D : Distance S) (P Q : Set (Finset Γ)) (b : ℕ) :=
  ∀ A ∈ P, ∀ B ∈ Q, A ≠ B → ∀ a ∈ A, ∀ z ∈ B, 2 * b + 1 < D.d a z

theorem label_of_near {D : Distance S} {P : Set (Finset Γ)} {r b : ℕ} {x : Γ}
    (hsep : Separated D P P b) (hr : r ≤ b) {A : Finset Γ} (ha : A ∈ P)
    (hn : near D A x r) : label D P r x = some A := by
  cases h : label D P r x with
  | none => exact (of_label_none h ⟨A, ha, hn⟩).elim
  | some B =>
    obtain ⟨hb, z, hz, hxz⟩ := label_some h
    obtain ⟨a, ha', hxa⟩ := hn
    by_contra hne
    have hh := hsep A ha B hb (fun e => hne (congrArg some e.symm)) a ha' z hz
    have ht := D.triangle a x z
    rw [D.symm a x] at ht
    omega

variable {P Q : Set (Finset Γ)} {D : Distance S} {b : ℕ}

/-- Once the endpoints of an edge have different labels, their labels at
every larger radius up to `b` coincide. -/
theorem coalesce (hsep : Separated D P P b) {x y : Γ} (hxy : D.d x y ≤ 1)
    {r t : ℕ} (hrt : r < t) (ht : t ≤ b)
    (h : label D P r x ≠ label D P r y) : label D P t x = label D P t y := by
  have meet (u v : Γ) (huv : D.d u v ≤ 1) {A : Finset Γ} (hu : label D P r u = some A) :
      label D P t u = label D P t v := by
    obtain ⟨ha, z, hz, hzu⟩ := label_some hu
    have ht' := D.triangle v u z
    rw [D.symm v u] at ht'
    exact (label_of_near hsep ht ha ⟨z, hz, by omega⟩).trans
      (label_of_near hsep ht ha ⟨z, hz, by omega⟩).symm
  cases hx : label D P r x with
  | some A => exact meet x y hxy hx
  | none =>
    cases hy : label D P r y with
    | some A => exact (meet y x (by rwa [D.symm]) hy).symm
    | none => exact (h (hx.trans hy.symm)).elim

theorem crossing_bound (hsep : Separated D P P b) (x y : Γ) (hxy : D.d x y ≤ 1) :
    (∑ r ∈ Finset.range b, cross (label D P (r + 1)) x y) ≤ 1 := by
  by_cases h : ∃ r < b, label D P (r + 1) x ≠ label D P (r + 1) y
  · obtain ⟨r, hr, hd⟩ := h
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
    · simp [cross, hd]
    · intro t ht hne
      have ht' := Finset.mem_range.mp ht
      have he : label D P (t + 1) x = label D P (t + 1) y := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_contra hbad
          exact hd (coalesce hsep hxy (by omega) (by omega) hbad)
        · exact coalesce hsep hxy (by omega) (by omega) hd
      simp [cross, he]
  · push Not at h
    have he (r : ℕ) (hr : r ∈ Finset.range b) : cross (label D P (r + 1)) x y = 0 := by
      simp [cross, h _ (Finset.mem_range.mp hr)]
    rw [Finset.sum_eq_zero he]
    exact zero_le_one

theorem block_good (hsep : Separated D P (P ∪ Q) b)
    {C l : ℝ} (hp : ∀ A ∈ P, Good S C l A) (hq : Good S C l (holes Q))
    (U : Finset Γ) (hu : ∀ x ∈ U, x ∉ holes (P ∪ Q)) {r : ℕ} (hr : 1 ≤ r) (hb : r ≤ b)
    (i : Option (Finset Γ)) :
    l * (U.filter fun x => label D P r x = i).card ≤
      spareBoundary S C (U.filter fun x => label D P r x = i) (holes (P ∪ Q)) := by
  let V := U.filter fun x => label D P r x = i
  have claim (T : Set Γ) (hg : Good S C l T) (hsub : T ⊆ holes (P ∪ Q))
      (hclose : ∀ x ∈ V, ∀ s ∈ S, x * s ∈ holes (P ∪ Q) → x * s ∈ T) :
      l * V.card ≤ spareBoundary S C V (holes (P ∪ Q)) := by
    have eq : arcs S V (holes (P ∪ Q)) = arcs S V T := by
      ext ⟨x, s⟩
      rw [mem_arcs, mem_arcs]
      exact and_congr_right fun h => ⟨hclose x h.1 s h.2, fun h' => hsub h'⟩
    unfold spareBoundary edges
    rw [eq]
    exact hg V fun x hx ht => hu x (Finset.mem_filter.mp hx).1 (hsub ht)
  cases i with
  | none =>
    apply claim (holes Q) hq (by rintro _ ⟨A, ha, hx⟩; exact ⟨A, .inr ha, hx⟩)
    rintro x hx s hs ⟨A, ha | ha, h⟩
    · exact (of_label_none (Finset.mem_filter.mp hx).2
        ⟨A, ha, x * s, h, (D.step x s hs).trans hr⟩).elim
    · exact ⟨A, ha, h⟩
  | some A =>
    by_cases ha : A ∈ P
    · apply claim A (hp A ha) (fun _ h => ⟨A, .inl ha, h⟩)
      rintro x hx s hs ⟨B, hb', hz⟩
      obtain ⟨_, z, hz', hdist⟩ := label_some (Finset.mem_filter.mp hx).2
      by_cases he : A = B
      · exact he.symm ▸ hz
      have hsep' := hsep A ha B hb' he z hz' (x * s) hz
      have ht := D.triangle z x (x * s)
      rw [D.symm z x] at ht
      have := D.step x s hs
      omega
    · have hem : U.filter (fun x => label D P r x = some A) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun _ hx => ha (label_some (Finset.mem_filter.mp hx).2).1
      rw [hem, spare_sum]
      simp

private theorem sum_radii {N d b : ℕ} {C l δ Z : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hδ : C * d ≤ δ * b) (q : ℕ → ℝ)
    (hpart : ∀ r ∈ Finset.range b, l * N ≤ Z + C * q r)
    (hall : ∑ r ∈ Finset.range b, q r ≤ (N : ℝ) * d) :
    (l - δ) * N ≤ Z := by
  have h := Finset.sum_le_sum hpart
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hc := mul_le_mul_of_nonneg_left hall hC
  have hu := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) N)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb : (0 : ℝ) < b)
  linarith only [h, hc, hu]

/-- Add one layer. Each oriented edge pays the crossing cost at most once
among `b` radii, regardless of the number of holes in this layer. -/
theorem add_layer (hsep : Separated D P (P ∪ Q) b)
    {C l δ : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hδ : C * S.card ≤ δ * b)
    (hp : ∀ A ∈ P, Good S C l A) (hq : Good S C l (holes Q)) :
    Good S C (l - δ) (holes (P ∪ Q)) := by
  intro U hu
  let L := Finset.range b
  let f (r : ℕ) (x s : Γ) :=
    if x * s ∈ U then cross (label D P (r + 1)) x (x * s) else 0
  have hsep' : Separated D P P b :=
    fun A ha B hb' => hsep A ha B (Or.inl hb')
  have hall : (∑ r ∈ L, ∑ x ∈ U, ∑ s ∈ S, f r x s) ≤ (U.card : ℝ) * S.card := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ ∈ U, ∑ _ ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro s hs
        by_cases t : x * s ∈ U
        · simpa only [f, L, ite_eq_left t] using crossing_bound hsep' x (x * s) (D.step x s hs)
        · simp [f,t]
      _ = _ := by simp
  have hpart (r : ℕ) (hr : r ∈ L) : l * U.card ≤
      spareBoundary S C U (holes (P ∪ Q)) + C * ∑ x ∈ U, ∑ s ∈ S, f r x s :=
    partition_estimate C l hC U (holes (P ∪ Q)) (label D P (r + 1))
      (block_good hsep hp hq U hu (Nat.succ_pos r)
      (Finset.mem_range.mp hr))
  exact sum_radii hC hb hδ (fun r => ∑ x ∈ U, ∑ s ∈ S, f r x s) hpart hall

theorem Good.weaken {C l l' : ℝ} {T : Set Γ} (h : Good S C l T) (hl : l' ≤ l) :
    Good S C l' T :=
  fun U hu => (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans (h U hu)

/-- Lemma 14(c), indexed by a finite list of layers. -/
theorem good_layers (D : Distance S) {C l η : ℝ} (hC : 0 ≤ C)
    (hl : l ≤ C * η) (hexp : ∀ U : Finset Γ, η * U.card ≤ boundary S U)
    (n : ℕ) (F : ℕ → Set (Finset Γ)) (δ : ℕ → ℝ) (r : ℕ → ℕ)
    (hgood : ∀ i < n, ∀ A ∈ F i, Good S C l A)
    (hd : ∀ i < n, 0 < δ i) (hr : ∀ i < n, 0 < r i)
    (hbound : ∀ i < n, C * S.card ≤ δ i * r i)
    (hsep : ∀ i j, i ≤ j → j < n → Separated D (F i) (F j) (r i)) :
    Good S C (l - ∑ i ∈ Finset.range n, δ i) (holes (⋃ i < n, F i)) := by
  induction n generalizing F δ r with
  | zero =>
    intro U _
    have hem : holes (⋃ i < 0, F i) = ∅ := by ext x; simp [holes]
    rw [hem, spareBoundary]
    have he : edges S U ∅ = 0 := by simp [edges_sum]
    rw [he, mul_zero, sub_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    have h := mul_le_mul_of_nonneg_left (hexp U) hC
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) U.card)]
  | succ n ih =>
    let Q := ⋃ i < n, F (i + 1)
    have eq : (⋃ i < n + 1, F i) = F 0 ∪ Q := by
      ext A
      simp only [Q, mem_iUnion, exists_prop, mem_union]
      constructor
      · rintro ⟨(_ | i), hi, ha⟩
        · exact .inl ha
        · exact .inr ⟨i, by omega, ha⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨0, by omega, h⟩
        · exact ⟨i + 1, by omega, h⟩
    have ht := ih (fun i => F (i + 1)) (fun i => δ (i + 1)) (fun i => r (i + 1))
      (fun i hi => hgood _ (Nat.succ_lt_succ hi)) (fun i hi => hd _ (Nat.succ_lt_succ hi))
      (fun i hi => hr _ (Nat.succ_lt_succ hi)) (fun i hi => hbound _ (Nat.succ_lt_succ hi))
      (fun i j hij hj => hsep _ _ (Nat.succ_le_succ hij) (Nat.succ_lt_succ hj))
    have hs : Separated D (F 0) (F 0 ∪ Q) (r 0) := by
      intro A ha B hb
      rcases hb with hb | hb
      · exact hsep 0 0 le_rfl (by omega) A ha B hb
      · obtain ⟨j, hj, hb'⟩ := mem_iUnion₂.mp hb
        exact hsep 0 (j + 1) (Nat.zero_le _) (by omega) A ha B hb'
    rw [eq, Finset.sum_range_succ', ← sub_sub]
    apply add_layer hs hC (hr 0 (by omega)) (hbound 0 (by omega)) _ ht
    intro A ha
    apply (hgood 0 (by omega) A ha).weaken
    exact sub_le_self _ (Finset.sum_nonneg fun i hi =>
      (hd (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))).le)

/-- Lemma 14(c) with the paper's quotient lower bound on the radii.
Positivity of the radii follows from expansion on a singleton. -/
theorem lemma14c (D : Distance S) {C l η : ℝ} (hC : 0 ≤ C)
    (hl : 0 < l) (hl' : l < C * η) (hexp : ∀ U : Finset Γ, η * U.card ≤ boundary S U)
    (n : ℕ) (F : ℕ → Set (Finset Γ)) (δ : ℕ → ℝ) (r : ℕ → ℕ)
    (hgood : ∀ i < n, ∀ A ∈ F i, Good S C l A)
    (hd : ∀ i < n, 0 < δ i)
    (hbound : ∀ i < n, C * S.card / δ i ≤ r i)
    (hsep : ∀ i j, i ≤ j → j < n → Separated D (F i) (F j) (r i)) :
    Good S C (l - ∑ i ∈ Finset.range n, δ i) (holes (⋃ i < n, F i)) := by
  have hη : η ≤ S.card := by
    simpa using (hexp {1}).trans (edges_le S {1} _)
  have hpos : 0 < C * S.card := (hl.trans hl').trans_le (mul_le_mul_of_nonneg_left hη hC)
  refine good_layers D hC hl'.le hexp n F δ r hgood hd ?_ ?_ hsep
  · intro i hi
    exact Nat.cast_pos.mp ((div_pos hpos (hd i hi)).trans_le (hbound i hi))
  · intro i hi
    exact (div_le_iff₀' (hd i hi)).mp (hbound i hi)

end Paper5.Cayley
