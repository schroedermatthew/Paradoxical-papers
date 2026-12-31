import InvariantSampling.ChoicesDefs
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §2. On a hyperfinite action, choose a symbol avoiding every list on
the last class of size strictly below the denominator. -/

namespace InvariantSampling.Choices

open Finset
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- An exhaustion written in terms of its finite classes, starting at equality. -/
private structure Classes (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  cell : ℕ → X → Finset X
  initial : ∀ x, cell 0 x = {x}
  self : ∀ n x, x ∈ cell n x
  inc : ∀ {i j}, i ≤ j → ∀ x, cell i x ⊆ cell j x
  agree : ∀ n x y, y ∈ cell n x → cell n x = cell n y
  test : ∀ n, Measurable fun z : X × X => z.2 ∈ cell n z.1
  covers : ∀ x y, SameOrbit G x y ↔ ∃ n, y ∈ cell n x

variable [StandardBorelSpace X]

private theorem classes_of_hyperfinite (hyp : Hyperfinite G X) : Nonempty (Classes G X) := by
  obtain ⟨F, hf, step, ex⟩ := hyp
  let C : ℕ → X → Finset X
    | 0, x => {x}
    | i+1, x => (hf i x).toFinset
  have h (i : ℕ) (x y : X) : y ∈ C (i+1) x ↔ (F i).rel x y := by
    simp [C]
  have here (n : ℕ) (x : X) : x ∈ C n x := by
    cases n with
    | zero => simp [C]
    | succ i => exact (h i x x).mpr ((F i).equiv.refl x)
  have more (n : ℕ) (x : X) : C n x ⊆ C (n+1) x := by
    intro y hy
    cases n with
    | zero =>
      have e : y = x := by simpa [C] using hy
      exact e.symm ▸ here 1 x
    | succ i => exact (h (i+1) x y).mpr (step i x y ((h i x y).mp hy))
  refine ⟨⟨C, fun _ => rfl, here, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij x
    induction hij with
    | refl => exact Finset.Subset.refl _
    | @step j _ ih => exact ih.trans (more j x)
  · intro n x y hy
    cases n with
    | zero => have : y = x := by simpa [C] using hy
              rw [this]
    | succ i =>
      have eq := (F i).equiv
      have hxy := (h i x y).mp hy
      ext z
      rw [h,h]
      exact ⟨eq.trans (eq.symm hxy),eq.trans hxy⟩
  · intro n
    cases n with
    | zero => simpa [C] using (measurable_snd.eq measurable_fst :
                Measurable fun z : X × X => z.2 = z.1)
    | succ i => simpa only [h] using (F i).borel
  · intro x y
    rw [ex]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n+1, (h n x y).mpr hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, (h 0 x y).mp (more 0 x hn)⟩
      | succ i => exact ⟨i,(h i x y).mp hn⟩

variable [Countable G] [MeasurableConstSMul G X]

private theorem Classes.small (F : Classes G X) (j m : ℕ) :
    Measurable (fun x => (F.cell j x).card < m) := by
  have eq : (fun x => (F.cell j x).card < m) =
      fun x => ∃ A : Finset G, A.card < m ∧
        ∀ g : G, g • x ∈ F.cell j x → ∃ a : A, a.val • x = g • x := by
    funext x
    apply propext
    have reach (y : ↥(F.cell j x)) : ∃ g : G, g • x = y.val :=
      (F.covers x y.val).mpr ⟨j,y.property⟩
    constructor
    · intro h
      choose g hg using reach
      refine ⟨univ.image g, lt_of_le_of_lt card_image_le (by simpa using h), ?_⟩
      intro a ha
      let y : ↥(F.cell j x) := ⟨a • x,ha⟩
      exact ⟨⟨g y,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩,hg y⟩
    · rintro ⟨A,hA,ha⟩
      have sub : F.cell j x ⊆ A.image (fun a => a • x) := by
        intro y hy
        obtain ⟨g,hg⟩ := reach ⟨y,hy⟩
        change g • x = y at hg
        obtain ⟨a,h⟩ := ha g (hg.symm ▸ hy)
        exact mem_image.mpr ⟨a.val,a.property,h.trans hg⟩
      exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) hA
  rw [eq]
  refine Measurable.exists fun A => measurable_const.and (Measurable.forall fun g => ?_)
  exact ((F.test j).comp (measurable_id.prodMk (measurable_const_smul g))).imp
    (Measurable.exists fun a : A =>
      (measurable_const_smul a.val).eq (measurable_const_smul g))

private theorem Classes.last (F : Classes G X) (n : ℕ) :
    ∃ j : X → ℕ, Measurable j ∧ (∀ x, j x ≤ n) ∧
      (∀ x, (F.cell (j x) x).card < 2^(n+1)) ∧
      ∀ x i, i ≤ n → (F.cell i x).card < 2^(n+1) → i ≤ j x := by
  let P (x : X) (a : ℕ) := (F.cell (n-a) x).card < 2^(n+1)
  have ex (x : X) : ∃ a, P x a := by
    refine ⟨n, ?_⟩
    simp only [P, Nat.sub_self, F.initial, card_singleton]
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero _)
  let j := fun x => n - Nat.find (ex x)
  have hm : Measurable fun x => Nat.find (ex x) :=
    measurable_find ex (fun a => (F.small (n-a) (2^(n+1))).setOf)
  refine ⟨j, (measurable_of_countable (fun a => n-a)).comp hm,
    fun _ => Nat.sub_le _ _, fun x => Nat.find_spec (ex x), ?_⟩
  intro x i hi hs
  have h : P x (n-i) := by simpa only [P,Nat.sub_sub_self hi] using hs
  have hle := Nat.find_min' (ex x) h
  unfold j
  omega

omit [StandardBorelSpace X] in
private theorem choose_symbol {d : ℕ} (P : X → Fin d → Prop)
    (hm : ∀ a, Measurable fun x => P x a) (ex : ∀ x, ∃ a, P x a) :
    ∃ s : X → Fin d, Measurable s ∧ (∀ x, P x (s x)) ∧
      ∀ x y, (∀ a, P x a ↔ P y a) → s x = s y := by
  let U (x : X) := univ.filter (P x)
  have hn (x : X) : (U x).Nonempty := by
    obtain ⟨a,ha⟩ := ex x
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let s (x : X) := (U x).min' (hn x)
  have hs (x : X) : P x (s x) := (mem_filter.mp (min'_mem (U x) (hn x))).2
  have le (x : X) (a) (h : P x a) : s x ≤ a :=
    min'_le _ _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨s, ?_, hs, ?_⟩
  · apply measurable_to_countable
    intro y
    let a := s y
    have eq (x : X) : s x = a ↔ P x a ∧ ∀ b, P x b → a ≤ b := by
      constructor
      · intro h
        rw [← h]
        exact ⟨hs x,le x⟩
      · rintro ⟨ha,h⟩
        exact le_antisymm (le x a ha) (h _ (hs x))
    change MeasurableSet {x | s x = a}
    simp only [eq]
    exact ((hm a).and (Measurable.forall fun b => (hm b).imp measurable_const)).setOf
  · intro x y h
    exact le_antisymm (le x _ ((h _).mpr (hs y))) (le y _ ((h _).mp (hs x)))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem available {d : ℕ} (hd : 0 < d) (W : X → Finset (Fin d))
    {m : ℕ} (lim : ∀ x, m * (W x).card ≤ d) (C : Finset X) (hc : C.card < m) :
    ∃ a, ∀ y ∈ C, a ∉ W y := by
  have lt : (C.biUnion W).card < (univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin]
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    calc
      _ ≤ m * (∑ y ∈ C, (W y).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ ∈ C, d := by rw [mul_sum]; exact sum_le_sum fun y _ => lim y
      _ = C.card * d := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hc hd
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨a, fun y hy h => ha (mem_biUnion.mpr ⟨y,hy,h⟩)⟩

omit [StandardBorelSpace X] in
private theorem Classes.measurable_allowed (F : Classes G X) {d : ℕ}
    (W : X → Finset (Fin d)) (a : Fin d) (hw : Measurable (fun x => a ∈ W x))
    (j : X → ℕ) (hj : Measurable j) :
    Measurable (fun x => ∀ y ∈ F.cell (j x) x, a ∉ W y) := by
  have eq : (fun x => ∀ y ∈ F.cell (j x) x, a ∉ W y) =
      (fun x => ∀ i, j x = i → ∀ g : G, g • x ∈ F.cell i x → a ∉ W (g • x)) := by
    funext x
    apply propext
    constructor
    · rintro h i rfl
      exact fun g => h (g • x)
    · intro h y hy
      obtain ⟨g,rfl⟩ := (F.covers x y).mpr ⟨_,hy⟩
      exact h _ rfl g hy
  rw [eq]
  refine Measurable.forall fun i => (hj.eq measurable_const).imp (Measurable.forall fun g => ?_)
  exact ((F.test i).comp (measurable_id.prodMk (measurable_const_smul g))).imp
    (hw.comp (measurable_const_smul g)).not

/-- The forward direction gives success at every point and every time. -/
theorem avoid_everywhere (hyp : Hyperfinite G X)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (W : ∀ n, X → Finset (Fin (d n)))
    (hw : ∀ n a, Measurable fun x => a ∈ W n x)
    (lim : ∀ n x, 2^(n+1) * (W n x).card ≤ d n) :
    ∃ s : ∀ n, X → Fin (d n), (∀ n, Measurable (s n)) ∧
      Coherent G s ∧ ∀ n x, s n x ∉ W n x := by
  obtain ⟨F⟩ := classes_of_hyperfinite hyp
  choose j hj hle hsmall hmax using F.last
  let P (n : ℕ) (x : X) (a : Fin (d n)) := ∀ y ∈ F.cell (j n x) x, a ∉ W n y
  have hm (n) (a) : Measurable fun x => P n x a :=
    F.measurable_allowed _ a (hw n a) _ (hj n)
  have ex (n) (x : X) : ∃ a, P n x a := available (hd n) _ (lim n) _ (hsmall n x)
  choose s hs ha agree using fun n => choose_symbol (P n) (hm n) (ex n)
  refine ⟨s, hs, ?_, fun n x => ha n x x (F.self _ _)⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := (F.covers x y).mp hxy
  refine ⟨max i (F.cell i x).card, ?_⟩
  intro n hn
  have hin := le_trans (le_max_left _ _) hn
  have same (k : ℕ) (hk : i ≤ k) : F.cell k x = F.cell k y :=
    F.agree _ _ _ (F.inc hk x hi)
  have small : (F.cell i x).card < 2^(n+1) :=
    lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) hn) (Nat.lt_succ_self n))
      Nat.lt_two_pow_self
  have left := same _ (hmax n x i hin small)
  have right := same _ (hmax n y i hin (by rwa [← same i le_rfl]))
  have eq : j n x = j n y := by
    apply le_antisymm
    · exact hmax n y _ (hle n x) (by rw [← left]; exact hsmall n x)
    · exact hmax n x _ (hle n y) (by rw [right]; exact hsmall n y)
  apply agree n x y
  intro a
  unfold P
  rw [left,eq]

/-- Hyperfiniteness implies coherent solvability without amenability. -/
theorem hyperfinite_solvable (hyp : Hyperfinite G X) : Solvable G X := by
  intro d hd W hw lim
  obtain ⟨s,hs,coh,all⟩ := avoid_everywhere hyp d hd W hw lim
  exact ⟨s,hs,coh,fun y => ⟨y, ⟨1, one_smul _ _⟩, fun N => ⟨N,le_rfl,all _ _⟩⟩⟩

end

end InvariantSampling.Choices
