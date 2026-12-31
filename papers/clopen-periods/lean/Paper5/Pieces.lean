import Mathlib.Topology.LocallyConstant.Basic
import Paper5.Basic

/-!
# Clopen pieces and stacks (§§1.1 and 2.1)

A stack is specified by its height at each point. Composition splits pieces
by numbering each of the two finite families over the common intermediate
stack, as in the proof of the word criterion in Paper 2.
-/

noncomputable section
open Classical Finset Filter
namespace Paper5

variable {V I : Type*} [TopologicalSpace V]

theorem locallyConstant_pi {α : Type*} [Finite I] {f : V → I → α}
    (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [eventually_all.mpr (fun i => (h i).eventually_eq x)] with y hy
  exact funext hy

theorem lc_if {U : Set V} (hU : IsClopen U) {α : Type*} {f g : V → α}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant fun x => if x ∈ U then f x else g x := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [hU.2.mem_nhds hx, hf.eventually_eq x] with y hy h
    simp only [ite_eq_left hy, ite_eq_left hx, h]
  · filter_upwards [hU.1.isOpen_compl.mem_nhds hx, hg.eventually_eq x] with y hy h
    simp only [ite_eq_right (show y ∉ U from hy), ite_eq_right hx, h]


def stack (A : Set V) (k : ℕ) (x : V) := if x ∈ A then k else 0

theorem stack_lc {A : Set V} (h : IsClopen A) (k : ℕ) : IsLocallyConstant (stack A k) :=
  lc_if h (.const k) (.const 0)

variable {Γ : Type*} [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
  {p q r s : V → ℕ}

def motion (g : Γ) : V ≃ₜ V := Homeomorph.smul g

@[simp] theorem motion_apply (g : Γ) (x : V) : motion g x = g • x := rfl

theorem clopen_move {A : Set V} (ha : IsClopen A) (e : V ≃ₜ V) : IsClopen (e '' A) :=
  ⟨e.isClosedMap _ ha.1, e.isOpenMap _ ha.2⟩

/-- Count each clopen piece once at each endpoint. -/
def Moves (Γ : Type*) [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V] (p q : V → ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → Set V) (g : J → Γ),
    (∀ i, IsClopen (A i)) ∧ (∀ x, ∑ i, stack (A i) 1 x = p x) ∧
    (∀ y, ∑ i, stack (motion (g i) '' A i) 1 y = q y)

section Numbering
variable {J : Type*} [Fintype J]

def slotsOf (v : J → ℕ) : Finset J := univ.filter fun i => v i = 1

def numberOf (v : J → ℕ) (i : J) : ℕ :=
  if h : i ∈ slotsOf v then (Fintype.equivFin (slotsOf v) ⟨i, h⟩).val else 0

/-- The numbering depends only on which finitely many pieces contain the point. -/
def number (A : J → Set V) (i : J) (x : V) :=
  numberOf (fun j => stack (A j) 1 x) i

theorem number_lc (A : J → Set V) (ha : ∀ i, IsClopen (A i)) (i : J) :
    IsLocallyConstant (number A i) :=
  (locallyConstant_pi fun j => stack_lc (ha j) 1).comp (fun v => numberOf v i)

omit [TopologicalSpace V] in
theorem number_props (A : J → Set V) (x : V) (n : ℕ) :
    (∀ i, x ∈ A i → number A i x < ∑ j, stack (A j) 1 x) ∧
      (n < ∑ i, stack (A i) 1 x → ∃! i, x ∈ A i ∧ number A i x = n) := by
  let v := fun j => stack (A j) 1 x
  let S := slotsOf v
  have hm (i : J) : i ∈ S ↔ x ∈ A i := by simp [S, slotsOf, v, stack]
  have he : Fintype.card S = ∑ i, stack (A i) 1 x := by
    rw [Fintype.card_coe]
    simp [S, slotsOf, v, stack, sum_boole]
  let f := Fintype.equivFin S
  have hn (i : S) : number A i x = (f i).val := dite_eq_left i.property
  rw [← he]
  constructor
  · intro i hi
    rw [hn ⟨i, (hm i).2 hi⟩]
    exact Fin.isLt _
  · intro h
    let i := f.symm ⟨n, h⟩
    refine ⟨i, ⟨(hm _).1 i.property, (hn i).trans (congrArg Fin.val (f.apply_symm_apply _))⟩, ?_⟩
    rintro j ⟨hj, hj'⟩
    have heq : f ⟨j, (hm j).2 hj⟩ = ⟨n,h⟩ := Fin.ext ((hn _).symm.trans hj')
    exact congrArg Subtype.val (f.injective (heq.trans (f.apply_symm_apply _).symm))

end Numbering

omit [TopologicalSpace V] in
theorem count_split {J : Type*} [Fintype J] (D : J → Set V) (x : V)
    (A : Set V) (hs : ∀ i, x ∈ D i → x ∈ A)
    (hu : x ∈ A → ∃! i, x ∈ D i) :
    ∑ i, stack (D i) 1 x = stack A 1 x := by
  by_cases hx : x ∈ A
  · obtain ⟨i, hi, he⟩ := hu hx
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ?_)]
    · simp [stack, hx, hi]
    · simp [stack, show x ∉ D j from fun h => hj (he _ h)]
  · simp [stack, hx, show ∀ i, x ∉ D i from fun i h => hx (hs i h)]

theorem Moves.trans (h : Moves Γ p q) (h' : Moves Γ q r) : Moves Γ p r := by
  obtain ⟨J, _, A, u, ha, hp, hq⟩ := h
  obtain ⟨K, _, C, v, hc, hq', hr⟩ := h'
  let e (i : J) : V ≃ₜ V := motion (u i)
  let f (j : K) : V ≃ₜ V := motion (v j)
  let B (i : J) := e i '' A i
  have hb (i : J) : IsClopen (B i) := clopen_move (ha i) _
  let D (i : J) (j : K) := A i ∩ e i ⁻¹' (C j ∩ {y | number B i y = number C j y})
  have hd (i : J) (j : K) : IsClopen (D i j) := by
    have he : IsLocallyConstant (fun y => number B i y = number C j y) :=
      (number_lc B hb i).comp₂ (number_lc C hc j) (· = ·)
    refine (ha i).inter (((hc j).inter ?_).preimage (e i).continuous)
    simpa using he.isClopen_fiber True
  let E (i : J) (j : K) := (e i).trans (f j) '' D i j
  have memE (i : J) (j : K) (z : V) :
      z ∈ E i j ↔ z ∈ f j '' C j ∧ (f j).symm z ∈ B i ∧
        number B i ((f j).symm z) = number C j ((f j).symm z) := by
    constructor
    · rintro ⟨x, ⟨hx, hy, he⟩, rfl⟩
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      exact ⟨⟨_, hy, rfl⟩, ⟨x, hx, rfl⟩, he⟩
    · rintro ⟨⟨y, hy, rfl⟩, hb, he⟩
      rw [Homeomorph.symm_apply_apply] at hb he
      obtain ⟨x, hx, rfl⟩ := hb
      exact ⟨x, ⟨hx, hy, he⟩, rfl⟩
  have he (i : J) (j : K) : (motion (v j * u i) : V ≃ₜ V) = (e i).trans (f j) := by
    ext x
    exact mul_smul _ _ _
  refine ⟨J × K, inferInstance, fun ij => D ij.1 ij.2, fun ij => v ij.2 * u ij.1,
    fun ij => hd _ _, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_prod_type, ← hp]
    refine sum_congr rfl fun i _ => count_split (D i) x (A i) (fun _ h => h.1) ?_
    intro hx
    have hn := (number_props B (e i x) 0).1 i ⟨x, hx, rfl⟩
    change number B i (e i x) < ∑ j, stack (e j '' A j) 1 (e i x) at hn
    rw [hq, ← hq'] at hn
    obtain ⟨j, ⟨hj, he⟩, hu⟩ := (number_props C (e i x) _).2 hn
    exact ⟨j, ⟨hx, hj, he.symm⟩, fun j' hj' => hu j' ⟨hj'.2.1, hj'.2.2.symm⟩⟩
  · intro z
    rw [Fintype.sum_prod_type, sum_comm, ← hr]
    simp only [he]
    refine sum_congr rfl fun j _ => count_split (fun i => E i j) z _ (fun i h =>
      ((memE i j z).mp h).1) ?_
    rintro ⟨y, hy, rfl⟩
    have hn := (number_props C y 0).1 j hy
    rw [hq', ← hq] at hn
    obtain ⟨i, hi, hu⟩ := (number_props B y _).2 hn
    simp only [memE, f, Homeomorph.symm_apply_apply]
    exact ⟨i, ⟨⟨_, hy, rfl⟩, hi⟩, fun i' hi' => hu _ hi'.2⟩

theorem Moves.symm (h : Moves Γ p q) : Moves Γ q p := by
  obtain ⟨J, _, A, g, ha, hp, hq⟩ := h
  have back (i : J) : motion (g i)⁻¹ '' (motion (g i) '' A i) = A i := by
    rw [Set.image_image]
    simp
  refine ⟨J, inferInstance, fun i => motion (g i) '' A i, fun i => (g i)⁻¹,
    fun i => clopen_move (ha i) _, hq, fun x => ?_⟩
  simpa only [back] using hp x

theorem Moves.add (h : Moves Γ p q) (h' : Moves Γ r s) :
    Moves Γ (p+r) (q+s) := by
  obtain ⟨J, _, A, e, ha, hp, hq⟩ := h
  obtain ⟨K, _, B, f, hb, hr, hs⟩ := h'
  refine ⟨J ⊕ K, inferInstance, Sum.elim A B, Sum.elim e f, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact ha i
    · exact hb j
  · intro x
    exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (hp x) (hr x))
  · intro x
    exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (hq x) (hs x))

theorem levels {m n : ℕ} (h : n ≤ m) :
    ∑ i : Fin m, (if i.val < n then 1 else 0 : ℕ) = n := by
  have he : ((range m).filter fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then 1 else 0 : ℕ → ℕ), sum_boole, he]
  simp

variable [CompactSpace V]

theorem Moves.shift (g : Γ) (hp : IsLocallyConstant p) :
    Moves Γ p (fun y => p (g⁻¹ • y)) := by
  obtain ⟨m, hm⟩ := hp.range_finite.bddAbove
  let A := fun i : Fin m => {x | i.val < p x}
  have he (x : V) : ∑ i, stack (A i) 1 x = p x := by
    refine Eq.trans ?_ (levels (hm (Set.mem_range_self x)))
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < p x <;> simp [A,stack,hi]
  refine ⟨Fin m, inferInstance, A, fun _ => g, fun i => ?_, he, fun y => ?_⟩
  · simpa [A] using (hp.comp fun n => i.val < n).isClopen_fiber True
  · dsimp only
    rw [← he (g⁻¹ • y)]
    refine sum_congr rfl fun i _ => ?_
    have eq : y ∈ motion g '' A i ↔ g⁻¹ • y ∈ A i :=
      ⟨fun ⟨x,hx,h⟩ => by rw [← h, motion_apply, inv_smul_smul]; exact hx,
        fun h => ⟨_, h, smul_inv_smul _ _⟩⟩
    by_cases h : g⁻¹ • y ∈ A i <;> simp [stack,eq,h]

theorem Moves.refl (Γ : Type*) [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
    (hp : IsLocallyConstant p) : Moves Γ p p := by
  simpa using Moves.shift (1 : Γ) hp

end Paper5
