import RandomFinitePartitions.Order
import RandomFinitePartitions.Race

/-! # §3.2. Uniform finite sampling from rounded colored labels -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

open ProbabilityTheory
variable {n : ℕ}

def different (U V : Finset (Fin n)) := (U ∪ V) \ (U ∩ V)

theorem ratio {U V : Finset (Fin n)} {m : ℕ} (e : 0 < m)
    (a : U.card = m) (b : V.card = m) :
    ((different U V).card : ℝ) / (U ∪ V).card = phi ((different U V).card / (m:ℝ)) := by
  have h := Finset.card_union_add_card_inter U V
  have sub : U ∩ V ⊆ U ∪ V := fun i hi => Finset.mem_union_left _ (Finset.mem_inter.mp hi).1
  have k := Finset.card_sdiff_add_card_inter (U ∪ V) (U ∩ V)
  rw [Finset.inter_eq_right.mpr sub] at k
  have l : 2 * (U ∪ V).card = 2*m + (different U V).card := by unfold different; omega
  have p : (0:ℝ) < m := by exact_mod_cast e
  have d : (0:ℝ) ≤ (different U V).card := Nat.cast_nonneg _
  have z : (2:ℝ) * (U ∪ V).card = 2*m + (different U V).card := by exact_mod_cast l
  have q : 0 < ((U ∪ V).card : ℝ) := by linarith
  unfold phi
  have hp : 0 < 1 + ((different U V).card : ℝ) / m / 2 := by positivity
  rw [div_eq_div_iff q.ne' hp.ne']
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (different U V).card) z]

/-- The remaining construction input for (8). The difference bound is
the scaled L¹ bound on two rounded rows, before choosing any order. -/
structure Labels (B : Geometry E) (r S : ℕ) (p : Kernel E) (δ : ℝ) where
  n : ℕ
  m : ℕ
  pos : 0 < m
  U : X → Finset (Fin n)
  size : ∀ x, (U x).card = m
  test : Measurable U
  center : Fin n → X → X
  borel : ∀ i, Measurable (center i)
  near : ∀ x i, i ∈ U x → center i x ∈ B.W S x
  shared : ∀ x y, y ∈ B.W r x → ∀ i, i ∈ U x → i ∈ U y → center i x = center i y
  cost : ∀ x y, y ∈ B.W r x →
    ((different (U x) (U y)).card : ℝ) ≤ m * (p.defect x y + δ)

variable {B : Geometry E} {r S : ℕ} {p : Kernel E} {δ : ℝ}

namespace Labels
variable (L : Labels B r S p δ)

theorem nonempty (x : X) : (L.U x).Nonempty := Finset.card_pos.mp ((L.size x).symm ▸ L.pos)

def firstAt (σ : Orders L.n) (x : X) := (winner (L.U x) (L.nonempty x) σ).choose

theorem selected (σ : Orders L.n) (x : X) : σ ∈ wins (L.U x) (L.firstAt σ x) :=
  (winner (L.U x) (L.nonempty x) σ).choose_spec

def chosen (σ : Orders L.n) (x : X) := L.center (L.firstAt σ x) x

theorem measurable (σ : Orders L.n) : Measurable (L.chosen σ) := by
  have m : Measurable (L.firstAt σ) := by
    apply measurable_to_countable'
    intro i
    have eq : L.firstAt σ ⁻¹' {i} = {x | σ ∈ wins (L.U x) i} := by
      ext x
      change L.firstAt σ x = i ↔ σ ∈ wins (L.U x) i
      exact ⟨fun h => h ▸ L.selected σ x,unique (L.selected σ x)⟩
    rw [eq]
    exact ((measurable_of_countable (fun F => σ ∈ wins F i)).comp L.test).setOf
  exact (measurable_from_prod_countable_right (f := fun z : Fin L.n × X => L.center z.1 z.2)
    L.borel).comp (m.prodMk measurable_id)

theorem close (σ : Orders L.n) (x y : X) (h : L.chosen σ x = L.chosen σ y) :
    y ∈ B.W (2*S) x := by
  have a : L.chosen σ x ∈ B.W S x := L.near x _ (L.selected σ x).1
  have b : L.chosen σ y ∈ B.W S y := L.near y _ (L.selected σ y).1
  rw [h] at a
  rw [two_mul]
  exact B.triangle a (B.symm b)

def relation [StandardBorelSpace X] : Random E (Orders L.n) where
  part := fun σ => {
    toSetoid := Setoid.ker (L.chosen σ)
    test := ((L.measurable σ).comp measurable_fst).eq ((L.measurable σ).comp measurable_snd)
    fin := fun x => (B.finite _ _).subset fun y e => L.close σ x y e }
  sub := fun σ x y h => B.sub _ _ _ (L.close σ x y h)
  test := measurable_from_prod_countable_right fun σ =>
    ((L.measurable σ).comp measurable_fst).eq ((L.measurable σ).comp measurable_snd)

theorem selection [StandardBorelSpace X] (x y : X) (w : y ∈ B.W r x) :
    L.relation.sep (uniformOn univ) x y ≤
      phi (((different (L.U x) (L.U y)).card : ℝ) / L.m) := by
  let U := L.U x
  let V := L.U y
  rw [← ratio L.pos (L.size x) (L.size y)]
  apply bad_bound (V := different U V) (U := U ∪ V) (fun _ e => (Finset.mem_sdiff.mp e).1)
  intro σ no
  obtain ⟨i,h⟩ := winner (U ∪ V) ((L.nonempty x).mono Finset.subset_union_left) σ
  refine ⟨i,Finset.mem_sdiff.mpr ⟨h.1,?_⟩,h⟩
  intro both
  obtain ⟨a,b⟩ := Finset.mem_inter.mp both
  have l : L.firstAt σ x = i :=
    unique (L.selected σ x) ⟨a,fun j e => h.2 j (Finset.mem_union_left _ e)⟩
  have k : L.firstAt σ y = i :=
    unique (L.selected σ y) ⟨b,fun j e => h.2 j (Finset.mem_union_right _ e)⟩
  apply no
  change L.center (L.firstAt σ x) x = L.center (L.firstAt σ y) y
  rw [l,k]
  exact L.shared x y w i a b

end Labels

/-- The feasible bounds from uniform lists of orders of a finite alphabet. -/
def UniformLists (B : Geometry E) (r D : ℕ) (t : ℝ) :=
  0 ≤ t ∧ ∃ (n : ℕ) (J : Random E (Orders n)),
    (∀ σ x y, (J.part σ).r x y → y ∈ B.W D x) ∧
    ∀ x y, y ∈ B.W r x → J.sep (uniformOn univ) x y ≤ t

def Rounding (B : Geometry E) (r S : ℕ) :=
  ∀ p : Kernel E, (∀ x z, z ∉ B.W S x → p.p x z = 0) →
    ∀ δ : ℝ, 0 < δ → Nonempty (Labels B r S p δ)

theorem lists_global {t : ℝ} (h : UniformLists B r S t) : GlobalParts B r S t := by
  obtain ⟨a,n,J,d,k⟩ := h
  exact ⟨a,draws n,J,d,k⟩

variable [StandardBorelSpace X]

theorem list_bound (rounding : Rounding B r S) (ε : ℝ) (e : 0 < ε) :
    UniformLists B r (2*S) (phi (opt (BorelRows B r S)) + ε) := by
  let a := opt (BorelRows B r S)
  have ha : 0 ≤ a := nonneg (fun _ p => p.1) (dirac B r S)
  have l : a < a + ε/2 := lt_add_of_pos_right _ (half_pos e)
  obtain ⟨t,⟨_,p,s,b⟩,lt⟩ := exists_lt_of_csInf_lt (s := {t | BorelRows B r S t})
    ⟨_,dirac B r S⟩ l
  let L := (rounding p s (ε/2) (half_pos e)).some
  have ph : 0 ≤ phi a := by unfold phi; positivity
  refine ⟨add_nonneg ph e.le,L.n,L.relation,L.close,?_⟩
  intro x y w
  refine (L.selection x y w).trans (phi_add (by positivity) ha e.le ?_)
  rw [div_le_iff₀ (by exact_mod_cast L.pos : (0:ℝ) < L.m),mul_comm]
  exact (L.cost x y w).trans (mul_le_mul_of_nonneg_left (by linarith [b x y w])
    (Nat.cast_nonneg _))

/-- Proposition 3, second bound, conditional on the rounded label construction. -/
theorem proposition3_second (h : Rounding B r S) :
    opt (GlobalParts B r (2*S)) ≤ opt (UniformLists B r (2*S)) ∧
    opt (UniformLists B r (2*S)) ≤ phi (opt (BorelRows B r S)) :=
  ⟨opt_mono (fun _ p => p.1) ⟨_,list_bound h 1 one_pos⟩ (fun _ => lists_global),
    le_of_forall_pos_le_add fun ε e => below (fun _ p => p.1) (list_bound h ε e)⟩

#print axioms proposition3_second

end RandomFinitePartitions.Fixed
