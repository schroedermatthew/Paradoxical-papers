import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Paper 4: counting edges by weights (Section 10)

Let motions act on a set. Join `x` to `a x` for each motion `a`. We give each end of an edge a weight. If the two ends of an edge
together weigh at least `c₁`, and the ends at a point together weigh at most `c₂`, then `c₁ |K| ≤ c₂ |Y|` for every finite graph
with the vertices `Y` and the edges `K`. The weights in dimension three come from the eigenvalues of a matrix of trace zero over a
field of characteristic `p`. The letters at a point belong to rows that are eigenvectors of this matrix.
-/

namespace Paper4

open scoped Classical Matrix

/-- **Counting edges by weights.** The letter `(a, true)` leads from `x` to `a x` and `(a, false)` leads back. -/
theorem card_edges_le_of_weights {X A : Type*} [Fintype A] (act : A → X → X) (hact : ∀ a, Function.Injective (act a))
    (w : X → A × Bool → ℕ) {c₁ c₂ : ℕ} (hedge : ∀ x a, c₁ ≤ w x (a, true) + w (act a x) (a, false))
    (hvertex : ∀ x, ∑ s, w x s ≤ c₂) (Y : Finset X) (K : Finset (X × A)) (hK : ∀ e ∈ K, e.1 ∈ Y ∧ act e.2 e.1 ∈ Y) :
    c₁ * K.card ≤ c₂ * Y.card := by
  have hinj : Set.InjOn (fun e : X × A => (act e.2 e.1, e.2)) (K : Set (X × A)) := by
    rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change a = a' at h2
    subst h2
    exact Prod.ext (hact a h1) rfl
  have h1 : ∑ e ∈ K, w e.1 (e.2, true) ≤ ∑ e ∈ Y ×ˢ (Finset.univ : Finset A), w e.1 (e.2, true) :=
    Finset.sum_le_sum_of_subset fun e he => Finset.mem_product.2 ⟨(hK e he).1, Finset.mem_univ _⟩
  have h2 : ∑ e ∈ K, w (act e.2 e.1) (e.2, false) ≤ ∑ e ∈ Y ×ˢ (Finset.univ : Finset A), w e.1 (e.2, false) := by
    rw [← Finset.sum_image (f := fun e : X × A => w e.1 (e.2, false)) hinj]
    refine Finset.sum_le_sum_of_subset fun e he => ?_
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_product.2 ⟨(hK e' he').2, Finset.mem_univ _⟩
  calc c₁ * K.card = ∑ e ∈ K, c₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ K, (w e.1 (e.2, true) + w (act e.2 e.1) (e.2, false)) := Finset.sum_le_sum fun e _ => hedge e.1 e.2
    _ = ∑ e ∈ K, w e.1 (e.2, true) + ∑ e ∈ K, w (act e.2 e.1) (e.2, false) := Finset.sum_add_distrib
    _ ≤ ∑ e ∈ Y ×ˢ (Finset.univ : Finset A), w e.1 (e.2, true) + ∑ e ∈ Y ×ˢ (Finset.univ : Finset A), w e.1 (e.2, false) :=
        Nat.add_le_add h1 h2
    _ = ∑ x ∈ Y, ∑ s, w x s := by
        rw [Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_bool]
    _ ≤ ∑ x ∈ Y, c₂ := Finset.sum_le_sum fun x _ => hvertex x
    _ = c₂ * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

section Eigenvectors

/-- The row `λ(ρ) = (ρ, -1)`. Its kernel is spanned by the column `(1, ρ)`. -/
def rowV {k : Type*} [CommRing k] (ρ : k) : Fin 2 → k := ![ρ, -1]

variable {k : Type*} [Field k] {X : Matrix (Fin 2) (Fin 2) k} {w w' ε ε' : k}

/-- The equation of an eigenvector in coordinates. -/
theorem rowV_eigen : rowV w ᵥ* X = ε • rowV w ↔ w * X 0 0 - X 1 0 = ε * w ∧ w * X 0 1 - X 1 1 = -ε := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [rowV, Matrix.vecMul, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The eigenvalue that belongs to the row `λ(w)`, if this row is an eigenvector. -/
def eig (X : Matrix (Fin 2) (Fin 2) k) (w : k) : k := X 1 1 - w * X 0 1

/-- Two different rows that are eigenvectors of a matrix of trace zero have eigenvalues with the sum zero. -/
theorem eigen_add (hX : X.trace = 0) (h : rowV w ᵥ* X = ε • rowV w) (h' : rowV w' ᵥ* X = ε' • rowV w') (hne : w ≠ w') :
    ε + ε' = 0 := by
  obtain ⟨a, b⟩ := rowV_eigen.1 h
  obtain ⟨a', b'⟩ := rowV_eigen.1 h'
  rw [Matrix.trace_fin_two] at hX
  have h1 : (w - w') * (ε + ε') = 0 := by linear_combination (w - w') * hX - a + a' + w * b' - w' * b
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)

/-- If one of the eigenvalues is zero, then the matrix is zero. So a nonzero nilpotent matrix has only one line of eigenvectors. -/
theorem eq_zero_of_eigen (hX : X.trace = 0) (h : rowV w ᵥ* X = ε • rowV w) (h' : rowV w' ᵥ* X = ε' • rowV w') (hne : w ≠ w')
    (hε : ε = 0) : X = 0 := by
  have h1 := eigen_add hX h h' hne
  rw [hε, zero_add] at h1
  obtain ⟨a, b⟩ := rowV_eigen.1 h
  obtain ⟨a', b'⟩ := rowV_eigen.1 h'
  rw [hε] at a b
  rw [h1] at a' b'
  have hsub := sub_ne_zero.2 hne
  have x00 : X 0 0 = 0 := (mul_eq_zero.1 (show (w - w') * X 0 0 = 0 by linear_combination a - a')).resolve_left hsub
  have x01 : X 0 1 = 0 := (mul_eq_zero.1 (show (w - w') * X 0 1 = 0 by linear_combination b - b')).resolve_left hsub
  rw [x00] at a
  rw [x01] at b
  ext i j
  fin_cases i <;> fin_cases j
  · exact x00
  · exact x01
  · change X 1 0 = 0
    linear_combination -a
  · change X 1 1 = 0
    linear_combination -b

/-- **The weights at a point.** The letters with a positive weight belong to pairwise independent eigenvectors of one matrix of trace
zero. If it is not zero, then there are at most two of them, and two of them have opposite eigenvalues. -/
theorem sum_weights_le (h2 : (2 : k) ≠ 0) (hX : X.trace = 0) {L : Type*} [Fintype L] {ρ : L → k} (hρ : Function.Injective ρ)
    (W : L → ℕ) {c : ℕ} (hW : ∀ s, W s ≠ 0 → rowV (ρ s) ᵥ* X = eig X (ρ s) • rowV (ρ s)) (hc : ∀ s, W s ≤ c)
    (hpair : ∀ s s', s ≠ s' → W s ≠ 0 → W s' ≠ 0 → eig X (ρ s) + eig X (ρ s') = 0 → W s + W s' ≤ c)
    (hzero : X = 0 → ∀ s, W s = 0) : ∑ s, W s ≤ c := by
  have h1 : ∑ s, W s = ∑ s ∈ Finset.univ.filter fun s => W s ≠ 0, W s := (Finset.sum_filter_ne_zero _).symm
  rw [h1]
  set R := Finset.univ.filter fun s => W s ≠ 0 with hR
  have hmem : ∀ s ∈ R, W s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  rcases Nat.lt_or_ge 2 R.card with h3 | h3
  · -- of three eigenvalues two are equal, and then they are zero
    exfalso
    obtain ⟨s, hs, s', hs', s'', hs'', hne, hne', hne''⟩ := Finset.two_lt_card.1 h3
    have e1 := eigen_add hX (hW s (hmem s hs)) (hW s' (hmem s' hs')) (hρ.ne hne)
    have e2 := eigen_add hX (hW s (hmem s hs)) (hW s'' (hmem s'' hs'')) (hρ.ne hne')
    have e3 := eigen_add hX (hW s' (hmem s' hs')) (hW s'' (hmem s'' hs'')) (hρ.ne hne'')
    have e4 : (2 : k) * eig X (ρ s) = 0 := by linear_combination e1 + e2 - e3
    exact hmem s hs (hzero (eq_zero_of_eigen hX (hW s (hmem s hs)) (hW s' (hmem s' hs')) (hρ.ne hne)
      ((mul_eq_zero.1 e4).resolve_left h2)) s)
  · rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with h4 | h4 | h4
    · rw [Finset.card_eq_zero.1 h4, Finset.sum_empty]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h4
      rw [hs, Finset.sum_singleton]
      exact hc s
    · obtain ⟨s, s', hne, hs⟩ := Finset.card_eq_two.1 h4
      rw [hs, Finset.sum_pair hne]
      have h5 := hmem s (hs ▸ Finset.mem_insert_self _ _)
      have h6 := hmem s' (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hpair s s' hne h5 h6 (eigen_add hX (hW s h5) (hW s' h6) (hρ.ne hne))

end Eigenvectors

section Residues

variable (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

/-- The weight of an eigenvalue. In the prime field it is twice the representative between `0` and `p - 1`, and elsewhere it is `p`. -/
noncomputable def residueWeight (z : k) : ℕ :=
  if h : ∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = z then 2 * h.choose.val else p

theorem residueWeight_cast (j : ZMod p) : residueWeight p (ZMod.castHom (dvd_refl p) k j) = 2 * j.val := by
  have h : ∃ j' : ZMod p, ZMod.castHom (dvd_refl p) k j' = ZMod.castHom (dvd_refl p) k j := ⟨j, rfl⟩
  rw [residueWeight, dif_pos h, (ZMod.castHom (dvd_refl p) k).injective h.choose_spec]

theorem residueWeight_le (z : k) : residueWeight p z ≤ 2 * p := by
  rw [residueWeight]
  split_ifs with h
  · have := h.choose.val_lt
    omega
  · omega

theorem residueWeight_zero : residueWeight p (0 : k) = 0 := by
  rw [← _root_.map_zero (ZMod.castHom (dvd_refl p) k), residueWeight_cast, ZMod.val_zero, mul_zero]

/-- Section 10.2. Opposite nonzero eigenvalues have total weight 2p. -/
theorem residueWeight_neg_of_ne_zero {z : k} (hz : z ≠ 0) :
    residueWeight p z + residueWeight p (-z) = 2 * p := by
  by_cases h : ∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = z
  · obtain ⟨j, rfl⟩ := h
    have hj : j ≠ 0 := fun h0 => hz (by rw [h0, _root_.map_zero])
    rw [← _root_.map_neg, residueWeight_cast, residueWeight_cast, ZMod.neg_val, ite_eq_right hj]
    have := j.val_lt
    omega
  · have h' : ¬∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = -z := by
      rintro ⟨j, hj⟩
      exact h ⟨-j, by rw [_root_.map_neg, hj, neg_neg]⟩
    rw [residueWeight, dite_eq_right h, residueWeight, dite_eq_right h']
    omega

theorem residueWeight_neg (z : k) : residueWeight p z + residueWeight p (-z) ≤ 2 * p := by
  by_cases hz : z = 0
  · rw [hz, neg_zero, residueWeight_zero, zero_add]
    exact Nat.zero_le _
  · exact (residueWeight_neg_of_ne_zero p hz).le

/-- Section 10.2. The two weights sum to exactly 2(p − 1) in the prime field. -/
theorem residueWeight_edge_cast (j : ZMod p) :
    let z := ZMod.castHom (dvd_refl p) k j
    residueWeight p z + residueWeight p (-z - 1) = 2 * (p - 1) := by
  dsimp only
  rw [← _root_.map_neg, ← _root_.map_one (ZMod.castHom (dvd_refl p) k), ← _root_.map_sub,
    residueWeight_cast, residueWeight_cast, show -j - 1 = -1 - j by ring]
  have h : (-1 : ZMod p).val = p - 1 := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact ZMod.val_neg_one q
  have hj := j.val_lt
  rw [ZMod.val_sub (by omega), h]
  omega

/-- Section 10.2. Outside the prime field each end of the edge has weight p. -/
theorem residueWeight_edge_of_not_cast {z : k} (h : ¬∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = z) :
    residueWeight p z + residueWeight p (-z - 1) = 2 * p := by
  have h' : ¬∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = -z - 1 := by
    rintro ⟨j, hj⟩
    exact h ⟨-j - 1, by rw [_root_.map_sub, _root_.map_neg, hj, _root_.map_one]; ring⟩
  rw [residueWeight, dite_eq_right h, residueWeight, dite_eq_right h']
  omega

theorem residueWeight_edge (z : k) : 2 * (p - 1) ≤ residueWeight p z + residueWeight p (-z - 1) := by
  by_cases h : ∃ j : ZMod p, ZMod.castHom (dvd_refl p) k j = z
  · obtain ⟨j, rfl⟩ := h
    exact (residueWeight_edge_cast (k := k) p j).ge
  · rw [residueWeight_edge_of_not_cast p h]
    omega

end Residues

end Paper4
