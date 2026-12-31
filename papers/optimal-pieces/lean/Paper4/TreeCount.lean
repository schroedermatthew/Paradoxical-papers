import Paper4.Lemma13
import Paper4.EdgeCount
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Paper 4: counting edges in dimension four

A free group acts on a set, and no nontrivial word fixes a point of the finite set `Y`. The edges of the letters in `Y` form a
forest. Further edges leave the trees at exits. If exits are far apart in the trees, then there are hardly more edges than
vertices (`count_edges`). This is the count in Section 8.5.
-/

namespace Paper4

open scoped Classical

variable {X C B : Type*} {g : C → Equiv.Perm X}

theorem perm_inv_apply_self (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x

section Tree

variable {Y : Finset X} {K : Finset (X × C)}

/-- **Fewer edges than points.** The points of `Y` lie in one orbit of the free group, and only the empty word fixes `y₀`. So Lemma 4
applies with `r = 0`. -/
theorem card_edges_lt {y₀ : X} (hy₀ : y₀ ∈ Y) (hY : ∀ y ∈ Y, ∃ h, FreeGroup.lift g h y₀ = y)
    (hfree : ∀ h, FreeGroup.lift g h y₀ = y₀ → h = 1) (hK : ∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) : K.card + 1 ≤ Y.card := by
  letI : MulAction (FreeGroup C) X := MulAction.compHom X (FreeGroup.lift g)
  have hact : ∀ (h : FreeGroup C) (x : X), h • x = FreeGroup.lift g h x := fun _ _ => rfl
  refine lemma4 (I := C) (r := 0) (h := Fin.elim0) (fun x hx y hy => ?_) (fun e he => ?_) hy₀ ?_
  · obtain ⟨h, rfl⟩ := hY x hx
    obtain ⟨h', rfl⟩ := hY y hy
    exact ⟨h' * h⁻¹, by rw [← hact, ← hact, smul_smul, inv_mul_cancel_right]⟩
  · rw [hact, FreeGroup.lift_apply_of]
    exact hK e he
  · rw [Set.range_eq_empty, Subgroup.closure_empty]
    exact (le_antisymm bot_le fun h hh => hfree h hh)

variable (g Y) in
/-- The points of `Y` that words of length at most `k` reach from `x`. -/
noncomputable def orbitBall (k : ℕ) (x : X) : Finset X := Y.filter fun z => ∃ h : FreeGroup C, h.norm ≤ k ∧ FreeGroup.lift g h x = z

/-- The edges of `K` connect all of `Y`. -/
def Connects (g : C → Equiv.Perm X) (Y : Finset X) (K : Finset (X × C)) : Prop :=
  ∀ Y₁ ⊆ Y, Y₁.Nonempty → (∀ e ∈ K, e.1 ∈ Y₁ ↔ g e.2 e.1 ∈ Y₁) → Y₁ = Y

theorem le_card_orbitBall (hK : ∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) (hc : Connects g Y K) {x : X} (hx : x ∈ Y) (k : ℕ) :
    min (k + 1) Y.card ≤ (orbitBall g Y k x).card := by
  have hx0 : ∀ k, x ∈ orbitBall g Y k x := fun k => Finset.mem_filter.2 ⟨hx, 1, by simp, by rw [_root_.map_one]; rfl⟩
  induction k with
  | zero => exact (min_le_left _ _).trans (Finset.card_pos.2 ⟨x, hx0 0⟩)
  | succ k ih =>
    have hmono : orbitBall g Y k x ⊆ orbitBall g Y (k + 1) x := fun z hz => by
      obtain ⟨h1, h, h2, h3⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨h1, h, h2.trans (Nat.le_succ k), h3⟩
    by_cases hall : orbitBall g Y k x = Y
    · refine (min_le_right _ _).trans ?_
      conv_lhs => rw [← hall]
      exact Finset.card_le_card hmono
    · have h1 : ¬∀ e ∈ K, e.1 ∈ orbitBall g Y k x ↔ g e.2 e.1 ∈ orbitBall g Y k x := fun h =>
        hall (hc _ (Finset.filter_subset _ _) ⟨x, hx0 k⟩ h)
      push Not at h1
      have h2 : ∃ z ∈ orbitBall g Y (k + 1) x, z ∉ orbitBall g Y k x := by
        obtain ⟨e, he, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h1
        · obtain ⟨-, h, h5, h6⟩ := Finset.mem_filter.1 h3
          refine ⟨g e.2 e.1, Finset.mem_filter.2 ⟨(hK e he).2, FreeGroup.of e.2 * h, ?_, ?_⟩, h4⟩
          · refine (FreeGroup.norm_mul_le _ _).trans ?_
            rw [FreeGroup.norm_of]
            omega
          · rw [_root_.map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, h6]
        · obtain ⟨-, h, h5, h6⟩ := Finset.mem_filter.1 h4
          refine ⟨e.1, Finset.mem_filter.2 ⟨(hK e he).1, (FreeGroup.of e.2)⁻¹ * h, ?_, ?_⟩, h3⟩
          · refine (FreeGroup.norm_mul_le _ _).trans ?_
            rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of]
            omega
          · rw [_root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, h6, perm_inv_apply_self]
      obtain ⟨z, h3, h4⟩ := h2
      have h5 : (orbitBall g Y k x).card < (orbitBall g Y (k + 1) x).card :=
        Finset.card_lt_card ⟨hmono, fun h => h4 (h h3)⟩
      have h6 : min (k + 1 + 1) Y.card ≤ min (k + 1) Y.card + 1 := by omega
      omega

/-- Balls around exits cover every point only a few times. -/
theorem card_exits_le {E : Finset (X × B)} {L κ : ℕ} (hL : 1 ≤ L) (hK : ∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) (hc : Connects g Y K)
    (hE : ∀ e ∈ E, e.1 ∈ Y)
    (hκ : ∀ z ∈ Y, (E.filter fun e => z ∈ orbitBall g Y (L - 1) e.1).card ≤ κ) : E.card * min L Y.card ≤ κ * Y.card := by
  calc E.card * min L Y.card = ∑ _e ∈ E, min L Y.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ E, (Y.filter fun z => z ∈ orbitBall g Y (L - 1) e.1).card := Finset.sum_le_sum fun e he => by
        have h1 := le_card_orbitBall hK hc (hE e he) (L - 1)
        rw [Nat.sub_add_cancel hL] at h1
        refine h1.trans (Finset.card_le_card fun z hz => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hz⟩)
    _ = ∑ z ∈ Y, (E.filter fun e => z ∈ orbitBall g Y (L - 1) e.1).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (e : X × B) z => z ∈ orbitBall g Y (L - 1) e.1
    _ ≤ ∑ _z ∈ Y, κ := Finset.sum_le_sum hκ
    _ = κ * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Tree

section Count

variable {E₁ E₂ : Finset (X × B)} {L : ℕ}

/-- The conditions on the exits. Within distance `L` of a point there is at most one exit of the first kind and there are at most two
of the second kind, and only one kind occurs in each orbit. -/
structure FewExits (g : C → Equiv.Perm X) (E₁ E₂ : Finset (X × B)) (L : ℕ) : Prop where
  one : ∀ z h h' b b', FreeGroup.norm h < L → FreeGroup.norm h' < L → (FreeGroup.lift g h z, b) ∈ E₁ →
    (FreeGroup.lift g h' z, b') ∈ E₁ → h = h' ∧ b = b'
  two : ∀ z (h : Fin 3 → FreeGroup C) (b : Fin 3 → B), (∀ i, (h i).norm < L ∧ (FreeGroup.lift g (h i) z, b i) ∈ E₂) →
    ¬Function.Injective fun i => (h i, b i)
  mix : ∀ z h b b', (z, b) ∈ E₁ → (FreeGroup.lift g h z, b') ∉ E₂

theorem FewExits.mono {E₁' E₂' : Finset (X × B)} (h : FewExits g E₁ E₂ L) (h1 : E₁' ⊆ E₁) (h2 : E₂' ⊆ E₂) : FewExits g E₁' E₂' L where
  one z u u' b b' hu hu' h3 h4 := h.one z u u' b b' hu hu' (h1 h3) (h1 h4)
  two z u b h3 := h.two z u b fun i => ⟨(h3 i).1, h2 (h3 i).2⟩
  mix z u b b' h3 h4 := h.mix z u b b' (h1 h3) (h2 h4)

theorem count_connected {Y : Finset X} {K : Finset (X × C)} (hL : 1 ≤ L) (hY : Y.Nonempty) (hc : Connects g Y K)
    (hK : ∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) (hfree : ∀ x ∈ Y, ∀ h, FreeGroup.lift g h x = x → h = 1)
    (hE₁ : ∀ e ∈ E₁, e.1 ∈ Y) (hE₂ : ∀ e ∈ E₂, e.1 ∈ Y) (hE : FewExits g E₁ E₂ L) :
    L * (2 * K.card + 2 * E₁.card + E₂.card) ≤ 2 * (L + 1) * Y.card := by
  have hreach : ∀ x ∈ Y, ∀ y ∈ Y, ∃ h, FreeGroup.lift g h x = y := by
    intro x hx y hy
    have h1 : orbitBall g Y Y.card x = Y := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      ((by omega : Y.card ≤ min (Y.card + 1) Y.card).trans (le_card_orbitBall hK hc hx _))
    rw [← h1] at hy
    obtain ⟨-, h, -, h2⟩ := Finset.mem_filter.1 hy
    exact ⟨h, h2⟩
  obtain ⟨y₀, hy₀⟩ := hY
  have h1 := card_edges_lt hy₀ (hreach y₀ hy₀) (hfree y₀ hy₀) hK
  -- an exit near `z` comes from `z` by a short word
  have hback : ∀ {z x : X}, z ∈ orbitBall g Y (L - 1) x → ∃ h : FreeGroup C, h.norm < L ∧ FreeGroup.lift g h z = x := by
    intro z x hz
    obtain ⟨-, h, h2, h3⟩ := Finset.mem_filter.1 hz
    refine ⟨h⁻¹, by rw [FreeGroup.norm_inv_eq]; omega, ?_⟩
    rw [← h3, _root_.map_inv, perm_inv_apply_self]
  have h2 : E₁.card * min L Y.card ≤ 1 * Y.card := by
    refine card_exits_le hL hK hc hE₁ fun z hz => Finset.card_le_one.2 fun e he e' he' => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 he'
    obtain ⟨h, h7, h8⟩ := hback h4
    obtain ⟨h', h9, h10⟩ := hback h6
    obtain ⟨rfl, h11⟩ := hE.one z h h' e.2 e'.2 h7 h9 (by rw [h8]; exact h3) (by rw [h10]; exact h5)
    exact Prod.ext (h8.symm.trans h10) h11
  have h3 : E₂.card * min L Y.card ≤ 2 * Y.card := by
    refine card_exits_le hL hK hc hE₂ fun z hz => ?_
    by_contra hcon
    obtain ⟨e₀, e₁, e₂, h0, h1, h2, h01, h02, h12⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    have key : ∀ i : Fin 3, ![e₀, e₁, e₂] i ∈ E₂.filter fun e => z ∈ orbitBall g Y (L - 1) e.1 := by
      intro i
      fin_cases i
      exacts [h0, h1, h2]
    choose h hn hz' using fun i => hback (Finset.mem_filter.1 (key i)).2
    refine hE.two z h (fun i => (![e₀, e₁, e₂] i).2) (fun i => ⟨hn i, by rw [hz' i]; exact (Finset.mem_filter.1 (key i)).1⟩) ?_
    have hinj : Function.Injective ![e₀, e₁, e₂] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    intro i j hij
    obtain ⟨h4, h5⟩ := Prod.mk.inj hij
    refine hinj (Prod.ext ?_ h5)
    rw [← hz' i, ← hz' j, h4]
  -- only one kind of exits occurs
  have h4 : E₁ = ∅ ∨ E₂ = ∅ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨e, he⟩, e', he'⟩ := hcon
    obtain ⟨h, h5⟩ := hreach _ (hE₁ e he) _ (hE₂ e' he')
    exact hE.mix e.1 h e.2 e'.2 he (by rw [h5]; exact he')
  have h5 : (2 * E₁.card + E₂.card) * min L Y.card ≤ 2 * Y.card := by
    rcases h4 with rfl | rfl
    · simpa using h3
    · rw [Finset.card_empty, add_zero, mul_assoc]
      omega
  have hpos := Finset.card_pos.2 ⟨y₀, hy₀⟩
  set u := 2 * E₁.card + E₂.card with hu
  have h6 : L * (2 * K.card + 2 * E₁.card + E₂.card) = L * (2 * K.card) + L * u := by rw [hu]; ring
  rw [h6]
  have h7 : L * (2 * K.card) + 2 * L ≤ 2 * L * Y.card := by nlinarith
  rcases le_total L Y.card with h8 | h8
  · rw [min_eq_left h8] at h5
    nlinarith
  · rw [min_eq_right h8] at h5
    have h9 : u ≤ 2 := Nat.le_of_mul_le_mul_right h5 hpos
    nlinarith

/-- **The count.** -/
theorem count_edges (hL : 1 ≤ L) : ∀ (n : ℕ) (Y : Finset X) (K : Finset (X × C)) (E₁ E₂ : Finset (X × B)), Y.card ≤ n →
    (∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) → (∀ x ∈ Y, ∀ h, FreeGroup.lift g h x = x → h = 1) → (∀ e ∈ E₁, e.1 ∈ Y) →
    (∀ e ∈ E₂, e.1 ∈ Y) → FewExits g E₁ E₂ L → L * (2 * K.card + 2 * E₁.card + E₂.card) ≤ 2 * (L + 1) * Y.card := by
  intro n
  induction n with
  | zero =>
    intro Y K E₁ E₂ hn hK _ hE₁ hE₂ _
    have hY : Y = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    subst hY
    have h1 : K = ∅ := Finset.eq_empty_of_forall_notMem fun e he => Finset.notMem_empty _ (hK e he).1
    have h2 : E₁ = ∅ := Finset.eq_empty_of_forall_notMem fun e he => Finset.notMem_empty _ (hE₁ e he)
    have h3 : E₂ = ∅ := Finset.eq_empty_of_forall_notMem fun e he => Finset.notMem_empty _ (hE₂ e he)
    simp [h1, h2, h3]
  | succ n ih =>
    intro Y K E₁ E₂ hn hK hfree hE₁ hE₂ hE
    rcases Y.eq_empty_or_nonempty with hY | hY
    · exact ih Y K E₁ E₂ (by simp [hY]) hK hfree hE₁ hE₂ hE
    by_cases hc : Connects g Y K
    · exact count_connected hL hY hc hK hfree hE₁ hE₂ hE
    rw [Connects] at hc
    push Not at hc
    obtain ⟨Y₁, h1, h2, h3, h4⟩ := hc
    have h5 : Y₁.card < Y.card := Finset.card_lt_card (h1.ssubset_of_ne h4)
    have h6 : (Y \ Y₁).card + Y₁.card = Y.card := Finset.card_sdiff_add_card_eq_card h1
    have h7 := Finset.card_pos.2 h2
    have a1 := ih Y₁ (K.filter fun e => e.1 ∈ Y₁) (E₁.filter fun e => e.1 ∈ Y₁) (E₂.filter fun e => e.1 ∈ Y₁) (by omega)
      (fun e he => by
        obtain ⟨h8, h9⟩ := Finset.mem_filter.1 he
        exact ⟨h9, (h3 e h8).1 h9⟩)
      (fun x hx => hfree x (h1 hx)) (fun e he => (Finset.mem_filter.1 he).2) (fun e he => (Finset.mem_filter.1 he).2)
      (hE.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have a2 := ih (Y \ Y₁) (K.filter fun e => e.1 ∉ Y₁) (E₁.filter fun e => e.1 ∉ Y₁) (E₂.filter fun e => e.1 ∉ Y₁) (by omega)
      (fun e he => by
        obtain ⟨h8, h9⟩ := Finset.mem_filter.1 he
        exact ⟨Finset.mem_sdiff.2 ⟨(hK e h8).1, h9⟩, Finset.mem_sdiff.2 ⟨(hK e h8).2, fun h10 => h9 ((h3 e h8).2 h10)⟩⟩)
      (fun x hx => hfree x (Finset.mem_sdiff.1 hx).1)
      (fun e he => Finset.mem_sdiff.2 ⟨hE₁ e (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩)
      (fun e he => Finset.mem_sdiff.2 ⟨hE₂ e (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩)
      (hE.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have b1 := Finset.card_filter_add_card_filter_not (s := K) fun e => e.1 ∈ Y₁
    have b2 := Finset.card_filter_add_card_filter_not (s := E₁) fun e => e.1 ∈ Y₁
    have b3 := Finset.card_filter_add_card_filter_not (s := E₂) fun e => e.1 ∈ Y₁
    rw [← b1, ← b2, ← b3, ← h6]
    nlinarith

end Count

end Paper4
