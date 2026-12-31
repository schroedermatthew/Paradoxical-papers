import Paper4.EdgeCount
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Paper 4: distinct infinite orbits (Section 14.4, statement (100))
-/

namespace Paper4

open MulAction

/-! ### The shortest intervals -/

section Exits

variable {Y : Type*} (σ : Equiv.Perm Y)

/-- The orbit of `y` under `σ` is infinite. -/
def InfiniteOrbit (y : Y) : Prop := ∀ d : ℕ, 0 < d → (σ ^ d) y ≠ y

/-- The points that lie between two points of `F` on an orbit of `σ`. If a finite orbit meets `F`, these are all points of this orbit. On
an infinite orbit they form the shortest interval that contains all its points in `F`. -/
def between (F : Finset Y) : Set Y := {x | ∃ y ∈ F, ∃ a b : ℕ, (σ ^ a) y = x ∧ (σ ^ b) x ∈ F}

variable {σ}

theorem InfiniteOrbit.pow_injective {y : Y} (h : InfiniteOrbit σ y) {m n : ℕ} (e : (σ ^ m) y = (σ ^ n) y) : m = n := by
  have key : ∀ m n : ℕ, m < n → (σ ^ m) y ≠ (σ ^ n) y := by
    intro m n hmn e
    obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
    rw [pow_add, Equiv.Perm.mul_apply] at e
    exact h (d + 1) d.succ_pos ((σ ^ m).injective e).symm
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd e (key m n h1)
  · exact h1
  · exact absurd e.symm (key n m h1)

/-- A point on an infinite orbit eventually leaves any finite set that contains it. -/
theorem InfiniteOrbit.exists_exit {y : Y} (h : InfiniteOrbit σ y) {J : Finset Y} (hy : y ∈ J) :
    ∃ n : ℕ, (σ ^ n) y ∈ J ∧ σ ((σ ^ n) y) ∉ J := by
  by_contra hn
  have hall : ∀ n : ℕ, (σ ^ n) y ∈ J := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact by_contra fun he => hn ⟨n, ih, he⟩
  let f : ℕ → ↥J := fun n => ⟨(σ ^ n) y, hall n⟩
  have inj : Function.Injective f := fun m n e => h.pow_injective (congrArg Subtype.val e)
  let : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

theorem finite_between (F : Finset Y) : (between σ F).Finite := by
  have key : ∀ y y' : Y, {x | ∃ a b : ℕ, (σ ^ a) y = x ∧ (σ ^ b) x = y'}.Finite := by
    intro y y'
    by_cases hy : InfiniteOrbit σ y
    · by_cases h : ∃ n : ℕ, (σ ^ n) y = y'
      · -- between `y` and `σ ^ n y` there are `n + 1` points
        obtain ⟨n, hn⟩ := h
        refine (Set.finite_range fun i : Fin (n + 1) => (σ ^ (i : ℕ)) y).subset ?_
        rintro x ⟨a, b, rfl, hb⟩
        have h1 : b + a = n := hy.pow_injective (by rw [pow_add, Equiv.Perm.mul_apply, hb, hn])
        exact ⟨⟨a, by omega⟩, rfl⟩
      · refine Set.finite_empty.subset ?_
        rintro x ⟨a, b, rfl, hb⟩
        exact h ⟨b + a, by rw [pow_add, Equiv.Perm.mul_apply, hb]⟩
    · -- a finite orbit
      unfold InfiniteOrbit at hy
      push Not at hy
      obtain ⟨d, hd, hdy⟩ := hy
      refine (Set.finite_range fun i : Fin d => (σ ^ (i : ℕ)) y).subset ?_
      rintro x ⟨a, -, rfl, -⟩
      refine ⟨⟨a % d, Nat.mod_lt _ hd⟩, ?_⟩
      change (σ ^ (a % d)) y = (σ ^ a) y
      conv_rhs => rw [← Nat.mod_add_div a d, pow_add, pow_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hdy]
  refine (F.finite_toSet.biUnion fun y _ => F.finite_toSet.biUnion fun y' _ => key y y').subset ?_
  rintro x ⟨y, hy, a, b, ha, hb⟩
  exact Set.mem_iUnion₂.2 ⟨y, hy, Set.mem_iUnion₂.2 ⟨_, hb, a, b, ha, rfl⟩⟩

theorem subset_between (F : Finset Y) : ↑F ⊆ between σ F := fun y hy => ⟨y, hy, 0, 0, rfl, hy⟩

/-- If an arrow `x → σ x` leaves the intervals, then `x` is a point of `F` with an infinite orbit. -/
theorem mem_of_exit {F : Finset Y} {x : Y} (hx : x ∈ between σ F) (hx' : σ x ∉ between σ F) : x ∈ F ∧ InfiniteOrbit σ x := by
  obtain ⟨y, hy, a, b, ha, hb⟩ := hx
  have hxF : x ∈ F := by
    rcases b with _ | b
    · exact hb
    · refine absurd ⟨y, hy, a + 1, b, ?_, ?_⟩ hx'
      · rw [pow_succ', Equiv.Perm.mul_apply, ha]
      · rwa [pow_succ, Equiv.Perm.mul_apply] at hb
  refine ⟨hxF, fun d hd h => hx' ⟨x, hxF, 1, d - 1, by rw [pow_one], ?_⟩⟩
  have h1 : (σ ^ (d - 1)) (σ x) = (σ ^ d) x := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ, Equiv.Perm.mul_apply]
  rw [h1, h]
  exact hxF

/-- Only one arrow of an orbit leaves the intervals. -/
theorem eq_of_exit {F : Finset Y} {x x' : Y} (hx : x ∈ between σ F) (hxe : σ x ∉ between σ F) (hx' : x' ∈ between σ F)
    (hxe' : σ x' ∉ between σ F) (h : σ.SameCycle x x') : x = x' := by
  -- otherwise the next point after one of them lies between the two
  have key : ∀ {x x' : Y}, x ∈ F → σ x ∉ between σ F → x' ∈ F → ∀ m : ℕ, (σ ^ (m + 1)) x ≠ x' := by
    intro x x' hx hxe hx' m h
    refine hxe ⟨x, hx, 1, m, by rw [pow_one], ?_⟩
    rw [pow_succ, Equiv.Perm.mul_apply] at h
    rwa [h]
  have h1 := (mem_of_exit hx hxe).1
  have h2 := (mem_of_exit hx' hxe').1
  obtain ⟨n, hn⟩ := h
  rcases lt_trichotomy n 0 with h3 | h3 | h3
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    refine absurd ?_ (key h2 hxe' h1 m)
    have e : ((m + 1 : ℕ) : ℤ) + -((m : ℤ) + 1) = 0 := by push_cast; ring
    rw [← hn, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, e, zpow_zero, Equiv.Perm.one_apply]
  · rw [h3, zpow_zero, Equiv.Perm.one_apply] at hn
    exact hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    refine absurd ?_ (key h1 hxe h2 m)
    rw [← hn, ← Nat.cast_succ, zpow_natCast]

/-- **Intervals.** Every finite set `F` lies in a finite set `I`, the union of the finite orbits that meet `F` and of one interval on every
infinite orbit that meets `F`. Every arrow `x → σ x` that leaves `I` belongs to an infinite orbit that meets `F`, and different leaving
arrows belong to different orbits. -/
theorem exists_intervals (F : Finset Y) : ∃ I : Finset Y, F ⊆ I ∧ ∀ x ∈ I, σ x ∉ I → (x ∈ F ∧ InfiniteOrbit σ x) ∧
    ∀ x' ∈ I, σ x' ∉ I → σ.SameCycle x x' → x = x' := by
  refine ⟨(finite_between (σ := σ) F).toFinset, fun y hy => (Set.Finite.mem_toFinset _).2 (subset_between F hy), fun x hx hxe => ?_⟩
  rw [Set.Finite.mem_toFinset] at hx hxe
  refine ⟨mem_of_exit hx hxe, fun x' hx' hxe' h => ?_⟩
  rw [Set.Finite.mem_toFinset] at hx' hxe'
  exact eq_of_exit hx hxe hx' hxe' h

end Exits

/-! ### The count -/

section Count

variable {I Y : Type*} [Fintype I] [MulAction (FreeGroup I) Y]

/-- The permutation of a generator. -/
def genPerm (i : I) : Equiv.Perm Y := MulAction.toPerm (FreeGroup.of i)

omit [Fintype I] in
theorem genPerm_apply (i : I) (y : Y) : genPerm i y = FreeGroup.of i • y := rfl

/-- The labeled infinite orbits that contain `y`, one for each label `i` for which the orbit of `y` under
`of i` is infinite. -/
noncomputable def orbitsAt (y : Y) : Finset (Σ i : I, Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i))) := by
  classical
  exact (Finset.univ.filter fun i : I => InfiniteOrbit (genPerm i) y).map
    ⟨fun i => ⟨i, Quotient.mk _ y⟩, fun i j h => congrArg Sigma.fst h⟩

theorem mem_orbitsAt {y : Y} {i : I} {q : Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i))} :
    (⟨i, q⟩ : Σ i : I, Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i))) ∈ orbitsAt y ↔
      InfiniteOrbit (genPerm i) y ∧ q = Quotient.mk _ y := by
  classical
  unfold orbitsAt
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, e⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact ⟨hj, (eq_of_heq e).symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨i, h1, rfl⟩

/-- **The count for (100).** Let a free group on `k ≥ 2` letters act transitively on `Y`, and let `k - 1` elements
generate the stabilizer of some point. Then at least `|F|` labeled infinite orbits meet a finite set `F`. -/
theorem card_le_card_orbits (hk : 2 ≤ Fintype.card I)
    (hstab : ∀ x₀ : Y, ∃ h : Fin (Fintype.card I - 1) → FreeGroup I,
      stabilizer (FreeGroup I) x₀ ≤ Subgroup.closure (Set.range h) ∧ ∀ j, h j • x₀ = x₀)
    (htrans : ∀ x y : Y, ∃ g : FreeGroup I, g • x = y) [DecidableEq Y]
    [DecidableEq (Σ i : I, Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i)))] (F : Finset Y) :
    F.card ≤ (F.biUnion (orbitsAt (I := I))).card := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  choose J hFJ hJ using fun i : I => exists_intervals (σ := genPerm (Y := Y) i) F
  -- the finite subgraph
  let V : Finset Y := Finset.univ.biUnion J
  let K : Finset (Y × I) := Finset.univ.biUnion fun i : I =>
    ((J i).filter fun x => genPerm i x ∈ J i).image fun x => (x, i)
  have hKm : ∀ e : Y × I, e ∈ K ↔ e.1 ∈ J e.2 ∧ genPerm e.2 e.1 ∈ J e.2 := by
    rintro ⟨x, i⟩
    simp only [K, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i', x', h, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨i, x, h, rfl, rfl⟩
  have hV : ∀ i, J i ⊆ V := fun i => Finset.subset_biUnion_of_mem J (Finset.mem_univ i)
  obtain ⟨h, hh, hfix⟩ := hstab x₀
  have h1 := card_edges_le_of_generators (Y := V) (K := K) (fun e he => by
    obtain ⟨h2, h3⟩ := (hKm e).1 he
    exact ⟨hV _ h2, hV _ h3⟩) (hV (Classical.choice (Fintype.card_pos_iff.1 (by omega))) (hFJ _ hx₀))
    (fun y _ => htrans x₀ y) h hh hfix
  -- the arrows that leave the intervals
  let ex : I → Finset Y := fun i => (J i).filter fun x => genPerm i x ∉ J i
  have h2 : K.card + ∑ i, (ex i).card = ∑ i, (J i).card := by
    have h3 : K.card = ∑ i, ((J i).filter fun x => genPerm i x ∈ J i).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ fun x y e => congrArg Prod.fst e
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        rintro _ ha hb
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨y, _, e⟩ := Finset.mem_image.1 hb
        exact hij (congrArg Prod.snd e).symm
    rw [h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.card_filter_add_card_filter_not _
  -- every point of `F` lies in all the sets `J i`
  have h3 : V.card + (Fintype.card I - 1) * F.card ≤ ∑ i, (J i).card := by
    have h4 : ∑ i, (J i).card = ∑ i, ((J i \ F).card + F.card) :=
      Finset.sum_congr rfl fun i _ => (Finset.card_sdiff_add_card_eq_card (hFJ i)).symm
    rw [h4, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h5 : V.card ≤ ∑ i, (J i \ F).card + F.card := by
      have h6 : V ⊆ (Finset.univ.biUnion fun i => J i \ F) ∪ F := by
        intro x hx
        obtain ⟨i, hi, h7⟩ := Finset.mem_biUnion.1 hx
        by_cases h8 : x ∈ F
        · exact Finset.mem_union_right _ h8
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_sdiff.2 ⟨h7, h8⟩⟩)
      exact (Finset.card_le_card h6).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_biUnion_le _))
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 := ⟨Fintype.card I - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, add_mul, one_mul]
    omega
  -- Each labeled infinite orbit meeting F contributes exactly one leaving arrow.
  have h4 : ∑ i, (ex i).card = (F.biUnion (orbitsAt (I := I))).card := by
    rw [← Finset.card_sigma]
    have hmem : ∀ q ∈ Finset.univ.sigma ex, q.2 ∈ J q.1 ∧ genPerm q.1 q.2 ∉ J q.1 := fun q hq =>
      Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2
    refine Finset.card_bij (fun q _ => ⟨q.1, Quotient.mk _ q.2⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨h5, h6⟩ := hmem q hq
      obtain ⟨⟨h7, h8⟩, -⟩ := hJ q.1 q.2 h5 h6
      exact Finset.mem_biUnion.2 ⟨q.2, h7, mem_orbitsAt.2 ⟨h8, rfl⟩⟩
    · rintro ⟨i, x⟩ hq ⟨i', x'⟩ hq' e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      obtain ⟨h5, h6⟩ := hmem _ hq
      obtain ⟨h7, h8⟩ := hmem _ hq'
      have h9 : x = x' := (hJ i x h5 h6).2 x' h7 h8 (Quotient.exact (eq_of_heq e))
      rw [h9]
    · rintro ⟨i, q⟩ hq
      obtain ⟨y, hy, hyq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨hinf, rfl⟩ := mem_orbitsAt.1 hyq
      obtain ⟨d, hx, hex⟩ := hinf.exists_exit (hFJ i hy)
      refine ⟨⟨i, (genPerm i ^ d) y⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨hx, hex⟩⟩, ?_⟩
      have hsame : (genPerm i).SameCycle y ((genPerm i ^ d) y) := ⟨(d : ℤ), by rw [zpow_natCast]⟩
      exact congrArg (Sigma.mk i) (Quotient.sound hsame).symm
  rw [h4] at h2
  -- conclusion
  have h5 : 1 ≤ F.card := Finset.card_pos.2 ⟨x₀, hx₀⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 := ⟨Fintype.card I - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at h1 h3
  have h6 : n * F.card + 1 ≤ (F.biUnion (orbitsAt (I := I))).card + n := by omega
  -- `(k - 1) |F| - (k - 2) = |F| + (k - 2) (|F| - 1) ≥ |F|`
  obtain ⟨f, hf⟩ : ∃ f, F.card = f + 1 := ⟨F.card - 1, by omega⟩
  rw [hf] at h6 ⊢
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  nlinarith [Nat.zero_le (n * f)]

/-- **(100)** One can choose for every `y` a label `ι y` such that the orbit of `y` under that generator is
infinite, and such that different points get different labeled orbits. -/
theorem exists_orbit_choice (hk : 2 ≤ Fintype.card I)
    (hstab : ∀ x₀ : Y, ∃ h : Fin (Fintype.card I - 1) → FreeGroup I,
      stabilizer (FreeGroup I) x₀ ≤ Subgroup.closure (Set.range h) ∧ ∀ j, h j • x₀ = x₀)
    (htrans : ∀ x y : Y, ∃ g : FreeGroup I, g • x = y) :
    ∃ ι : Y → I, (∀ y, InfiniteOrbit (genPerm (ι y)) y) ∧
      ∀ y y', ι y = ι y' → (genPerm (Y := Y) (ι y)).SameCycle y y' → y = y' := by
  classical
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (orbitsAt (I := I) (Y := Y))).1
    (card_le_card_orbits (I := I) (Y := Y) hk hstab htrans)
  have h1 : ∀ y, InfiniteOrbit (genPerm (f y).1) y ∧ (f y).2 = Quotient.mk _ y := fun y =>
    mem_orbitsAt.1 (hfm y)
  refine ⟨fun y => (f y).1, fun y => (h1 y).1, fun y y' h2 h3 => hf ?_⟩
  refine Sigma.ext h2 ?_
  have h4 : (⟨(f y).1, (f y).2⟩ : Σ i : I, Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i))) =
      ⟨(f y').1, (f y').2⟩ := by
    rw [(h1 y).2, (h1 y').2]
    have h5 : ∀ i i' : I, i = i' → (genPerm (Y := Y) i).SameCycle y y' →
        (⟨i, Quotient.mk _ y⟩ : Σ i : I, Quotient (Equiv.Perm.SameCycle.setoid (genPerm (Y := Y) i))) =
          ⟨i', Quotient.mk _ y'⟩ := by
      rintro i _ rfl h6
      exact congrArg (Sigma.mk i) (Quotient.sound h6)
    exact h5 _ _ h2 h3
  exact (Sigma.mk.inj_iff.1 h4).2

end Count

end Paper4
