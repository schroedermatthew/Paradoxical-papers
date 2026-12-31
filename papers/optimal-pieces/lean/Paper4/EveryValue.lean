import Paper4.Recurrence
import Paper4.InfiniteOrbits
import Paper4.Theorem19

/-!
# Paper 4: every covering number occurs (Section 14.3, Theorem 19 (d))

Let `N` be the free group with the basis `h j`, `j ∈ ℤ/k`. If `N` acts on `Q`, the free group on the two letters
`g` and `h` acts on `ℤ/k × Q`. The letter `g` moves the layer `i` to the layer `i + 1`, and `h` acts on the layer
`i` as the generator `h (-i)`.
-/

namespace Paper4

open Topology Filter MulAction
open scoped Pointwise

/-! ### Layers -/

section Layers

/-- The space `ℤ/k × Q`. -/
@[ext] structure Layers (k : ℕ) (Q : Type*) where
  /-- the layer -/
  layer : ZMod k
  /-- the point of `Q` -/
  pt : Q

variable {k : ℕ} {Q : Type*}

instance [NeZero k] [Countable Q] : Countable (Layers k Q) :=
  Function.Injective.countable (f := fun p : Layers k Q => (p.layer, p.pt)) fun _ _ h =>
    Layers.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable [MulAction (FreeGroup (ZMod k)) Q]

/-- The letter `g` moves to the next layer. -/
def shiftPerm (k : ℕ) (Q : Type*) : Equiv.Perm (Layers k Q) where
  toFun p := ⟨p.layer + 1, p.pt⟩
  invFun p := ⟨p.layer - 1, p.pt⟩
  left_inv _ := Layers.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Layers.ext (sub_add_cancel _ _) rfl

/-- The letter `h` acts on the layer `i` as the generator `h (-i)`. -/
def layerPerm (k : ℕ) (Q : Type*) [MulAction (FreeGroup (ZMod k)) Q] : Equiv.Perm (Layers k Q) where
  toFun p := ⟨p.layer, FreeGroup.of (-p.layer) • p.pt⟩
  invFun p := ⟨p.layer, (FreeGroup.of (-p.layer))⁻¹ • p.pt⟩
  left_inv _ := Layers.ext rfl (inv_smul_smul _ _)
  right_inv _ := Layers.ext rfl (smul_inv_smul _ _)

/-- **The action of the free group on `g` and `h`**, where `g` is the generator `true` and `h` is `false`. -/
instance : MulAction (FreeGroup Bool) (Layers k Q) :=
  MulAction.compHom (Layers k Q)
    (FreeGroup.lift fun b : Bool => cond b (shiftPerm k Q) (layerPerm k Q) : FreeGroup Bool →* Equiv.Perm (Layers k Q))

theorem g_smul (p : Layers k Q) : FreeGroup.of true • p = ⟨p.layer + 1, p.pt⟩ := by
  change (FreeGroup.lift (fun b : Bool => cond b (shiftPerm k Q) (layerPerm k Q)) (FreeGroup.of true)) p = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem h_smul (p : Layers k Q) : FreeGroup.of false • p = ⟨p.layer, FreeGroup.of (-p.layer) • p.pt⟩ := by
  change (FreeGroup.lift (fun b : Bool => cond b (shiftPerm k Q) (layerPerm k Q)) (FreeGroup.of false)) p = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem g_pow_smul (n : ℕ) (p : Layers k Q) : FreeGroup.of true ^ n • p = ⟨p.layer + n, p.pt⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, g_smul]
    ext
    · push_cast
      ring
    · rfl

theorem h_pow_smul (n : ℕ) (p : Layers k Q) :
    FreeGroup.of false ^ n • p = ⟨p.layer, FreeGroup.of (-p.layer) ^ n • p.pt⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, h_smul]
    exact Layers.ext rfl (by rw [pow_succ', mul_smul])

/-- **How an element acts on the layers.** It changes the number of the layer by a constant, and it takes each layer to the next one by an
element of `N` that depends only on the layer and not on the `N`-set. For `h` acts on every layer by a generator from the left. -/
theorem exists_cocycle (w : FreeGroup Bool) : ∃ (c : ZMod k) (ν : ZMod k → FreeGroup (ZMod k)),
    ∀ {Q : Type} [MulAction (FreeGroup (ZMod k)) Q] (p : Layers k Q), w • p = ⟨p.layer + c, ν p.layer • p.pt⟩ := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0, fun _ => 1, fun p => ?_⟩
    rw [one_smul]
    exact Layers.ext (add_zero _).symm (one_smul _ _).symm
  | of b =>
    cases b
    · exact ⟨0, fun i => FreeGroup.of (-i), fun p => by rw [h_smul, add_zero]⟩
    · exact ⟨1, fun _ => 1, fun p => by rw [g_smul, one_smul]⟩
  | inv_of b ih =>
    obtain ⟨c, ν, h⟩ := ih
    refine ⟨-c, fun i => (ν (i - c))⁻¹, fun p => ?_⟩
    rw [inv_smul_eq_iff, h]
    refine Layers.ext ?_ ?_
    · change p.layer = p.layer + -c + c
      ring
    · change p.pt = ν (p.layer + -c) • (ν (p.layer - c))⁻¹ • p.pt
      rw [← sub_eq_add_neg, smul_inv_smul]
  | mul w w' h h' =>
    obtain ⟨c, ν, h⟩ := h
    obtain ⟨c', ν', h'⟩ := h'
    refine ⟨c' + c, fun i => ν (i + c') * ν' i, fun p => ?_⟩
    rw [mul_smul, h', h]
    exact Layers.ext (add_assoc _ _ _) (mul_smul _ _ _).symm

/-- The `k`-th power of an element maps each layer to itself, again by an element of `N` that does not depend on the `N`-set. -/
theorem exists_pow_layer (w : FreeGroup Bool) : ∃ ν : ZMod k → FreeGroup (ZMod k),
    ∀ {Q : Type} [MulAction (FreeGroup (ZMod k)) Q] (p : Layers k Q), w ^ k • p = ⟨p.layer, ν p.layer • p.pt⟩ := by
  obtain ⟨c, ν, h⟩ := exists_cocycle (k := k) w
  have key : ∀ n : ℕ, ∃ ν' : ZMod k → FreeGroup (ZMod k), ∀ {Q : Type} [MulAction (FreeGroup (ZMod k)) Q] (p : Layers k Q),
      w ^ n • p = ⟨p.layer + n * c, ν' p.layer • p.pt⟩ := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => 1, fun p => ?_⟩
      rw [pow_zero, one_smul]
      exact Layers.ext (by simp) (one_smul _ _).symm
    | succ n ih =>
      obtain ⟨ν', h'⟩ := ih
      refine ⟨fun i => ν (i + n * c) * ν' i, fun p => ?_⟩
      rw [pow_succ', mul_smul, h', h]
      refine Layers.ext ?_ (mul_smul _ _ _).symm
      change p.layer + n * c + c = p.layer + (n + 1 : ℕ) * c
      push_cast
      ring
  obtain ⟨ν', h'⟩ := key k
  refine ⟨ν', fun p => ?_⟩
  rw [h', ZMod.natCast_self, zero_mul, add_zero]

end Layers

/-! ### The space for the number `k` -/

section Space

variable (k : ℕ)

/-- **The subgroups `H` of `N`** that can be generated by at most `k - 1` elements. -/
def SmallSubgroup : Type :=
  {H : Subgroup (FreeGroup (ZMod k)) // ∃ t : Fin (k - 1) → FreeGroup (ZMod k), H = Subgroup.closure (Set.range t)}

/-- There are only countably many of them. -/
instance [NeZero k] : Countable (SmallSubgroup k) :=
  Function.Surjective.countable (f := fun t : Fin (k - 1) → FreeGroup (ZMod k) =>
    (⟨Subgroup.closure (Set.range t), t, rfl⟩ : SmallSubgroup k)) (by
      rintro ⟨_, t, rfl⟩
      exact ⟨t, rfl⟩)

/-- **The discrete set** `Y`: the layers over the cosets of all these subgroups. -/
structure CosetSpace where
  /-- the subgroup -/
  grp : SmallSubgroup k
  /-- the layer and the coset -/
  pt : Layers k (FreeGroup (ZMod k) ⧸ grp.1)

instance : MulAction (FreeGroup Bool) (CosetSpace k) where
  smul w y := ⟨y.grp, w • y.pt⟩
  one_smul y := congrArg (CosetSpace.mk y.grp) (one_smul _ y.pt)
  mul_smul w w' y := congrArg (CosetSpace.mk y.grp) (mul_smul w w' y.pt)

instance : TopologicalSpace (CosetSpace k) := ⊥
instance : DiscreteTopology (CosetSpace k) := ⟨rfl⟩
instance : ContinuousConstSMul (FreeGroup Bool) (CosetSpace k) := ⟨fun _ => continuous_of_discreteTopology⟩

instance [NeZero k] : Countable (CosetSpace k) := by
  haveI : ∀ H : SmallSubgroup k, Countable (FreeGroup (ZMod k) ⧸ H.1) := fun H =>
    (QuotientGroup.mk_surjective (s := H.1)).countable
  exact Function.Surjective.countable
    (f := fun s : Σ H : SmallSubgroup k, Layers k (FreeGroup (ZMod k) ⧸ H.1) => (⟨s.1, s.2⟩ : CosetSpace k))
    fun y => ⟨⟨y.grp, y.pt⟩, rfl⟩

theorem smul_coset (w : FreeGroup Bool) (H : SmallSubgroup k) (p : Layers k (FreeGroup (ZMod k) ⧸ H.1)) :
    w • (⟨H, p⟩ : CosetSpace k) = ⟨H, w • p⟩ := rfl

/-- **The space `X`** for the number `k`: the product of the discrete set `Y` with the free group in the topology
of a product of finite groups. -/
abbrev ValueSpace : Type := CosetSpace k × Residual

/-- The free group acts freely, because it does so on the second factor. -/
theorem isFreeAction_valueSpace : Paper1.IsFreeAction (FreeGroup Bool) (ValueSpace k) := fun w x h =>
  Residual.isFreeAction w x.2 (congrArg Prod.snd h)

/-! ### At least `k` translates are needed -/

/-- For finitely many elements `w j`, fewer than `k`, some point is fixed by all the powers `w j ^ k`. These powers act on the layer `0` by
elements of `N`. Let `H` be the subgroup that these elements generate, and take the coset `H` in the layer `0`. -/
theorem exists_fixed_coset {n : ℕ} (hn : n < k) (w : Fin n → FreeGroup Bool) :
    ∃ y : CosetSpace k, ∀ j, w j ^ k • y = y := by
  choose ν hν using fun j => exists_pow_layer (k := k) (w j)
  let t : Fin (k - 1) → FreeGroup (ZMod k) := fun i => if h : (i : ℕ) < n then ν ⟨i, h⟩ 0 else 1
  let H : SmallSubgroup k := ⟨Subgroup.closure (Set.range t), t, rfl⟩
  have ht : ∀ j, ν j 0 ∈ H.1 := fun j => Subgroup.subset_closure ⟨⟨j, by omega⟩, dif_pos j.2⟩
  refine ⟨⟨H, ⟨0, QuotientGroup.mk 1⟩⟩, fun j => ?_⟩
  rw [smul_coset, hν]
  congr 1
  refine Layers.ext rfl ?_
  change (QuotientGroup.mk (ν j 0 * 1) : FreeGroup (ZMod k) ⧸ H.1) = QuotientGroup.mk 1
  rw [QuotientGroup.eq, mul_one, mul_one]
  exact Subgroup.inv_mem _ (ht j)

theorem le_of_coveredBy [NeZero k] {n : ℕ} (h : CoveredBy (FreeGroup Bool) (ValueSpace k) n) : k ≤ n := by
  by_contra hlt
  obtain ⟨γ, W, u, hW, hu⟩ := h
  obtain ⟨y, hy⟩ := exists_fixed_coset k (not_le.1 hlt) fun j => u j * γ * (u j)⁻¹
  -- the point `(y, 1)` returns under all the conjugates
  let x : ValueSpace k := (y, (1 : FreeGroup Bool))
  obtain ⟨j, hj⟩ := hu x
  refine (hW.smul (u j)).notMem (x := x) ?_ hj
  have h1 : Tendsto (fun i : ℕ => (u j * γ * (u j)⁻¹) ^ i.factorial • x) atTop (𝓝 x) := by
    refine Tendsto.prodMk_nhds ?_ (Residual.tendsto_factorial _ _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with i hi
    obtain ⟨d, hd⟩ := Nat.dvd_factorial (NeZero.pos k) hi
    have h2 : ∀ d : ℕ, ((u j * γ * (u j)⁻¹) ^ k) ^ d • y = y := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ, mul_smul, hy j, ih]
    change y = (u j * γ * (u j)⁻¹) ^ i.factorial • y
    rw [hd, pow_mul, h2]
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun i => ⟨i.factorial - 1, ?_⟩)
  change (u j * γ * (u j)⁻¹) ^ (i.factorial - 1 + 1) • x = _
  rw [Nat.sub_add_cancel i.factorial_pos]

/-! ### `k` translates are enough -/

/-- The statement (100) for the cosets of `H`. -/
theorem exists_coset_choice (hk : 2 ≤ k) [NeZero k] (H : SmallSubgroup k) :
    ∃ ι : FreeGroup (ZMod k) ⧸ H.1 → ZMod k, (∀ q, InfiniteOrbit (genPerm (ι q)) q) ∧
      ∀ q q', ι q = ι q' → (genPerm (Y := FreeGroup (ZMod k) ⧸ H.1) (ι q)).SameCycle q q' → q = q' := by
  obtain ⟨_, t, rfl⟩ := H
  have hcard : Fintype.card (ZMod k) = k := ZMod.card k
  refine exists_orbit_choice (I := ZMod k) (by rw [hcard]; exact hk) ?_ (fun x y => MulAction.exists_smul_eq _ x y)
  rw [hcard]
  intro x₀
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x₀
  refine ⟨fun j => c * t j * c⁻¹, fun g hg => ?_, fun j => ?_⟩
  · -- the stabilizer is a conjugate of the group generated by `t`
    rw [mem_stabilizer_iff] at hg
    change (QuotientGroup.mk (g * c) : FreeGroup (ZMod k) ⧸ Subgroup.closure (Set.range t)) = QuotientGroup.mk c at hg
    rw [QuotientGroup.eq, ← Subgroup.inv_mem_iff] at hg
    have h1 : (g * c)⁻¹⁻¹ = g * c := inv_inv _
    have h2 : ((g * c)⁻¹ * c)⁻¹ = c⁻¹ * g * c := by group
    rw [h2] at hg
    have h3 : g = MulAut.conj c (c⁻¹ * g * c) := by
      rw [MulAut.conj_apply]
      group
    have h4 : Set.range (fun j => c * t j * c⁻¹) = (MulAut.conj c).toMonoidHom '' Set.range t := by
      rw [← Set.range_comp]
      rfl
    rw [h4, ← MonoidHom.map_closure, h3]
    exact ⟨_, hg, rfl⟩
  · change (QuotientGroup.mk (c * t j * c⁻¹ * c) : FreeGroup (ZMod k) ⧸ Subgroup.closure (Set.range t)) = QuotientGroup.mk c
    rw [QuotientGroup.eq]
    have h1 : (c * t j * c⁻¹ * c)⁻¹ * c = (t j)⁻¹ := by group
    rw [h1]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨j, rfl⟩)

theorem coveredBy_cosetSpace (hk : 2 ≤ k) [NeZero k] : ∃ W : Set (CosetSpace k),
    IsGap (FreeGroup.of false : FreeGroup Bool) W ∧ ∀ y, ∃ i : Fin k, y ∈ FreeGroup.of true ^ (i : ℕ) • W := by
  choose ι hinf huniq using fun t => exists_coset_choice k hk t
  -- one point of the layer `-ι q` for each coset `q`
  let W : Set (CosetSpace k) := {y | y.pt.layer = -ι y.grp y.pt.pt}
  let U : Set (CosetSpace k) := {y | ∃ j : ℕ, 0 < j ∧ (FreeGroup.of false : FreeGroup Bool) ^ j • y ∈ W}
  have hgen : ∀ (t : SmallSubgroup k) (i : ZMod k) (n : ℕ)
      (q : FreeGroup (ZMod k) ⧸ t.1), FreeGroup.of i ^ n • q = (genPerm i ^ n) q := by
    intro t i n q
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, ih]; rfl
  have hU : ∀ y, y ∈ (FreeGroup.of false : FreeGroup Bool) • U ↔ y ∈ U ∨ y ∈ W := by
    intro y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨j, hj, h1⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, mul_smul, smul_inv_smul] at h1
      rcases Nat.eq_zero_or_pos j with rfl | h2
      · rw [pow_zero, one_smul] at h1
        exact Or.inr h1
      · exact Or.inl ⟨j, h2, h1⟩
    · rintro (⟨j, hj, h1⟩ | h1)
      · refine ⟨j + 1, by omega, ?_⟩
        rwa [pow_succ, mul_smul, smul_inv_smul]
      · refine ⟨1, one_pos, ?_⟩
        rwa [pow_one, smul_inv_smul]
  -- an orbit of `h` contains at most one point of `W`, and none if it is finite
  have hWU : ∀ y, y ∈ W → y ∉ U := by
    rintro ⟨t, p⟩ h1 ⟨j, hj, h2⟩
    rw [smul_coset, h_pow_smul] at h2
    change p.layer = -ι t p.pt at h1
    change p.layer = -ι t (FreeGroup.of (-p.layer) ^ j • p.pt) at h2
    have h3 : -p.layer = ι t p.pt := by rw [h1, neg_neg]
    rw [h3, hgen] at h2
    have h4 : ι t p.pt = ι t ((genPerm (ι t p.pt) ^ j) p.pt) := by
      rw [h1] at h2
      exact neg_injective h2
    have h5 := huniq t _ _ h4 ⟨j, by rw [zpow_natCast]⟩
    exact hinf t p.pt j hj h5.symm
  refine ⟨W, ⟨U, isClopen_discrete U, fun y hy => (hU y).2 (Or.inl hy), ?_⟩, ?_⟩
  · ext y
    rw [Set.mem_diff, hU]
    exact ⟨fun h => ⟨Or.inr h, hWU y h⟩, fun h => h.1.resolve_left h.2⟩
  · rintro ⟨t, p⟩
    refine ⟨⟨(p.layer + ι t p.pt).val, ZMod.val_lt _⟩, ?_⟩
    rw [Set.mem_smul_set]
    refine ⟨⟨t, ⟨-ι t p.pt, p.pt⟩⟩, rfl, ?_⟩
    rw [smul_coset, g_pow_smul]
    congr 1
    refine Layers.ext ?_ rfl
    change -ι t p.pt + (((p.layer + ι t p.pt).val : ℕ) : ZMod k) = p.layer
    rw [ZMod.natCast_zmod_val]
    ring

theorem coveredBy_valueSpace (hk : 2 ≤ k) [NeZero k] : CoveredBy (FreeGroup Bool) (ValueSpace k) k := by
  obtain ⟨W, ⟨U, _, hU, rfl⟩, hcov⟩ := coveredBy_cosetSpace k hk
  have h1 : ∀ (w : FreeGroup Bool) (A : Set (CosetSpace k)),
      w • (Prod.fst ⁻¹' A : Set (ValueSpace k)) = Prod.fst ⁻¹' (w • A) := by
    intro w A
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  refine ⟨FreeGroup.of false, Prod.fst ⁻¹' (FreeGroup.of false • U \ U), fun i => FreeGroup.of true ^ (i : ℕ),
    ⟨Prod.fst ⁻¹' U, (isClopen_discrete U).preimage continuous_fst, ?_, ?_⟩, fun x => ?_⟩
  · rw [h1]
    exact Set.preimage_mono hU
  · rw [h1]
    rfl
  · obtain ⟨i, hi⟩ := hcov x.1
    refine ⟨i, ?_⟩
    rw [h1]
    exact hi

/-- **The value `k`** (Section 14.3): on the space `X` exactly `k` translates of a gap are needed. -/
theorem gapNumber_valueSpace (hk : 2 ≤ k) : gapNumber (FreeGroup Bool) (ValueSpace k) = k := by
  haveI : NeZero k := ⟨by omega⟩
  exact le_antisymm (gapNumber_le (coveredBy_valueSpace k hk))
    (le_iInf₂ fun n hn => by exact_mod_cast le_of_coveredBy k hn)

end Space

/-- **Theorem 19 (d).** Every value `c = 2, 3, 4, …, ∞` occurs for a free action of the free group of rank two by
homeomorphisms on a countable metrizable space. -/
theorem theorem19_d (c : ℕ∞) (hc : 2 ≤ c) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup Bool) X),
      Countable X ∧ Nonempty X ∧ TopologicalSpace.MetrizableSpace X ∧ ContinuousConstSMul (FreeGroup Bool) X ∧
        Paper1.IsFreeAction (FreeGroup Bool) X ∧ gapNumber (FreeGroup Bool) X = c := by
  induction c using ENat.recTopCoe with
  | top =>
    exact ⟨Residual, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Residual.isFreeAction, Residual.gapNumber_eq_top⟩
  | coe k =>
    have hk : 2 ≤ k := by exact_mod_cast hc
    haveI : NeZero k := ⟨by omega⟩
    haveI : Nonempty (CosetSpace k) := ⟨⟨⟨_, fun _ => 1, rfl⟩, ⟨0, QuotientGroup.mk 1⟩⟩⟩
    exact ⟨ValueSpace k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      isFreeAction_valueSpace k, gapNumber_valueSpace k hk⟩

/-! ### All three cases occur -/

/-- A free action of the free group of rank two satisfies the assumption of Proposition 15. -/
theorem isFreeCyclic_of_isFreeAction {X : Type*} [MulAction (FreeGroup Bool) X]
    (h : Paper1.IsFreeAction (FreeGroup Bool) X) :
    IsFreeCyclic (fun t : Bool => cond t (FreeGroup.of true) (FreeGroup.of false) : Bool → FreeGroup Bool) X := by
  have h1 : FreeGroup.lift (fun t : Bool => cond t (FreeGroup.of true) (FreeGroup.of false) : Bool → FreeGroup Bool) =
      MonoidHom.id _ := by
    ext t
    cases t <;> simp
  refine ⟨by rw [h1]; exact Function.injective_id, fun x => ?_⟩
  have h2 : stabilizer (FreeGroup Bool) x = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun g hg => h g x hg
  rw [h2, bot_inf_eq]
  infer_instance

/-- The number of pieces that belongs to the covering number `c`: `2m`, `3m - 1` or `3m`. -/
def pieceCount (c : ℕ∞) (m : ℕ) : ℕ := if c = 2 then 2 * m else if c = 3 then 3 * m - 1 else 3 * m

/-- For a free action of the free group of rank two the least number of clopen pieces is determined by the
covering number. -/
theorem minPieces_of_isFreeAction {X : Type*} [TopologicalSpace X] [MulAction (FreeGroup Bool) X] [Countable X]
    [Nonempty X] [T2Space X] [RegularSpace X] [ContinuousConstSMul (FreeGroup Bool) X]
    (h : Paper1.IsFreeAction (FreeGroup Bool) X) {m : ℕ} (hm : 2 ≤ m) :
    minPieces (FreeGroup Bool) (Set.univ : Set X) IsClopen m = pieceCount (gapNumber (FreeGroup Bool) X) m := by
  unfold pieceCount
  split_ifs with h2 h3
  · exact theorem19_a h2 hm
  · exact theorem19_b h3 hm
  · refine theorem19_c (isFreeCyclic_of_isFreeAction h) ?_ hm
    -- a number that is at least two, not two and not three is at least four
    have h1 : 2 ≤ gapNumber (FreeGroup Bool) X := two_le_gapNumber
    revert h1 h2 h3
    induction gapNumber (FreeGroup Bool) X using ENat.recTopCoe with
    | top => exact fun _ _ _ => le_top
    | coe n =>
      intro h2 h3 h1
      have h4 : n ≠ 2 := by exact_mod_cast h2
      have h5 : n ≠ 3 := by exact_mod_cast h3
      have h6 : 2 ≤ n := by exact_mod_cast h1
      exact_mod_cast (by omega : 4 ≤ n)

/-- **Every covering number with its number of pieces** (after Theorem 19 and at the end of Section 14.4). For
`c = 2`, `c = 3` and `c = 4` this gives free actions that need `2m`, `3m - 1` and `3m` pieces. -/
theorem all_cases_occur (c : ℕ∞) (hc : 2 ≤ c) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup Bool) X),
      Countable X ∧ Nonempty X ∧ TopologicalSpace.MetrizableSpace X ∧ ContinuousConstSMul (FreeGroup Bool) X ∧
        Paper1.IsFreeAction (FreeGroup Bool) X ∧ gapNumber (FreeGroup Bool) X = c ∧
        ∀ m : ℕ, 2 ≤ m → minPieces (FreeGroup Bool) (Set.univ : Set X) IsClopen m = pieceCount c m := by
  obtain ⟨X, hT, hA, h1, h2, h3, h4, h5, h6⟩ := theorem19_d c hc
  refine ⟨X, hT, hA, h1, h2, h3, h4, h5, h6, fun m hm => ?_⟩
  rw [minPieces_of_isFreeAction h5 hm, h6]

end Paper4
