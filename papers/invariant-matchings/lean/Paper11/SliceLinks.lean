import Paper11.JoinMinimal
import Paper11.Refine
import Paper11.Relative
import Paper11.StarBalance
import Paper11.StarTheta

/-!
# Paper 11: moving between the slices (Section 10.3)

One arm with a coefficient different from that of the first arm is enough. The words of a fixed length name the cells of a partition of the new coordinate. Two cells are linked when
the arm leads from every slice over the first cell to a slice over the second cell, and back. When the links connect all cells for arbitrarily large lengths, the components are dense.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges Word

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The number of an arm whose coefficient differs from that of the first arm. -/
def farIdx : Fin p.d := ⟨n, X.n_lt⟩

theorem farIdx_ne : X.farIdx ≠ 0 := fun h => X.hn.ne' (congrArg Fin.val h)

theorem coef_farIdx : (coef n X.farIdx : ℤ) ≠ coef n (0 : Fin p.d) := by
  have h1 : coef n X.farIdx = -(n : ℤ) := ite_eq_right (lt_irrefl n)
  have h2 : coef n (0 : Fin p.d) = (p.d : ℤ) - n := ite_eq_left X.hn
  rw [h1, h2]
  have h3 := p.three_le
  omega

/-- This arm, for the centers on side `0`. -/
def farArm : Later p := (false, ⟨X.farIdx, X.farIdx_ne⟩)

/-- The centers on side `0` over a set of slices. -/
def ctrOver (C : Set Cube) : Set X.V := X.cs false (univ ×ˢ C)

/-- The ends of the arm over a set of slices. -/
def endOver (C : Set Cube) : Set X.V := X.la false '' (X.arm false X.farIdx ∩ univ ×ˢ C)

theorem isClopen_ctrOver {C : Set Cube} (hC : IsClopen C) : IsClopen (X.ctrOver C) := X.isClopen_cs false (isClopen_univ.prod hC)
theorem isClopen_endOver {C : Set Cube} (hC : IsClopen C) : IsClopen (X.endOver C) :=
  (X.emb_la false).isClopen_image ((X.isClopen_arm _ _).inter (isClopen_univ.prod hC))

theorem mark_arm {C : Set Cube} (hC : IsClopen C) : X.mark (X.arm false 0 ∩ univ ×ˢ C) = (0, NewCoord.slabInd hC) := by
  classical
  refine Prod.ext (X.mark_fst _) (LocallyConstant.ext fun v => ?_)
  rw [X.mark_apply ((X.isClopen_arm _ _).inter (isClopen_univ.prod hC))]
  change _ = if v.2 ∈ C then 1 else 0
  by_cases h : v.2 ∈ C
  · rw [ite_eq_left h]; exact ite_eq_left ⟨X.flag_mem v, mem_univ _, h⟩
  · rw [ite_eq_right h]; exact ite_eq_right fun h' => h h'.2.2

theorem nonempty_F : Nonempty X.F := by
  by_contra h
  rw [not_nonempty_iff, isEmpty_coe_sort] at h
  have h1 := X.F_mass ∅ isClopen_empty (by rw [h])
  rw [Charge.empty] at h1
  exact absurd X.δ_pos (not_lt.2 h1)

/-- The second charge on the centers over a set of slices. -/
theorem theta_ctrOver (r : X.K) {C : Set Cube} (hC : IsClopen C) : (X.val r (X.ctrOver C)).2.2 =
    (bracket p.d : X.K) • X.N.θ C + (coef n (0 : Fin p.d) : X.K) • X.N.tInt C + r • NewCoord.slabInd hC := by
  have hcl : IsClopen (X.arm false 0 ∩ univ ×ˢ C) := (X.isClopen_arm _ _).inter (isClopen_univ.prod hC)
  rw [ctrOver, val_cs, show X.sideMul false r = r from rfl, X.cellVal_apply _ hcl, X.mark_arm hC]
  exact congrArg (· + r • NewCoord.slabInd hC) (X.theta_arm false 0 hC)

/-- The second charge on the ends of the arm over a set of slices. -/
theorem theta_endOver {C : Set Cube} (hC : IsClopen C) : (X.val 0 (X.endOver C)).2.2 =
    (bracket p.d : X.K) • X.N.θ C + (coef n X.farIdx : X.K) • X.N.tInt C := by
  have hcl : IsClopen (X.arm false X.farIdx ∩ univ ×ˢ C) := (X.isClopen_arm _ _).inter (isClopen_univ.prod hC)
  rw [endOver, X.val_la 0 false hcl]
  exact X.theta_arm false X.farIdx hC

/-- **No union of slices is closed under the arm**, by formula (7). -/
theorem no_closed_class {σ : X.V → X.V} (hσ : Carries (X.val (X.shift false X.farIdx)) (X.val 0) (X.src X.farArm) σ) {C : Set Cube} (hC : IsClopen C) (hne : C.Nonempty)
    (hprop : C ≠ univ) : σ ⁻¹' X.ctrOver C ≠ X.endOver C := fun h => by
  have := X.nonempty_F
  have h1 := hσ (X.ctrOver C) (image_subset_range _ _) (X.isClopen_ctrOver hC)
  rw [h] at h1
  have h2 := congrArg (fun v : X.Val => v.2.2) h1
  change (X.val 0 (X.endOver C)).2.2 = (X.val _ (X.ctrOver C)).2.2 at h2
  rw [X.theta_endOver hC, X.theta_ctrOver _ hC, add_assoc, add_right_inj] at h2
  have h4 : ((coef n X.farIdx - coef n (0 : Fin p.d) : ℤ) : X.K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 X.coef_farIdx)
  refine X.N.formula7 hC hne hprop (smul_right_injective _ h4 ?_)
  change ((coef n X.farIdx - coef n (0 : Fin p.d) : ℤ) : X.K) • X.N.tInt C = _
  rw [Int.cast_sub, sub_smul, h2, add_sub_cancel_left, ← Int.cast_sub]; rfl

/-! ### Links -/

/-- **Linked cells**: from every slice over `w` the arm leads to a slice over `w'`, and from every slice over `w'` it leads back to a slice over `w`. -/
def Links (σ : X.V → X.V) {m : ℕ} (w w' : Word m) : Prop :=
  (∀ ω ∈ cyl w, ∃ c : X.Ctr false, c.1.2 = ω ∧ X.ce false c ∈ σ ⁻¹' X.endOver (cyl w')) ∧
    ∀ ω ∈ cyl w', ∃ x : X.Cell, x.2 = ω ∧ X.la false x ∈ σ ⁻¹' X.ctrOver (cyl w)

/-- The links connect all cells of level `m`. -/
def Connects (σ : X.V → X.V) (m : ℕ) : Prop := ∀ w w' : Word m, Relation.EqvGen (X.Links σ) w w'

/-- The links are locally constant functions of the map. -/
theorem links_lc (m : ℕ) : IsLocallyConstant fun σ : C(X.V, X.V) => fun w w' : Word m => X.Links σ w w' := by
  have h1 : RelLC univ fun σ : C(X.V, X.V) => fun w : Word m => σ ⁻¹' X.endOver (cyl w) :=
    RelLC.pi fun w => RelLC.univ_iff.2 (locallyConstant_preimage (X.isClopen_endOver (isClopen_cyl w)))
  have h2 : RelLC univ fun σ : C(X.V, X.V) => fun w : Word m => σ ⁻¹' X.ctrOver (cyl w) :=
    RelLC.pi fun w => RelLC.univ_iff.2 (locallyConstant_preimage (X.isClopen_ctrOver (isClopen_cyl w)))
  exact RelLC.univ_iff.1 (RelLC.comb (fun (A B : Word m → Set X.V) => fun w w' : Word m =>
    (∀ ω ∈ cyl w, ∃ c : X.Ctr false, c.1.2 = ω ∧ X.ce false c ∈ A w') ∧ ∀ ω ∈ cyl w', ∃ x : X.Cell, x.2 = ω ∧ X.la false x ∈ B w) h1 h2)

/-- The connected choices form an open set. -/
theorem isOpen_connects (m : ℕ) : IsOpen {θ : X.Choices | X.Connects (θ X.farArm).1 m} := by
  have h1 := (X.links_lc m).isOpen_fiber
  have h2 : {σ : C(X.V, X.V) | X.Connects σ m} = (fun σ : C(X.V, X.V) => fun w w' : Word m => X.Links σ w w') ⁻¹' {R | ∀ w w', Relation.EqvGen R w w'} := rfl
  have h3 : IsOpen {σ : C(X.V, X.V) | X.Connects σ m} := by rw [h2]; exact X.links_lc m _
  exact h3.preimage (continuous_subtypeVal.comp (continuous_apply X.farArm))

/-! ### Connected links give dense components -/

variable (θ : X.Choices)

/-- A closed invariant set that meets a slice contains it. -/
theorem full_slice {A : Set X.V} (hA : IsClosed A) (hinv : ∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) {y : X.S.Y} {ω : Cube} (h : X.up (y, ω) ∈ A) (y' : X.S.Y) :
    X.up (y', ω) ∈ A := by
  have h1 : {y | X.up (y, ω) ∈ A} = univ := by
    refine X.J.minimal_aux (hA.preimage (X.emb_up.cont.comp (Continuous.prodMk_left ω))) ⟨y, h⟩ fun i y₁ hy hi => ?_
    have h2 := hinv (.inl (.inl i)) _ hy ((X.mem_inherited_up θ).2 hi)
    rwa [show (X.sys θ).t (.inl (.inl i)) (X.up (y₁, ω)) = X.up (X.J.sys.t i y₁, ω) from X.base_up i y₁ ω] at h2
  exact eq_univ_iff_forall.1 h1 y'

variable {θ}

/-- A closed invariant set passes from the slices over a cell to the slices over a linked cell, and back. -/
theorem hit_links {A : Set X.V} (hA : IsClosed A) (hinv : ∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) {m : ℕ} {w w' : Word m}
    (h : X.Links (θ X.farArm).1 w w') : (∃ ω ∈ cyl w, ∀ y, X.up (y, ω) ∈ A) ↔ ∃ ω ∈ cyl w', ∀ y, X.up (y, ω) ∈ A := by
  have h0 : ∀ v ∈ A, v ∈ X.src X.farArm ∪ X.tgt X.farArm → (θ X.farArm).1 v ∈ A := fun v hv h => hinv (.inr X.farArm) v hv h
  constructor
  · rintro ⟨ω, hω, hs⟩
    obtain ⟨c, rfl, x, hx, h1⟩ := h.1 ω hω
    have h2 : X.ce false c ∈ A := by
      have h3 := hinv (.inl (.inr false)) (X.first false c) (hs _) (Or.inr ⟨c, rfl⟩)
      rwa [show (X.sys θ).t (.inl (.inr false)) (X.first false c) = X.ce false c from X.base_first' false c] at h3
    have h3 := h0 _ h2 (Or.inl ⟨c, rfl⟩)
    rw [← h1] at h3
    exact ⟨x.2, hx.2.2, fun y => X.full_slice θ hA hinv h3 y⟩
  · rintro ⟨ω, hω, hs⟩
    obtain ⟨x, rfl, h1⟩ := h.2 ω hω
    obtain ⟨c, hc, h2⟩ := h1
    have hsw := (θ X.farArm).2.1
    have h3 : (θ X.farArm).1 (X.ce false c) = X.la false x := by rw [h2]; exact hsw.invol _
    have h4 : X.la false x ∈ X.tgt X.farArm := by rw [← h3]; exact hsw.left _ ⟨c, rfl⟩
    have h5 : (θ X.farArm).1 (X.la false x) ∈ A := h0 _ (hs _) (Or.inr h4)
    rw [← h2] at h5
    have h6 := hinv (.inl (.inr false)) _ h5 (Or.inl ⟨c, rfl⟩)
    rw [show (X.sys θ).t (.inl (.inr false)) (X.ce false c) = X.first false c from X.base_first false c] at h6
    exact ⟨c.1.2, hc.2, fun y => X.full_slice θ hA hinv h6 y⟩

theorem hit_connected {A : Set X.V} (hA : IsClosed A) (hinv : ∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) {m : ℕ} {w w' : Word m}
    (h : Relation.EqvGen (X.Links (θ X.farArm).1) w w') : (∃ ω ∈ cyl w, ∀ y, X.up (y, ω) ∈ A) ↔ ∃ ω ∈ cyl w', ∀ y, X.up (y, ω) ∈ A := by
  induction h with
  | rel _ _ h => exact X.hit_links hA hinv h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Density of the components.** When the links connect the cells for arbitrarily large levels, a nonempty closed invariant set is the whole space. -/
theorem eq_univ_of_connects (hθ : ∀ m₀, ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m) {A : Set X.V} (hA : IsClosed A) (hne : A.Nonempty)
    (hinv : ∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) : A = univ := by
  -- one slice
  obtain ⟨ω₁, h1⟩ : ∃ ω, ∀ y, X.up (y, ω) ∈ A := by
    obtain ⟨v, hv⟩ := hne
    rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
    · exact ⟨ω, X.full_slice θ hA hinv hv⟩
    · have h2 := hinv (.inl (.inr e)) _ hv (Or.inl ⟨c, rfl⟩)
      rw [show (X.sys θ).t (.inl (.inr e)) (X.ce e c) = X.first e c from X.base_first e c] at h2
      exact ⟨c.1.2, X.full_slice θ hA hinv h2⟩
  -- all slices
  have h2 : ∀ ω y, X.up (y, ω) ∈ A := fun ω y => by
    by_contra h
    obtain ⟨O, hO, hωO, hOA⟩ := exists_isClopen_mem_of_isOpen (hA.isOpen_compl.preimage (X.emb_up.cont.comp (Continuous.prodMk_right y))) (show ω ∈ (fun ω => X.up (y, ω)) ⁻¹' Aᶜ from h)
    obtain ⟨m₀, hm₀⟩ := exists_resolves hO
    obtain ⟨m, hm, hc⟩ := hθ m₀
    obtain ⟨ω₂, h3, h4⟩ := (X.hit_connected hA hinv (hc (pre m ω₁) (pre m ω))).1 ⟨ω₁, rfl, h1⟩
    exact hOA (((hm₀.mono hm) ω ω₂ (Eq.symm h3)).1 hωO) (h4 y)
  -- the centers
  refine eq_univ_of_forall fun v => ?_
  rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
  · exact h2 ω y
  · have h3 := hinv (.inl (.inr e)) (X.first e c) (h2 _ _) (Or.inr ⟨c, rfl⟩)
    rwa [show (X.sys θ).t (.inl (.inr e)) (X.first e c) = X.ce e c from X.base_first' e c] at h3

end Star

end Paper11
