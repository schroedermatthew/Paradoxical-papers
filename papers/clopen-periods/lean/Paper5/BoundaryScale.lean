import Paper5.BoundaryCoding
import Paper5.BoundarySubgroup

/-!
# Paper 5, Lemma 11. The boundary at two scales

Paper 4's ladder partition reads the contracted ray. Conversely, a letter
of the contracted ray names an exit from the current finite line. At offset
`i` the next step goes towards that exit, or uses the exit itself. The two
continuous equivariant codes are inverse by rigidity and orbit density.
-/

noncomputable section

namespace Paper5.Scale

open Paper4 Boundary Topology Filter

variable {n : ℕ}

/-- Label each point by the unique piece containing it. -/
theorem labels {κ Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    {g : κ → Γ} {P : κ × Bool → Set X}
    (h : IsSolution Set.univ Prod.fst (fun i : κ × Bool => cond i.2 1 (g i.1)) P)
    (ho : ∀ l, IsClopen (P l)) :
    ∃ f : X → κ × Bool, IsLocallyConstant f ∧
      ∀ i x, f (g i • x) = (i, true) ↔ f x ≠ (i, false) := by
  choose f hf using fun x => h.cover x (Set.mem_univ _)
  have e (x : X) (l) : f x = l ↔ x ∈ P l :=
    ⟨fun he => he ▸ hf x, fun hx => h.disjoint x _ _ (hf x) hx⟩
  refine ⟨f, IsLocallyConstant.iff_isOpen_fiber.mpr ?_, ?_⟩
  · intro l
    rw [show f ⁻¹' {l} = P l from Set.ext fun x => e x l]
    exact (ho l).2
  · intro i x
    rw [e, Ne, e, h.toIsPacking.pair_iff (g := g), inv_smul_smul]

/-- The code reading one letter of the contracted tree at a time. -/
theorem contraction (n : ℕ) :
    ∃ q : C(ends Bool, ends (Basis n)), ∀ g x, q (inclusion n g • x) = g • q x := by
  have e : (fun t => cond t a b) = (FreeGroup.of : Bool → Base) := by
    funext t; cases t <;> rfl
  have h : IsSolution Set.univ Prod.fst (pairMove fun t => cond t a b)
      (cylinder (κ := Bool)) := by rw [e]; exact equation6 Bool
  obtain ⟨P, hp, ho⟩ := exists_ladder h clopen_cylinder (n + 1)
  obtain ⟨f, hf, hf'⟩ := labels (g := ladder a b (n+1)) hp ho
  let ρ := (MulAction.toPermHom Base (ends Bool)).comp (inclusion n)
  refine code ρ (fun l => continuous_const_smul (inclusion n (FreeGroup.mk [l]))) f hf ?_
  intro i x
  change f (inclusion n (FreeGroup.of i) • x) = _ ↔ _
  rw [inclusion, FreeGroup.lift_apply_of]
  exact hf' i x

/-- An exit at offset `j` uses a `b`-edge when `i = j`; on either side
one walks along the line towards it. The two end exits use `a`-edges. -/
def direction (i : Offset n) (l : Basis n × Bool) : Bool × Bool :=
  Fin.cases (true, l.2)
    (fun j => if i = j then (false, l.2) else (true, decide (i < j))) l.1

theorem direction_b (i : Offset n) (l : Basis n × Bool) (s : Bool) :
    direction i l = (false,s) ↔ l = (i.succ,s) := by
  obtain ⟨j,t⟩ := l
  induction j using Fin.cases with
  | zero => simp [direction, Ne.symm (Fin.succ_ne_zero i)]
  | succ j =>
    by_cases he : i = j
    · subst j; simp [direction]
    · simp [direction, he, Ne.symm he]

theorem direction_zero (l : Basis n × Bool) :
    direction 0 l = (true,false) ↔ l = (0,false) := by
  obtain ⟨j,t⟩ := l
  induction j using Fin.cases with
  | zero => simp [direction]
  | succ j =>
    by_cases he : 0 = j
    · simp [direction, he]
    · have h : 0 < j := lt_of_le_of_ne (Fin.zero_le j) he
      simp [direction, he, h]

theorem direction_last (l : Basis n × Bool) :
    direction (Fin.last n) l = (true,true) ↔ l = (0,true) := by
  obtain ⟨j,t⟩ := l
  induction j using Fin.cases with
  | zero => simp [direction]
  | succ j =>
    by_cases he : Fin.last n = j <;> simp [direction, he, not_lt.mpr (Fin.le_last j)]

theorem direction_step (i : Fin n) (l : Basis n × Bool) :
    direction i.castSucc l = (true,true) ↔ direction i.succ l ≠ (true,false) := by
  obtain ⟨j,t⟩ := l
  induction j using Fin.cases with
  | zero => cases t <;> simp [direction]
  | succ j =>
    simp only [direction, Fin.cases_succ, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    split <;> split <;> simp <;> omega

theorem continuous_run (l : Bool × Bool) :
    Continuous (run n (ends (Basis n)) (FreeGroup.mk [l]) : Offset n × ends (Basis n) → _) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  obtain ⟨(_ | _), (_ | _)⟩ := l
  · change Continuous fun y => (run n (ends (Basis n)) b⁻¹) (i,y)
    rw [map_inv, run_b]
    exact continuous_const.prodMk (continuous_const_smul (FreeGroup.of i.succ)⁻¹)
  · change Continuous fun y => (run n (ends (Basis n)) b) (i,y)
    rw [run_b]
    exact continuous_const.prodMk (continuous_const_smul (FreeGroup.of i.succ))
  · change Continuous fun y => (run n (ends (Basis n)) a⁻¹) (i,y)
    rw [map_inv]
    induction i using Fin.lastCases with
    | last =>
      have e (y : ends (Basis n)) : (run n _ a)⁻¹ (Fin.last n, y) =
          (0, (FreeGroup.of (0 : Basis n))⁻¹ • y) := by
        rw [perm_inv, run_a_zero, smul_inv_smul]
      simp_rw [e]
      exact continuous_const.prodMk (continuous_const_smul _)
    | cast j =>
      have e (y : ends (Basis n)) : (run n _ a)⁻¹ (j.castSucc, y) = (j.succ, y) :=
        perm_inv.mpr (run_a_succ j y).symm
      simp_rw [e]
      exact continuous_const.prodMk continuous_id
  · change Continuous fun y => (run n (ends (Basis n)) a) (i,y)
    rw [run_a]
    induction i using Fin.cases with
    | zero => exact continuous_const.prodMk (continuous_const_smul _)
    | succ j => exact continuous_const.prodMk continuous_id

/-- The code reading individual steps of the uncontracted tree. -/
theorem expansion (n : ℕ) :
    ∃ r : C(ends (Basis n), ends Bool), ∀ g y, r (g • y) = inclusion n g • r y := by
  obtain ⟨f, hf, hf'⟩ := labels (g := FreeGroup.of) (equation6 (Basis n)) clopen_cylinder
  let S := Offset n × ends (Basis n)
  let d := fun p : S => direction p.1 (f p.2)
  have hd : IsLocallyConstant d :=
    ((IsLocallyConstant.iff_continuous _).mpr (continuous_fst : Continuous (Prod.fst : S → _))).comp₂
      (hf.comp_continuous continuous_snd) direction
  have law : ∀ i p, d (run n (ends (Basis n)) (FreeGroup.of i) p) = (i,true) ↔ d p ≠ (i,false) := by
    rintro (_ | _) ⟨j, y⟩
    · change d (run n (ends (Basis n)) b (j,y)) = _ ↔ _
      rw [run_b_apply]
      simp only [d, direction_b, Ne, hf']
    · change d (run n (ends (Basis n)) a (j,y)) = _ ↔ _
      induction j using Fin.cases with
      | zero =>
        rw [run_a_zero]
        simp only [d, direction_zero, direction_last, Ne, hf']
      | succ i =>
        rw [run_a_succ]
        exact direction_step i (f y)
  obtain ⟨q, hq⟩ := code (run n (ends (Basis n))) continuous_run d hd law
  refine ⟨⟨fun y => q (0,y), q.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro g y
  have e := hq (inclusion n g) (0,y)
  rw [run_inclusion] at e
  exact e

/-- Every continuous equivariant lift has closed image containing the
positive `a` ray and its entire orbit, since `a` itself fixes this ray. -/
theorem surjective_expansion (r : C(ends (Basis n), ends Bool))
    (hr : ∀ g y, r (g • y) = inclusion n g • r y) : Function.Surjective r := by
  have hc : IsClosed (Set.range r) := isCompact_range r.continuous |>.isClosed
  have hs (g : FreeGroup (Basis n)) {x : ends Bool} (hx : x ∈ Set.range r) :
      inclusion n g • x ∈ Set.range r := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, hr g y⟩
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ Set.range r, x.val 0 ≠ some (true,false) := by
    let y := ray (0 : Basis n)
    by_cases h : (r y).val 0 = some (true,false)
    · have e : inclusion n (FreeGroup.of (0 : Offset n).succ) = b := by rw [incl_succ]; simp
      have hm := hs (FreeGroup.of (0 : Offset n).succ) (Set.mem_range_self (f := r) y)
      rw [e] at hm
      refine ⟨b • r y, hm, ?_⟩
      change ((FreeGroup.mk [(false,true)] • r y : ends Bool) : Word Bool) 0 ≠ _
      rw [SubMulAction.val_smul, Word.smul_letter, (first_push _ _).mpr (by simp [h, bar])]
      simp
    · exact ⟨r y, Set.mem_range_self y, h⟩
  have hlim : Tendsto (fun m : ℕ => (n+1) * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k, fun m hm => hm.trans (Nat.le_mul_of_pos_left m (by omega))⟩
  have hfix : ray true ∈ Set.range r := by
    apply hc.mem_of_tendsto ((tendsto_ray hn).comp hlim)
    refine Eventually.of_forall fun m => ?_
    have e := hs (FreeGroup.of (0 : Basis n) ^ m) hx
    rw [map_pow, incl_zero, ← pow_mul] at e
    exact e
  apply closed_contains_orbit hc true
  intro g
  obtain ⟨i, h, he⟩ := normal_form n g⁻¹
  have hg : g = inclusion n h⁻¹ * a ^ i.val := by
    rw [map_inv, ← inv_inv g, he, mul_inv_rev, inv_inv]
  have ha (m : ℕ) : a ^ m • ray true = ray true := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih]; exact ray_fixed true
  rw [hg, mul_smul, ha]
  exact hs _ hfix

/-- Equivariance in both directions turns the two codes into a homeomorphism. -/
theorem boundary_homeomorph (n : ℕ) :
    ∃ q : ends Bool ≃ₜ ends (Basis n), ∀ g x, q (inclusion n g • x) = g • q x := by
  obtain ⟨q, hq⟩ := contraction n
  obtain ⟨r, hr⟩ := expansion n
  have e : ∀ y, q (r y) = y := by
    apply rigid (q.comp r)
    intro g y
    rw [ContinuousMap.comp_apply, hr, hq]
    rfl
  have e' : ∀ x, r (q x) = x := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_expansion r hr x
    rw [e]
  exact ⟨⟨⟨q, r, e', e⟩, q.continuous, r.continuous⟩, hq⟩

end Paper5.Scale

namespace Paper5

open Scale Paper4

/-- **Lemma 11.** With `k = n + 1` the listed generators freely generate the
cyclic kernel and the two free boundaries are equivariantly homeomorphic. -/
theorem lemma11 (n : ℕ) :
    Function.Injective (inclusion n) ∧ (inclusion n).range = (degree n).ker ∧
    (inclusion n (FreeGroup.of 0) = a ^ (n+1)) ∧
    (∀ i : Offset n, inclusion n (FreeGroup.of i.succ) = a ^ i.val * b * (a ^ i.val)⁻¹) ∧
    ∃ q : ends Bool ≃ₜ ends (Basis n), ∀ g x, q (inclusion n g • x) = g • q x :=
  ⟨inclusion_injective n, inclusion_range n, incl_zero, incl_succ, boundary_homeomorph n⟩

end Paper5
