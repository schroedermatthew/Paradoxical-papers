import FiniteSeries.Neighborhood

/-! # §2.4. Corollary 4 by the same descent along the normal series -/

noncomputable section
namespace FiniteSeries
open Set Filter Topology TopologicalSpace
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X]
namespace Paint
variable {Q : Type} [Group Q] {π : G →* Q} {K : Subgroup G} {T : Finset G}

theorem local_paint {r : X → ℕ} (lc : IsLocallyConstant r) (W : Finset G) (n : ℕ) :
    IsLocallyConstant (paint W r n) := by
  induction n with
  | zero =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun _ => Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    let u (x) := spare (fun t : ↥W => paint W r n (t.val • x))
    have m : IsLocallyConstant u := local_window (G := G) (paint W r n) u W ih
      (fun _ _ _ h => congrArg spare (funext fun t => h _ t.property))
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    refine ((lc.eventually_eq x).and ((m.eventually_eq x).and (ih.eventually_eq x))).mono ?_
    intro y h
    rw [paint,insertAt,insertAt,h.1]
    exact if_congr Iff.rfl h.2.1 h.2.2

variable [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]

/-- The clopen base case. The auxiliary measurable structure is discrete,
so no descriptive regularity is assumed on the underlying space. -/
theorem local_start [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (st : ∀ g : G, ∀ y : X, g • y = y → g ∈ π.ker)
    (test : ∀ t ∈ T, t ∈ π.ker → t = 1)
    (sym : ∀ t ∈ T, t⁻¹ ∈ T) : AtTerm π ⊤ ⊥ T X IsLocallyConstant := by
  intro K f _ k W _ w
  have cl : Closed K W := by
    intro t ht a ha
    obtain ⟨u,hu,b,hb,e⟩ := w.2 t ht a ha
    rw [Subgroup.mem_bot, mul_inv_eq_one] at e
    exact ⟨u,hu,b,hb,(mul_inv_eq_iff_eq_mul.mp e)⟩
  obtain ⟨r,m,i,h⟩ := local_rank f k st test
  let c x := paint W r (r x+1) x
  have mc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact ((m.eventually_eq x).and ((local_paint m W (r x+1)).eventually_eq x)).mono
      fun y e => by unfold c;rw [e.1,e.2]
  have p (x) : c x ≤ W.card ∧ ∀ t : ↥W, paint W r (r x) (t.val • x) ≠ c x := by
    unfold c
    rw [paint,insertAt,ite_eq_left rfl]
    exact Nat.find_spec (missing _)
  have diff (x) (t) (ht : t ∈ T) (lt : r (t • x) < r x) : c (t • x) ≠ c x := by
    have v := (p x).2 ⟨t,w.1 ht⟩
    rw [stable W r _ _ lt] at v
    exact v
  refine ⟨c,K,⟨Measurable.of_discrete,?_,?_,mc⟩,?_,f,le_top,k⟩
  · intro a ha x
    unfold c
    rw [i _ ha,paint_inv cl i _ _ ha]
  · intro t ht x eq
    have e : t = 1 := by
      apply h t ht x
      refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt fun v => diff x t ht v eq)
      intro l
      exact diff (t • x) _ (sym t ht) (by simpa using l) (by simpa using eq.symm)
    exact ⟨1,K.one_mem,by rw [e]⟩
  intro x
  apply (p x).1.trans_lt
  unfold F
  exact lt_trans (show W.card < 100*(W.card+1)^2 by nlinarith)
    (lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self)

end Paint
open Paint

variable [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    {Q : Type} [Group Q] {π : G →* Q} {L : ι → Subgroup G}

/-- Corollary 4 with the exact F bound. -/
theorem corollary4 (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j))
    (st : ∀ g : G, ∀ y : X, g • y = y → g ∈ π.ker)
    (T : Finset G) (test : ∀ t ∈ T, t ∈ π.ker → t = 1)
    (sym : ∀ t ∈ T, t⁻¹ ∈ T)
    (K : Subgroup G) (f : (↑K : Set G).Finite) (h : K ≤ π.ker) :
    ∃ c : X → ℕ, IsLocallyConstant c ∧ (∀ x, c x < F (1+T.card)) ∧
      (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
      ∀ t ∈ T, t ≠ 1 → ∀ x, c (t • x) ≠ c x := by
  let _ : MeasurableSpace X := ⊤
  let _ : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  let _ : MeasurableConstSMul G X := ⟨fun _ => Measurable.of_discrete⟩
  have a := lift_series local_window loc s slow ⊤ T (local_start st test sym) ⊤
  rw [s.finish] at a
  have w : Width K π.ker T T := by
    refine ⟨Finset.Subset.refl _,fun t ht b hb => ⟨_,ht,1,K.one_mem,?_⟩⟩
    simpa only [inv_one,mul_one] using Subgroup.Normal.conj_mem _ (h hb) t
  obtain ⟨c,H,d,b,_,_,hh⟩ := a K f le_top h _ (fun _ _ => Subgroup.mem_top _) w
  rw [Nat.add_comm 1]
  refine ⟨c,d.2.2.2,b,d.2.1,?_⟩
  intro t ht ne x e
  obtain ⟨g,hg,v⟩ := d.2.2.1 t ht x e
  have fixed := st (g⁻¹*t) x (by rw [mul_smul,← v,inv_smul_smul])
  exact ne (test t ht (by simpa using π.ker.mul_mem (hh hg) fixed))

#print axioms corollary4

end FiniteSeries
