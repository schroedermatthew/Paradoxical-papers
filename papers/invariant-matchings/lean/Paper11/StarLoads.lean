import Paper11.PropTwenty
import Paper11.OneLayer

/-!
# Paper 11: the loads on the graph with the arms (Section 13.1)

A load of the forest `Y` with the given values on the identity of the layers is lifted to every slice. Each selected arm carries `k / q`. The identity carries `k - k / q` on the layers
where a selected arm ends, and `k` on the other layers.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q) (θ : X.Choices)

/-- The layers at which the selected arms end. -/
def Sel (l : Fin (X.S.L + 1)) : Prop := l ≠ 0 ∧ grp n (X.num l) = 0

open Classical in
/-- The load of the identity on the layers. -/
noncomputable def low (k : ℕ) (x : Fin (X.S.L + 1) × X.S.B.P) : ℕ := if X.Sel x.1 then k - k / q else k

theorem low_lc (k : ℕ) : IsLocallyConstant (X.low k) := by
  classical
  exact ((IsLocallyConstant.iff_continuous _).2 (continuous_fst (X := Fin (X.S.L + 1)) (Y := X.S.B.P))).comp fun l => if X.Sel l then k - k / q else k

/-- The arms at a point of a layer are selected on both sides or on none. -/
theorem grp_ix (e : Bool) (c : X.Cell) (h : c.1.1 ≠ 0) : grp n (X.ix e c) = grp n (X.num c.1.1) := by
  cases e
  · change grp n (X.idx (c.2 0) c.1) = _
    have h1 := X.idx_grp (c.2 0) (X.num c.1.1) c.1.2
    rwa [X.lay_num _ h] at h1
  · rfl

open Classical in
/-- The load of an arm: `k / q` for a selected arm, and zero for the others. -/
noncomputable def armPart (k : ℕ) (e : Bool) (j : Fin p.d) (v : X.V) : ℕ := if v ∈ (X.sys θ).act (armName e j) ∧ grp n j = 0 then k / q else 0

/-- **The lifted load** (Section 13.1). -/
noncomputable def lift (f : NN p → X.S.Y → ℕ) (k : ℕ) : Names p → X.V → ℕ
  | .inl (.inl i), ⟨none, y⟩ => f i y.1
  | .inl (.inl _), ⟨some _, _⟩ => 0
  | .inl (.inr e), v => X.armPart θ k e 0 v
  | .inr w, v => X.armPart θ k w.1 w.2.1 v

variable {f : NN p → X.S.Y → ℕ} {k : ℕ}

theorem lift_up (i : NN p) (y : X.S.Y) (ω : Cube) : X.lift θ f k (.inl (.inl i)) (X.up (y, ω)) = f i y := rfl
theorem lift_ce (i : NN p) (e : Bool) (c : X.Ctr e) : X.lift θ f k (.inl (.inl i)) (X.ce e c) = 0 := rfl

theorem lift_arm (e : Bool) (j : Fin p.d) (v : X.V) : X.lift θ f k (armName e j) v = X.armPart θ k e j v := by
  by_cases h : j = 0
  · subst h; rw [armName_zero]; rfl
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]; rfl

/-- The lifted load is a load. -/
theorem isLoad_lift (hf : IsLoad X.J.sys f) : IsLoad (X.sys θ) (X.lift θ f k) where
  off i v hv := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
      · rw [lift_up]; exact hf.off i y fun h => hv ((X.mem_inherited_up θ).2 h)
      · rfl
    · rw [lift_arm]; exact ite_eq_right fun h => hv h.1
  inv i v hv := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      rw [show (X.sys θ).t (.inl (.inl i)) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) from X.base_up i y ω, lift_up, lift_up]
      exact hf.inv i y hy.1
    · have h1 := Sys.t_mem hv
      rw [lift_arm, lift_arm, armPart, armPart]
      by_cases h : grp n j = 0
      · rw [ite_eq_left ⟨h1, h⟩, ite_eq_left ⟨hv, h⟩]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right fun h' => h h'.2]

/-- **The sums at the centers.** Each center has `q` selected arms. -/
theorem lift_sum_ce (hk : q ∣ k) (e : Bool) (c : X.Ctr e) : ∑ i, X.lift θ f k i (X.ce e c) = k := by
  classical
  rw [sum_names, Finset.sum_eq_zero fun i _ => X.lift_ce θ i e c, zero_add, Finset.sum_eq_single e]
  · rw [Finset.sum_congr rfl fun j _ => (X.lift_arm θ e j (X.ce e c)).trans (show X.armPart θ k e j (X.ce e c) = (if grp n j = 0 then 1 else 0) * (k / q) from by
      rw [armPart]
      by_cases h : grp n j = 0
      · rw [ite_eq_left ⟨(X.mem_arm_ce θ).2 rfl, h⟩, ite_eq_left h, one_mul]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h, zero_mul]), ← Finset.sum_mul, card_group X.hd X.hn]
    exact Nat.mul_div_cancel' hk
  · exact fun e' _ he => Finset.sum_eq_zero fun j _ => by
      rw [lift_arm]; exact ite_eq_right fun h => he ((X.mem_arm_ce θ).1 h.1)
  · exact fun h => (h (Finset.mem_univ _)).elim

open Classical in
/-- **The arms at the product part.** -/
theorem arms_sum_up (y : X.S.Y) (ω : Cube) : ∑ e, ∑ j, X.lift θ f k (armName e j) (X.up (y, ω)) = if ∃ s x, y = X.S.kk s x ∧ X.Sel x.1 then k / q else 0 := by
  by_cases hy : ∃ s x, y = X.S.kk s x ∧ X.Sel x.1
  · rw [ite_eq_left hy]
    obtain ⟨s, x, rfl, hx, hs⟩ := hy
    have h1 : ∀ e j, X.up (X.S.kk s x, ω) ∈ (X.sys θ).act (armName e j) ↔ e = !s ∧ X.ix e (x, ω) = j := fun e j => by
      rw [mem_arm_up]
      constructor
      · rintro ⟨x', h4, h5⟩
        have h6 : Pc.kk s = Pc.kk (!e) := congrArg Sigma.fst h4
        obtain rfl : s = !e := by injection h6
        obtain rfl := (X.S.emb_kk (!e)).inj h4
        exact ⟨(Bool.not_not e).symm, h5.2⟩
      · rintro ⟨rfl, h5⟩
        exact ⟨x, by rw [Bool.not_not], hx, h5⟩
    rw [Finset.sum_eq_single (!s)]
    · rw [Finset.sum_eq_single (X.ix (!s) (x, ω))]
      · rw [lift_arm]
        exact ite_eq_left ⟨(h1 _ _).2 ⟨rfl, rfl⟩, by rw [X.grp_ix (!s) (x, ω) hx]; exact hs⟩
      · exact fun j _ hj => by rw [lift_arm]; exact ite_eq_right fun h => hj ((h1 _ _).1 h.1).2.symm
      · exact fun h => (h (Finset.mem_univ _)).elim
    · exact fun e _ he => Finset.sum_eq_zero fun j _ => by rw [lift_arm]; exact ite_eq_right fun h => he ((h1 _ _).1 h.1).1
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ?_
    rw [lift_arm]
    refine ite_eq_right fun h => hy ?_
    obtain ⟨x, h1, h2, h3⟩ := (X.mem_arm_up θ).1 h.1
    refine ⟨!e, x, h1, h2, ?_⟩
    rw [← X.grp_ix e (x, ω) h2, h3]; exact h.2

/-- **The sums at the layers**: the identity and the selected arm have the total load `k`. -/
theorem lift_sum_kk (hf : ∀ s x, ∑ i, f i (X.S.kk s x) = X.low k x) (s : Bool) (x : Fin (X.S.L + 1) × X.S.B.P) (ω : Cube) : ∑ i, X.lift θ f k i (X.up (X.S.kk s x, ω)) = k := by
  classical
  rw [sum_names, X.arms_sum_up θ]
  change ∑ i, f i (X.S.kk s x) + _ = k
  rw [hf, low]
  by_cases h : X.Sel x.1
  · rw [ite_eq_left h, ite_eq_left ⟨s, x, rfl, h⟩, Nat.sub_add_cancel (Nat.div_le_self k q)]
  · rw [ite_eq_right h, ite_eq_right, add_zero]
    rintro ⟨s', x', h1, h2⟩
    have h6 : Pc.kk s = Pc.kk s' := congrArg Sigma.fst h1
    obtain rfl : s = s' := by injection h6
    obtain rfl := (X.S.emb_kk s).inj h1
    exact h h2

/-- At the other vertices of the product part the sums are unchanged. -/
theorem lift_sum_up {y : X.S.Y} (hy : ∀ s x, y ≠ X.S.kk s x) (ω : Cube) : ∑ i, X.lift θ f k i (X.up (y, ω)) = ∑ i, f i y := by
  classical
  rw [sum_names, X.arms_sum_up θ, ite_eq_right fun ⟨s, x, h, _⟩ => hy s x h, add_zero]; rfl

/-! ### The three kinds of loads -/

/-- A lifted load covers a side when the load of `Y` does. -/
theorem exact_lift (hf : IsLoad X.J.sys f) (hk : q ∣ k) (hl : ∀ s x, ∑ i, f i (X.S.kk s x) = X.low k x) {s : Bool}
    (h : ∀ y, (∀ t x, y ≠ X.S.kk t x) → (X.S.side y = s → ∑ i, f i y = k) ∧ ∑ i, f i y ≤ k) : Exact (X.sys θ) X.sideV s k (X.lift θ f k) := by
  have h1 : ∀ v, (X.sideV v = s → ∑ i, X.lift θ f k i v = k) ∧ ∑ i, X.lift θ f k i v ≤ k := fun v => by
    rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
    · by_cases hy : ∃ t x, y = X.S.kk t x
      · obtain ⟨t, x, rfl⟩ := hy
        rw [X.lift_sum_kk θ hl]; exact ⟨fun _ => rfl, le_rfl⟩
      · have hy' : ∀ t x, y ≠ X.S.kk t x := fun t x h2 => hy ⟨t, x, h2⟩
        rw [X.lift_sum_up θ hy']; exact h y hy'
    · rw [X.lift_sum_ce θ hk]; exact ⟨fun _ => rfl, le_rfl⟩
  exact ⟨X.isLoad_lift θ hf, fun v hv => (h1 v).1 hv, fun v => (h1 v).2⟩

/-- The load of an arm is locally constant. -/
theorem armPart_lc (e : Bool) (j : Fin p.d) : IsLocallyConstant (X.armPart θ k e j) := by
  classical
  have h1 := (X.top_sys θ).clopen (armName e j)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  by_cases h : v ∈ (X.sys θ).act (armName e j)
  · filter_upwards [h1.2.mem_nhds h] with v' h'
    rw [armPart, armPart]; simp only [h, h', true_and]
  · filter_upwards [h1.1.isOpen_compl.mem_nhds h] with v' h'
    rw [armPart, armPart, ite_eq_right fun h2 => h' h2.1, ite_eq_right fun h2 => h h2.1]

/-- A lifted locally constant load is locally constant. -/
theorem lift_lc (hf : ∀ i, IsLocallyConstant (f i)) (i : Names p) : IsLocallyConstant (X.lift θ f k i) := by
  rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
  · exact locallyConstant_sigma fun a => by
      match a with
      | none => exact (hf i).comp_continuous continuous_fst
      | some _ => exact IsLocallyConstant.const 0
  · rw [show X.lift θ f k (armName e j) = X.armPart θ k e j from funext (X.lift_arm θ e j)]
    exact X.armPart_lc θ e j

/-- **The three pieces of the new space** (Section 13.2): the products of the zones with the new coordinate. The centers belong to the last piece. -/
noncomputable def zoneV : X.V → Fin 3
  | ⟨none, y⟩ => X.S.zoneOf y.1
  | ⟨some _, _⟩ => 2

theorem fsigma_zoneV (a : Fin 3) : IsFSigma (X.zoneV ⁻¹' {a}) := isFSigma_sigma fun
  | none => isFSigma_preimage (X.S.fsigma_zone a) continuous_fst
  | some _ => by
    by_cases h : (2 : Fin 3) = a
    · exact (congrArg IsFSigma (eq_univ_of_forall fun _ => h)).mpr isFSigma_univ
    · exact (congrArg IsFSigma (eq_empty_of_forall_notMem fun _ h' => h h')).mpr isFSigma_empty

/-- The pieces of the new space. -/
noncomputable def zonesV : Pieces X.V (Fin 3) := ⟨fun a => X.zoneV ⁻¹' {a}, X.fsigma_zoneV, fun v => ⟨X.zoneV v, rfl⟩⟩

/-- **A lifted load** is locally constant on the pieces, and the edges with positive load stay in the pieces. -/
theorem piecewise_lift (hf : Piecewise X.J.sys X.S.zones f) : Piecewise (X.sys θ) X.zonesV (X.lift θ f k) where
  lc a i := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · exact RelLC.sigma fun b => by
        match b with
        | none => exact (hf.lc a i).comp_continuous continuous_fst fun _ h => h
        | some _ => exact RelLC.const 0
    · rw [show X.lift θ f k (armName e j) = X.armPart θ k e j from funext (X.lift_arm θ e j)]
      exact RelLC.of_lc (X.armPart_lc θ e j)
  stay a i v hv h ha := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      rw [show (X.sys θ).t (.inl (.inl i)) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) from X.base_up i y ω]
      exact hf.stay a i y hy.1 h ha
    · have h1 : ∀ w ∈ (X.sys θ).act (armName e j), X.zoneV w = 2 := fun w hw => by
        rw [act_arm] at hw
        rcases hw with ⟨c, rfl⟩ | ⟨c, -, rfl⟩ <;> rfl
      have h2 : X.zoneV v = a := ha
      change X.zoneV _ = a
      rw [h1 _ (Sys.t_mem hv), ← h2, h1 v hv]

end Star

end Paper11
