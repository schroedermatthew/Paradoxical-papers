import Paper11.Degrees
import Paper11.StarEdges

/-!
# Paper 11: colors and degrees of the new graph (Section 10.2)

The arm `j` has the color `j`, on both sides. The step between the layers has the last color. On a layer the internal maps avoid the colors of the arms that can arrive there.
Each center has degree `d`, and each point of the extra layers receives exactly one arm.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The names of the edges of the new graph. -/
abbrev Names (p : Par) := (NN p ⊕ Bool) ⊕ Later p

/-- The side of a vertex. -/
def sideV : X.V → Bool
  | ⟨none, y⟩ => X.S.side y.1
  | ⟨some e, _⟩ => e

theorem sideV_up (y : X.S.Y) (ω : Cube) : X.sideV (X.up (y, ω)) = X.S.side y := rfl
theorem sideV_ce (e : Bool) (c : X.Ctr e) : X.sideV (X.ce e c) = e := rfl
theorem sideV_la (e : Bool) (c : X.Cell) : X.sideV (X.la e c) = !e := rfl

/-- The color of an edge at a vertex. -/
noncomputable def colV : Names p → X.V → Fin (p.d + 1)
  | .inl (.inl i), ⟨none, y⟩ => X.S.colOf i y.1
  | .inl (.inl _), ⟨some _, _⟩ => 0
  | .inl (.inr _), _ => Fin.castSucc 0
  | .inr v, _ => Fin.castSucc v.2.1

theorem sideV_lc : IsLocallyConstant X.sideV := locallyConstant_sigma fun a => by
  match a with
  | none => exact (X.J.paint.side_lc).comp_continuous continuous_fst
  | some e => exact IsLocallyConstant.const e

theorem colV_lc : ∀ i, IsLocallyConstant (X.colV i)
  | .inl (.inl i) => locallyConstant_sigma fun a => by
    match a with
    | none => exact (X.S.colOf_lc i).comp_continuous continuous_fst
    | some _ => exact IsLocallyConstant.const (0 : Fin (p.d + 1))
  | .inl (.inr _) => IsLocallyConstant.const _
  | .inr _ => IsLocallyConstant.const _

/-! ### The arms at a vertex -/

/-- The arm `j` of the centers on side `e`, as one of the names. -/
def armName (e : Bool) (j : Fin p.d) : Names p := if h : j = 0 then .inl (.inr e) else .inr (e, ⟨j, h⟩)

theorem armName_zero (e : Bool) : armName (p := p) e 0 = .inl (.inr e) := dite_eq_left rfl
theorem armName_later (v : Later p) : armName v.1 v.2 = .inr v := dite_eq_right v.2.2

variable (θ : X.Choices)

theorem act_arm (e : Bool) (j : Fin p.d) : (X.sys θ).act (armName e j) = range (X.ce e) ∪ X.la e '' X.arm e j := by
  by_cases h : j = 0
  · subst h
    rw [armName_zero, ← range_first]; rfl
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]; rfl

/-- **The map of the arm `j`** on the centers of side `e`, for a choice of the arms. -/
theorem arm_ce (e : Bool) (j : Fin p.d) (c : X.Ctr e) : (X.sys θ).t (armName e j) (X.ce e c) ∈ X.la e '' X.arm e j := by
  by_cases h : j = 0
  · subst h
    rw [armName_zero, show (X.sys θ).t (.inl (.inr e)) (X.ce e c) = X.first e c from X.base_first e c]
    exact ⟨c.1, c.2, rfl⟩
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]
    exact (θ (e, ⟨j, h⟩)).2.1.left _ ⟨c, rfl⟩

theorem arm_la (e : Bool) (j : Fin p.d) (c : X.Cell) (hc : c ∈ X.arm e j) : (X.sys θ).t (armName e j) (X.la e c) ∈ range (X.ce e) := by
  by_cases h : j = 0
  · subst h
    rw [armName_zero, show (X.sys θ).t (.inl (.inr e)) (X.la e c) = X.ce e ⟨c, hc⟩ from X.base_first' e ⟨c, hc⟩]
    exact ⟨_, rfl⟩
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]
    exact (θ (e, ⟨j, h⟩)).2.1.right _ ⟨c, hc, rfl⟩

theorem mem_arm_ce {e e' : Bool} {j : Fin p.d} {c : X.Ctr e} : X.ce e c ∈ (X.sys θ).act (armName e' j) ↔ e' = e := by
  rw [act_arm]
  constructor
  · rintro (⟨c', h⟩ | ⟨c', -, h⟩)
    · exact Option.some.inj (congrArg Sigma.fst h)
    · exact absurd h.symm (X.ce_ne_la e e' c c')
  · rintro rfl; exact Or.inl ⟨c, rfl⟩

theorem mem_arm_up {e : Bool} {j : Fin p.d} {y : X.S.Y} {ω : Cube} :
    X.up (y, ω) ∈ (X.sys θ).act (armName e j) ↔ ∃ x, y = X.S.kk (!e) x ∧ x.1 ≠ 0 ∧ X.ix e (x, ω) = j := by
  rw [act_arm]
  constructor
  · rintro (⟨c, h⟩ | ⟨⟨x, ω'⟩, hx, h⟩)
    · exact absurd h (X.ce_ne_up e c _)
    · have h1 := X.emb_up.inj h
      obtain rfl : ω' = ω := congrArg Prod.snd h1
      exact ⟨x, (congrArg Prod.fst h1).symm, hx.1, hx.2⟩
  · rintro ⟨x, rfl, h1, h2⟩
    exact Or.inr ⟨(x, ω), ⟨h1, h2⟩, rfl⟩

theorem mem_inherited_up {i : NN p} {y : X.S.Y} {ω : Cube} : X.up (y, ω) ∈ (X.sys θ).act (.inl (.inl i)) ↔ y ∈ X.J.sys.act i := X.base_act_up
theorem mem_inherited_ce {i : NN p} {e : Bool} {c : X.Ctr e} : X.ce e c ∉ (X.sys θ).act (.inl (.inl i)) := X.base_act_ce

/-- Every name is an inherited edge or an arm. -/
theorem names_cases (i : Names p) : (∃ i', i = .inl (.inl i')) ∨ ∃ e j, i = armName e j := by
  rcases i with (i | e) | v
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨e, 0, (armName_zero e).symm⟩
  · exact Or.inr ⟨v.1, v.2, (armName_later v).symm⟩

theorem colV_arm (e : Bool) (j : Fin p.d) (v : X.V) : X.colV (armName e j) v = Fin.castSucc j := by
  by_cases h : j = 0
  · subst h; rw [armName_zero]; rfl
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]; rfl

/-- The internal colors on the extra layers. -/
theorem color_layer {s : Bool} {x : Fin (X.S.L + 1) × X.S.B.P} (hx : x.1 ≠ 0) {i : NN p} (hi : X.S.kk s x ∈ X.J.sys.act i) :
    X.S.colOf i (X.S.kk s x) = cStar p.d ∨ ∃ a, X.S.colOf i (X.S.kk s x) = X.S.pal (X.S.pc x) a := by
  rcases i with (i | e) | i
  · obtain ⟨b, rfl⟩ := X.S.act_kk.1 hi
    cases b
    · exact Or.inr ⟨p.fst, rfl⟩
    · exact Or.inl rfl
  · exact absurd hi X.J.act2_kk
  · rcases X.J.act3_kk.1 hi with ⟨a, rfl⟩ | ⟨-, h⟩
    · exact Or.inr ⟨p.nxt a, rfl⟩
    · exact absurd h hx

theorem color_ne {e : Bool} {x : Fin (X.S.L + 1) × X.S.B.P} (hx : x.1 ≠ 0) (ω : Cube) {i : NN p} (hi : X.S.kk (!e) x ∈ X.J.sys.act i) :
    X.S.colOf i (X.S.kk (!e) x) ≠ Fin.castSucc (X.ix e (x, ω)) := by
  obtain ⟨l, x⟩ := x
  have hl : X.lay (X.num l) = l := X.lay_num l hx
  rcases X.color_layer hx hi with h | ⟨a, h⟩
  · rw [h]
    intro h'
    have h1 : p.d = (X.ix e ((l, x), ω)).1 := congrArg Fin.val h'
    have h2 := (X.ix e ((l, x), ω)).2
    omega
  · rw [h]
    cases e
    · have h1 := X.pal_idx (ω 0) (X.num l) x a
      rw [hl] at h1; exact h1
    · have h1 := X.pal_lay (X.num l) x a
      rw [hl] at h1; exact h1

/-- **The coloring** with `d + 1` colors (Section 10.2). -/
noncomputable def paint : Paint (X.sys θ) (Fin (p.d + 1)) where
  side := X.sideV
  side_lc := X.sideV_lc
  changes i v hv := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      rw [show (X.sys θ).t (.inl (.inl i)) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) from X.base_up i y ω]
      exact X.J.paint.changes i y hy.1
    · rw [act_arm] at hv
      rcases hv with ⟨c, rfl⟩ | ⟨c, hc, rfl⟩
      · obtain ⟨c', -, h⟩ := X.arm_ce θ e j c
        rw [← h]; rfl
      · obtain ⟨c', h⟩ := X.arm_la θ e j c hc
        rw [← h, sideV_ce, sideV_la, Bool.not_not]
  col := X.colV
  col_lc := X.colV_lc
  col_t i v hv := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      rw [show (X.sys θ).t (.inl (.inl i)) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) from X.base_up i y ω]
      exact X.J.paint.col_t i y hy.1
    · rw [colV_arm, colV_arm]
  proper i i' v hv hv' h := by
    rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩ <;> rcases names_cases i' with ⟨i', rfl⟩ | ⟨e', j', rfl⟩
    · obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      have h1 := X.J.paint.proper i i' y hy.1 ((X.mem_inherited_up θ).1 hv') h
      rw [h1]
    · exfalso
      obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv
      obtain ⟨x, rfl, h1, rfl⟩ := (X.mem_arm_up θ).1 hv'
      rw [colV_arm] at h
      exact X.color_ne h1 ω hy.1 h
    · exfalso
      obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hv'
      obtain ⟨x, rfl, h1, rfl⟩ := (X.mem_arm_up θ).1 hv
      rw [colV_arm] at h
      exact X.color_ne h1 ω hy.1 h.symm
    · rw [colV_arm, colV_arm] at h
      obtain rfl : j = j' := Fin.castSucc_injective _ h
      rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e₀, c, rfl⟩
      · obtain ⟨x, h1, -⟩ := (X.mem_arm_up θ).1 hv
        obtain ⟨x', h2, -⟩ := (X.mem_arm_up θ).1 hv'
        have h3 : (!e) = !e' := by
          have h4 : Pc.kk (!e) = Pc.kk (!e') := congrArg Sigma.fst (h1.symm.trans h2)
          injection h4
        rw [show e = e' by cases e <;> cases e' <;> first | rfl | cases h3]
      · rw [(X.mem_arm_ce θ).1 hv, (X.mem_arm_ce θ).1 hv']

/-! ### Degrees -/

theorem sum_first_later {A : Type*} [AddCommMonoid A] (f : Fin p.d → A) : ∑ j, f j = f 0 + ∑ j : {j : Fin p.d // j ≠ 0}, f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p.d))]
  congr 1
  exact Finset.sum_subtype _ (fun j => by simp) f

theorem sum_names {A : Type*} [AddCommMonoid A] (g : Names p → A) : ∑ i, g i = ∑ i, g (.inl (.inl i)) + ∑ e, ∑ j, g (armName e j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  have h1 : ∀ e, ∑ j, g (armName e j) = g (.inl (.inr e)) + ∑ j : {j : Fin p.d // j ≠ 0}, g (.inr (e, j)) := fun e => by
    rw [sum_first_later, armName_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← armName_later (e, j)]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, Fintype.sum_prod_type]

open Classical in
/-- **Every vertex has degree `d`.** -/
theorem card_act (v : X.V) : (Finset.univ.filter fun i => v ∈ (X.sys θ).act i).card = p.d := by
  rw [Finset.card_filter, sum_names]
  rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e₀, c, rfl⟩
  · have h1 : ∑ i, (if X.up (y, ω) ∈ (X.sys θ).act (.inl (.inl i)) then 1 else 0) = ∑ i, Frame.ind X.J y i := Finset.sum_congr rfl fun i _ => by
      rw [Frame.ind]; exact if_congr (X.mem_inherited_up θ) rfl rfl
    have h0 : (∀ s x, y ≠ X.S.kk s x) → ∑ e, ∑ j, (if X.up (y, ω) ∈ (X.sys θ).act (armName e j) then 1 else 0) = 0 := fun hy =>
      Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => by
        obtain ⟨x, h2, -⟩ := (X.mem_arm_up θ).1 h
        exact hy _ _ h2
    rw [h1]
    rcases X.S.cases_Y y with ⟨i, x, rfl⟩ | ⟨i, s, x, rfl⟩ | ⟨s, x, rfl⟩ | ⟨s, x, rfl⟩
    · rw [h0 fun s x' h => (by cases congrArg Sigma.fst h), Frame.degree_old, add_zero]
    · rw [h0 fun s x' h => (by cases congrArg Sigma.fst h), Frame.degree_xx, add_zero]
    · rw [h0 fun s x' h => (by cases congrArg Sigma.fst h), Frame.degree_ss, add_zero]
    · rw [Frame.degree_kk]
      have h2 : ∑ e, ∑ j, (if X.up (X.S.kk s x, ω) ∈ (X.sys θ).act (armName e j) then 1 else 0) = if x.1 = 0 then 0 else 1 := by
        have h3 : ∀ e j, X.up (X.S.kk s x, ω) ∈ (X.sys θ).act (armName e j) ↔ e = !s ∧ x.1 ≠ 0 ∧ X.ix e (x, ω) = j := fun e j => by
          rw [mem_arm_up]
          constructor
          · rintro ⟨x', h4, h5⟩
            have h6 : Pc.kk s = Pc.kk (!e) := congrArg Sigma.fst h4
            obtain rfl : s = !e := by injection h6
            obtain rfl := (X.S.emb_kk (!e)).inj h4
            exact ⟨(Bool.not_not e).symm, h5⟩
          · rintro ⟨rfl, h5⟩
            exact ⟨x, by rw [Bool.not_not], h5⟩
        rw [Finset.sum_eq_single (!s)]
        · by_cases hx : x.1 = 0
          · rw [ite_eq_left hx]
            exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ((h3 _ _).1 h).2.1 hx
          · rw [ite_eq_right hx, Finset.sum_eq_single (X.ix (!s) (x, ω))]
            · exact ite_eq_left ((h3 _ _).2 ⟨rfl, hx, rfl⟩)
            · exact fun j _ hj => ite_eq_right fun h => hj ((h3 _ _).1 h).2.2.symm
            · exact fun h => (h (Finset.mem_univ _)).elim
        · exact fun e _ he => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => he ((h3 _ _).1 h).1
        · exact fun h => (h (Finset.mem_univ _)).elim
      rw [h2]
      have h4 := p.three_le
      split_ifs <;> omega
  · have h1 : ∑ i, (if X.ce e₀ c ∈ (X.sys θ).act (.inl (.inl i)) then 1 else 0) = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right (X.mem_inherited_ce θ)
    rw [h1, zero_add, Finset.sum_eq_single e₀]
    · rw [Finset.sum_congr rfl fun j _ => ite_eq_left ((X.mem_arm_ce θ).2 rfl)]; simp
    · exact fun e _ he => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => he ((X.mem_arm_ce θ).1 h)
    · exact fun h => (h (Finset.mem_univ _)).elim

end Star

end Paper11
