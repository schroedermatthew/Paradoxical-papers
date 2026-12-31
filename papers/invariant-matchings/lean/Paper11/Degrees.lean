import Paper11.JoinGraph

/-!
# Paper 11: the degrees of the joined forest (Sections 8.1 and 9.2)

Every vertex has degree `d`, except that the vertices of the extra layers have degree `d - 1`.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} {S : Frame p} (J : S.Join)

open Classical in
/-- The indicator of the edges at a vertex. -/
noncomputable def ind (y : S.Y) (n : NN p) : ℕ := if y ∈ J.sys.act n then 1 else 0

theorem ind_of_mem {y : S.Y} {n : NN p} (h : y ∈ J.sys.act n) : ind J y n = 1 := ite_eq_left h
theorem ind_of_notMem {y : S.Y} {n : NN p} (h : y ∉ J.sys.act n) : ind J y n = 0 := ite_eq_right h

/-- The number of the edges at an old vertex. -/
theorem degree_old {i : Bool} (q : (p.kind i).H × S.B.P) : ∑ n, ind J (S.old i q) n = p.d := by
  classical
  rw [J.sum_at_old fun n hn => ind_of_notMem J hn]
  have h1 : (Kind.slots (Kind.forget q.1) RWord.nil).card = p.d := Kind.card_slots (Kind.pres_nil _)
  have h2 : ∑ s : Option (p.kind i).Col, (if s ∈ Kind.slots (Kind.forget q.1) RWord.nil then 1 else 0) = p.d := by
    refine Eq.trans ?_ h1
    rw [Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Fintype.sum_option, add_comm] at h2
  refine Eq.trans ?_ h2
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_) ?_
  · refine if_congr ?_ rfl rfl
    refine Iff.trans (S.act_old (n := .old i c)) ?_
    rw [Kind.some_mem_slots]
    have h3 : Kind.Pres (Kind.forget q.1) (RWord.nil.neighbor c) ↔ Kind.forget q.1 ∈ Kind.act c := by rw [RWord.neighbor_nil]; rfl
    constructor
    · rintro (⟨c', h, h'⟩ | ⟨h, -⟩)
      · cases h; exact ⟨Kind.pres_nil _, h3.2 h'⟩
      · cases h
    · rintro ⟨-, h⟩; exact Or.inl ⟨c, rfl, h3.1 h⟩
  · refine if_congr ?_ rfl rfl
    refine Iff.trans (S.act_old (n := .term i)) ?_
    constructor
    · rintro (⟨c', h, -⟩ | ⟨-, h⟩)
      · cases h
      · exact h
    · exact fun h => Or.inr ⟨rfl, h⟩

theorem degree_xx {i s : Bool} (z : p.Th i × S.B.P) : ∑ n, ind J (S.xx i s z) n = p.d := by
  have hd := p.three_le
  have hr : ∀ j, ind J (S.xx i s z) (.inr (.rj i j)) = 1 := fun j => ind_of_mem J (J.act3_xx.2 (Or.inl ⟨j, rfl⟩))
  have hr0 : ind J (S.xx i s z) (.inl (.inl (.rj i))) = 1 := ind_of_mem J (S.act_xx.2 (Or.inr rfl))
  by_cases hs : s = i
  · subst hs
    rw [J.sum_at_J fun n hn => ind_of_notMem J hn, hr0, Finset.sum_congr rfl fun j _ => hr j, ind_of_mem J (n := .inl (.inr s)) (J.act2_xx.2 ⟨rfl, rfl⟩),
      ind_of_mem J (n := .inr .al) (J.act3_xx.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · obtain rfl : s = !i := Bool.eq_not.2 hs
    rw [J.sum_at_R fun n hn => ind_of_notMem J hn, hr0, Finset.sum_congr rfl fun j _ => hr j,
      ind_of_mem J (n := .inl (.inl (.term i))) (S.act_xx.2 (Or.inl ⟨rfl, rfl⟩)), ind_of_mem J (n := .inr (.rs i)) (J.act3_xx.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- At each vertex of `S^s` exactly one joining edge is present. -/
theorem joining_one (s : Bool) (u : SSpace S.B (p.Qu false)) :
    ind J (S.ss s u) (.inl (.inr (!s))) + (ind J (S.ss s u) (.inr (.rs s)) + ind J (S.ss s u) (.inr (.ks s))) = 1 := by
  obtain ⟨h1, h2, h3⟩ := sec_ne s
  have hf : S.ss s u ∈ J.sys.act (.inl (.inr (!s))) ↔ D.kind u.1.1 = SSpace.sec (!s) := by
    refine J.act2_ss.trans ?_
    rw [Bool.not_not, SSpace.mem_over]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hr : S.ss s u ∈ J.sys.act (.inr (.rs s)) ↔ D.kind u.1.1 = SSpace.sec s := by
    refine J.act3_ss.trans ?_
    rw [SSpace.mem_over]
    constructor
    · rintro (⟨j, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · cases h
      · exact h
      · cases h
    · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
  have hk : S.ss s u ∈ J.sys.act (.inr (.ks s)) ↔ D.kind u.1.1 = 2 := by
    refine J.act3_ss.trans ?_
    rw [SSpace.mem_over (e := 2)]
    constructor
    · rintro (⟨j, h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · cases h
      · cases h
      · exact h
    · exact fun h => Or.inr (Or.inr ⟨rfl, h⟩)
  have hall : ∀ e : Fin 3, e = SSpace.sec (!s) ∨ e = SSpace.sec s ∨ e = 2 := by cases s <;> decide
  rcases hall (D.kind u.1.1) with h | h | h
  · rw [ind_of_mem J (hf.2 h), ind_of_notMem J fun h' => h1 (h.symm.trans (hr.1 h')), ind_of_notMem J fun h' => h3 (h.symm.trans (hk.1 h'))]
  · rw [ind_of_notMem J fun h' => h1 ((hf.1 h').symm.trans h), ind_of_mem J (hr.2 h), ind_of_notMem J fun h' => h2 (h.symm.trans (hk.1 h'))]
  · rw [ind_of_notMem J fun h' => h3 ((hf.1 h').symm.trans h), ind_of_notMem J fun h' => h2 ((hr.1 h').symm.trans h), ind_of_mem J (hk.2 h)]

theorem degree_ss (s : Bool) (u : SSpace S.B (p.Qu false)) : ∑ n, ind J (S.ss s u) n = p.d := by
  have hd := p.three_le
  rw [J.sum_at_S fun n hn => ind_of_notMem J hn, add_assoc, joining_one, Finset.sum_congr rfl fun b _ => ind_of_mem J (n := .inl (.inl (.ss b))) (S.act_ss.2 ⟨b, rfl⟩),
    Finset.sum_congr rfl fun j _ => ind_of_mem J (n := .inr (.ss j)) (J.act3_ss.2 (Or.inl ⟨j, rfl⟩))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_one]
  omega

/-- The edges at a point of the layer 0, and at a point of an extra layer without the arms. -/
theorem degree_kk (s : Bool) (q : Fin (S.L + 1) × S.B.P) : ∑ n, ind J (S.kk s q) n = p.d - 1 + if q.1 = 0 then 1 else 0 := by
  have hd := p.three_le
  have hk : ind J (S.kk s q) (.inr (.ks (!s))) = if q.1 = 0 then 1 else 0 := by
    split_ifs with h
    · exact ind_of_mem J (J.act3_kk.2 (Or.inr ⟨rfl, h⟩))
    · refine ind_of_notMem J fun h' => ?_
      rcases J.act3_kk.1 h' with ⟨j, h1⟩ | ⟨-, h1⟩
      · cases h1
      · exact h h1
  rw [J.sum_at_K fun n hn => ind_of_notMem J hn, hk, Finset.sum_congr rfl fun b _ => ind_of_mem J (n := .inl (.inl (.kk b))) (S.act_kk.2 ⟨b, rfl⟩),
    Finset.sum_congr rfl fun j _ => ind_of_mem J (n := .inr (.kk j)) (J.act3_kk.2 (Or.inl ⟨j, rfl⟩))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_one]
  omega

open Classical in
theorem card_act (y : S.Y) : (Finset.univ.filter fun n => y ∈ J.sys.act n).card = ∑ n, ind J y n := by
  rw [Finset.card_filter]; rfl

/-- **The colored graph of Section 7.** -/
noncomputable def Join.graph {S : Frame p} (J : S.Join) : ColorGraph S.Y (Fin (p.d + 1)) := J.paint.graph J.top J.forest'

theorem Join.isForest {S : Frame p} (J : S.Join) : J.graph.IsForest := J.paint.isForest J.top J.forest'

open Classical in
/-- With one layer every vertex has `d` edges. -/
theorem Join.card_act_one {S : Frame p} (J : S.Join) (hL : S.L = 0) (y : S.Y) : (Finset.univ.filter fun n => y ∈ J.sys.act n).card = p.d := by
  rw [card_act]
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩
  · exact degree_old J q
  · exact degree_xx J q
  · exact degree_ss J s u
  · have h1 : q.1 = 0 := Fin.ext (by have := q.1.2; rw [Fin.val_zero]; omega)
    have hd := p.three_le
    rw [degree_kk, ite_eq_left h1]; omega

/-- **Section 8.1.** With one layer the graph is `d`-regular. -/
theorem Join.regular {S : Frame p} (J : S.Join) (hL : S.L = 0) : J.graph.Regular p.d := J.paint.regular J.top J.forest' (J.card_act_one hL)

/-- The vertex space is a Cantor space. -/
theorem isCantor_Y (S : Frame p) : IsCantor S.Y := by
  refine isCantor_of ⟨S.kk false (0, S.p₀)⟩ fun y hy => ?_
  have h1 : ∀ a (x : S.Car a), IsOpen ({(⟨a, x⟩ : S.Y)} : Set S.Y) → IsOpen ({x} : Set (S.Car a)) := fun a x h => by
    have h2 := h.preimage (continuous_sigmaMk (σ := S.Car) (i := a))
    rwa [show Sigma.mk a ⁻¹' {(⟨a, x⟩ : S.Y)} = {x} from Set.ext fun x' => ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg _ h⟩] at h2
  rcases y with ⟨a, x⟩
  have h2 := h1 a x hy
  match a with
  | .old _ => exact not_isOpen_prod_right S.B.cantor.noIsolated x h2
  | .xx _ _ => exact not_isOpen_prod_right S.B.cantor.noIsolated x h2
  | .ss _ => exact not_isOpen_prod_right S.B.cantor.noIsolated x h2
  | .kk _ => exact not_isOpen_prod_right S.B.cantor.noIsolated x h2

end Frame

end Paper11
