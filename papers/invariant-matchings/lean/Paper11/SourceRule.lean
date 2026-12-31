import Paper11.RecipeReg
import Paper11.Routes

/-!
# Paper 11: the Borel covers (Section 8.5)

A flow consists of a number `k` of copies, a residue, locally constant loads on the old edges and demands of the terminals. The loads and demands are used over the
infinite marks. Over the finite marks the edges whose mark has the given residue carry `k`, and the demand of a terminal is `k` if the missing mark has this
residue and `0` otherwise. The demand goes from the terminals over the maps of stage 2 and the routes on `S`. The text uses residue zero unless it names another one.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology Filter

/-- The data of the loads over the infinite marks. -/
structure Flow (p : Par) where
  k : ℕ
  res : ZMod p.d
  co : ∀ i, Fin (p.d + 1) → (p.kind i).T → ℕ
  de : ∀ i, (p.kind i).T → ℕ
  co_lc : ∀ i c, IsLocallyConstant (co i c)
  de_lc : ∀ i, IsLocallyConstant (de i)
  co_off : ∀ i (c : (p.kind i).Col) x, x ∉ Kind.act c → co i (c : Fin (p.d + 1)) x = 0
  co_inv : ∀ i (c : (p.kind i).Col) x, x ∈ Kind.act c → co i (c : Fin (p.d + 1)) ((p.spec i).fullTurn c x) = co i (c : Fin (p.d + 1)) x
  de_le : ∀ i, ∀ x ∈ (p.kind i).terminals, de i x ≤ k

namespace Frame

variable {p : Par} {S : Frame p} (F : Flow p)

/-- The test of a mark. -/
noncomputable def _root_.Paper11.Flow.test (m : Mk) : ℕ := resid p.d F.res F.k m

open Classical in
/-- The load of an old edge. -/
noncomputable def _root_.Paper11.Flow.edge (i : Bool) (c : Fin (p.d + 1)) (q : (p.kind i).H) : ℕ :=
  if q ∈ Kind.zset then F.co i c (Kind.forget q) else F.test (Kind.mark q RWord.nil (some c))

open Classical in
/-- The demand of a terminal. -/
noncomputable def _root_.Paper11.Flow.demand (i : Bool) (q : (p.kind i).H) : ℕ :=
  if q ∈ Kind.zset then F.de i (Kind.forget q) else F.test (Kind.mark q RWord.nil none)

theorem _root_.Paper11.Flow.demand_le {i : Bool} {q : (p.kind i).H} (hq : Kind.forget q ∈ (p.kind i).terminals) : F.demand i q ≤ F.k := by
  rw [Flow.demand]
  split_ifs
  · exact F.de_le i _ hq
  · exact resid_le _ _ _ _

/-- The demand that passes through a point of `S`. It is the same along the shift. -/
noncomputable def passing (S : Frame p) : SSpace S.B (p.Qu false) → ℕ
  | ((D.cyc n _, _), _) => F.test (markNo n)
  | ((D.line e j, y), x) => F.de e (S.gInf e (y, (S.B.Λ ^ (-j)) x)).1.1
  | _ => 0

theorem passing_step (u : SSpace S.B (p.Qu false)) : S.passing F (SSpace.step S.B (p.Qu false) u) = S.passing F u := by
  rcases u with ⟨⟨(⟨n, j⟩ | ⟨e, j⟩ | _), y⟩, x⟩
  · rfl
  · have h : (S.B.Λ ^ (-(j + 1))) (S.B.Λ x) = (S.B.Λ ^ (-j)) x := by
      have h1 : S.B.Λ ^ (-j) = S.B.Λ ^ (-(j + 1)) * S.B.Λ := by rw [← zpow_add_one]; congr 1; ring
      rw [h1]; rfl
    change F.de e (S.gInf e (y, (S.B.Λ ^ (-(j + 1))) (S.B.Λ x))).1.1 = F.de e (S.gInf e (y, (S.B.Λ ^ (-j)) x)).1.1
    rw [h]
  · rfl

theorem passing_step_symm (u : SSpace S.B (p.Qu false)) : S.passing F ((SSpace.step S.B (p.Qu false)).symm u) = S.passing F u := by
  rw [← passing_step, Homeomorph.apply_symm_apply]

theorem passing_le (u : SSpace S.B (p.Qu false)) : S.passing F u ≤ F.k := by
  rcases u with ⟨⟨(⟨n, j⟩ | ⟨e, j⟩ | _), y⟩, x⟩
  · exact resid_le _ _ _ _
  · exact F.de_le e _ (S.gInf e (y, (S.B.Λ ^ (-j)) x)).1.2
  · exact Nat.zero_le _

/-- The maps of stage 2 join a point over `γ_e` to a terminal with infinite marks and a point of the cycle `n` to a terminal in the slice `n`. -/
theorem two_cases (J : S.Join) (e : Bool) {u : SSpace S.B (p.Qu false)} {z : p.Th e × S.B.P} (hu : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e))
    (h : J.two.map e (S.ss (!e) u) = S.xx e e z) : (u.1.1 = D.line e 0 ∧ z.1.1 = Kind.inf (S.gInf e (u.1.2, u.2)).1.1) ∨
      ∃ n, u.1.1 = D.cyc n (SSpace.pos e n) ∧ Kind.mark z.1.1 RWord.nil none = markNo n := by
  obtain ⟨⟨v, y⟩, x⟩ := u
  rcases SSpace.mem_sec.1 (SSpace.mem_over.1 hu) with hv | ⟨n, hv⟩
  · obtain rfl : v = D.line e 0 := hv
    have h1 : J.two.map e (S.ss (!e) ((D.line e 0, y), x)) = (S.fJ e).inf (S.gInf e (y, x)) := J.two.inf e (y, x)
    have h2 : S.xx e e z = S.xx e e ((S.termFan e).inf (S.gInf e (y, x))) := h.symm.trans h1
    have h3 := (S.emb_xx e e).inj h2
    exact Or.inl ⟨rfl, by rw [h3]; rfl⟩
  · obtain rfl : v = D.cyc n (SSpace.pos e n) := hv
    have h1 := J.two.slices e n (S.ss (!e) ((D.cyc n (SSpace.pos e n), y), x)) ⟨_, rfl, rfl⟩
    rw [h, fJ_sl] at h1
    obtain ⟨z', hz', h2⟩ := h1
    obtain rfl := (S.emb_xx e e).inj h2
    exact Or.inr ⟨n, rfl, hz'⟩

theorem notMem_zset_of_mark {i : Bool} {q : (p.kind i).H} {n : ℤ} (h : Kind.mark q RWord.nil none = n) : q ∉ Kind.zset := fun h5 =>
  OnePoint.infty_ne_coe n ((h5 RWord.nil none).symm.trans h)

/-- **The demands agree at the maps of stage 2.** -/
theorem demand_passing (J : S.Join) (e : Bool) (u : SSpace S.B (p.Qu false)) (z : p.Th e × S.B.P) (hu : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e))
    (h : J.two.map e (S.ss (!e) u) = S.xx e e z) : F.demand e z.1.1 = S.passing F u := by
  rcases two_cases J e hu h with ⟨h1, h2⟩ | ⟨n, h1, h2⟩
  · obtain ⟨⟨v, y⟩, x⟩ := u
    obtain rfl : v = D.line e 0 := h1
    rw [h2, Flow.demand, ite_eq_left (Kind.inf_mem _), Kind.forget_inf]
    change _ = F.de e (S.gInf e (y, (S.B.Λ ^ (-(0 : ℤ))) x)).1.1
    rw [neg_zero, zpow_zero]; rfl
  · obtain ⟨⟨v, y⟩, x⟩ := u
    obtain rfl : v = D.cyc n (SSpace.pos e n) := h1
    rw [Flow.demand, ite_eq_right (notMem_zset_of_mark h2), h2]; rfl

open Classical in
/-- **The loads of Section 8.5**, with any load on the identity of the layers. -/
noncomputable def flowRecipe (J : S.Join) (κ : Fin (S.L + 1) × S.B.P → ℕ) : Recipe J where
  old i c q := F.edge i c q.1
  dem i q := F.demand i q.1
  mid i q := F.k - F.demand i q.1
  fan i q := F.demand i q.1
  al _ _ := 0
  out _ u := S.passing F u
  stay u := F.k - if D.StayOn u.1.1 then S.passing F u else 0
  go u := if D.GoOn u.1.1 then S.passing F u else 0
  kid := κ
  old_off i c q hq := by
    rw [Flow.edge]
    split_ifs
    · exact F.co_off i c _ hq
    · rw [show Kind.mark q.1 RWord.nil (some c) = OnePoint.infty from q.1.2.off RWord.nil _ fun h => hq (by
        have h1 := (Kind.some_mem_slots.1 h).2
        rwa [RWord.neighbor_nil] at h1)]
      exact resid_infty _ _ _
  old_inv i c q x hq := by
    have h1 : Kind.turnFun c q ∈ Kind.zset ↔ q ∈ Kind.zset := Kind.turnFun_mem_zset
    rw [Flow.edge, Flow.edge]
    by_cases h : q ∈ Kind.zset
    · rw [ite_eq_left h, ite_eq_left (h1.2 h), Kind.forget_turnFun]
      exact F.co_inv i c _ hq
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h'), (Kind.turnFun_of_mem hq).2]
      have h2 : some c ∈ Kind.slots (Kind.forget q) RWord.nil := Kind.some_mem_slots.2 ⟨Kind.pres_nil _, by rw [RWord.neighbor_nil]; exact hq⟩
      have h3 := q.2.edge RWord.nil c h2
      rw [RWord.neighbor_nil] at h3
      rw [RWord.step_nil]; exact congrArg F.test h3
  al_inv _ _ _ := rfl
  fan_inv e u z hu h := demand_passing F J e u z hu h

/-! ### The sums -/

variable (J : S.Join) (κ : Fin (S.L + 1) × S.B.P → ℕ)

/-- At an old vertex with finite marks the sum is `k`. -/
theorem flow_old_fin {i : Bool} {q : (p.kind i).H × S.B.P} (hq : q.1 ∉ Kind.zset) : ∑ n, (flowRecipe F J κ).load n (S.old i q) = F.k := by
  have h1 : ∑ c : Fin (p.d + 1), (flowRecipe F J κ).old i c q = ∑ c : (p.kind i).Col, resid p.d F.res F.k (Kind.mark q.1 RWord.nil (some c)) :=
    Finset.sum_congr rfl fun c _ => ite_eq_right hq
  have h2 := Kind.sum_resid_mark F.res F.k hq
  have h3 : (flowRecipe F J κ).dem i q = resid p.d F.res F.k (Kind.mark q.1 RWord.nil none) := ite_eq_right hq
  by_cases ht : Kind.forget q.1 ∈ (p.kind i).terminals
  · rw [Recipe.sum_old_term _ ht, h1, h3, h2]
  · rw [show Kind.mark q.1 RWord.nil none = OnePoint.infty from q.1.2.off RWord.nil none ht, resid_infty, add_zero] at h2
    rw [Recipe.sum_old_other _ ht, h1, h2]

/-- At a terminal with infinite marks the sum is that of the given load and the demand. -/
theorem flow_old_term {i : Bool} {q : (p.kind i).H × S.B.P} (hq : q.1 ∈ Kind.zset) (ht : Kind.forget q.1 ∈ (p.kind i).terminals) :
    ∑ n, (flowRecipe F J κ).load n (S.old i q) = ∑ c, F.co i c (Kind.forget q.1) + F.de i (Kind.forget q.1) := by
  rw [Recipe.sum_old_term _ ht]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ite_eq_left hq) (ite_eq_left hq)

/-- At a nonterminal with infinite marks the sum is that of the given load. -/
theorem flow_old_other {i : Bool} {q : (p.kind i).H × S.B.P} (hq : q.1 ∈ Kind.zset) (ht : Kind.forget q.1 ∉ (p.kind i).terminals) :
    ∑ n, (flowRecipe F J κ).load n (S.old i q) = ∑ c, F.co i c (Kind.forget q.1) := by
  rw [Recipe.sum_old_other _ ht]
  exact Finset.sum_congr rfl fun c _ => ite_eq_left hq

/-- At the copies of a terminal the sum is `k`. -/
theorem flow_xx (i s : Bool) (z : p.Th i × S.B.P) : ∑ n, (flowRecipe F J κ).load n (S.xx i s z) = F.k := by
  have h1 : F.demand i z.1.1 ≤ F.k := F.demand_le z.1.2
  by_cases hs : s = i
  · subst hs
    rw [Recipe.sum_J]
    exact Nat.sub_add_cancel h1
  · obtain rfl : s = !i := Bool.eq_not.2 hs
    rw [Recipe.sum_R]
    exact Nat.add_sub_of_le h1

theorem route_sum {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : (P ↔ Q ∨ R) ∧ ¬ (Q ∧ R)) {k e : ℕ} (he : e ≤ k) :
    (k - if P then e else 0) + (if Q then e else 0) + (if R then e else 0) = k := by
  by_cases hQ : Q
  · have hR : ¬ R := fun hR => h.2 ⟨hQ, hR⟩
    rw [ite_eq_left (h.1.2 (Or.inl hQ)), ite_eq_left hQ, ite_eq_right hR]; omega
  · by_cases hR : R
    · rw [ite_eq_left (h.1.2 (Or.inr hR)), ite_eq_right hQ, ite_eq_left hR]; omega
    · rw [ite_eq_right fun hP => (h.1.1 hP).elim hQ hR, ite_eq_right hQ, ite_eq_right hR]; omega

/-- On `S` the sum is `k`. -/
theorem flow_ss (s : Bool) (u : SSpace S.B (p.Qu false)) : ∑ n, (flowRecipe F J κ).load n (S.ss s u) = F.k := by
  classical
  have h1 := passing_le F u
  rw [Recipe.sum_S, Recipe.load_two]
  cases s
  · have h2 := D.stay_zero u.1.1
    have h3 : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!false)) ↔ u.1.1 ∈ D.A 1 := SSpace.mem_over
    change (F.k - if D.StayOn u.1.1 then S.passing F u else 0) + (if D.GoOn u.1.1 then S.passing F u else 0) +
      (if u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!false)) then S.passing F u else 0) = F.k
    exact route_sum (by rw [h3]; exact h2) h1
  · have h2 := D.stay_one u.1.1
    have h3 : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!true)) ↔ u.1.1 ∈ D.A 0 := SSpace.mem_over
    change (F.k - if D.StayOn u.1.1 then S.passing F u else 0) +
      (if D.GoOn ((SSpace.step S.B (p.Qu false)).symm u).1.1 then S.passing F ((SSpace.step S.B (p.Qu false)).symm u) else 0) +
      (if u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!true)) then S.passing F u else 0) = F.k
    rw [passing_step_symm]
    exact route_sum (by rw [h3]; exact h2) h1

/-- On the layers the sum is the given load of the identity. -/
theorem flow_kk (s : Bool) (q : Fin (S.L + 1) × S.B.P) : ∑ n, (flowRecipe F J κ).load n (S.kk s q) = κ q := Recipe.sum_K _ s q

end Frame

end Paper11
