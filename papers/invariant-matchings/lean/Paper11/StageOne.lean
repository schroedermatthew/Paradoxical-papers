import Paper11.Lines
import Paper11.Totals
import Paper11.TreeSystem

/-!
# Paper 11, stage 1 of the construction of `Y` (Sections 7.4 and 9.2)

The edges of stage 1 are the old edges, the edges from a terminal to its copy in `R`, the first map between `R` and `J`, and two maps between the copies of `S`
and between the copies of the layers, the identity and a step. The step on `S` is `T₂`. The step on the layers goes to the next layer, and from the last layer
to the first by `Λ`; with one layer it is `Λ`.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- The names of the edges of stage 1. -/
inductive N1 (p : Par)
  | old (i : Bool) (c : (p.kind i).Col)
  | term (i : Bool)
  | rj (i : Bool)
  | ss (b : Bool)
  | kk (b : Bool)

/-- The names of stage 1 as a sum. -/
def N1.equiv (p : Par) : ((Σ i, (p.kind i).Col) ⊕ (Bool ⊕ Bool)) ⊕ (Bool ⊕ Bool) ≃ N1 p where
  toFun
    | .inl (.inl ⟨i, c⟩) => .old i c
    | .inl (.inr (.inl i)) => .term i
    | .inl (.inr (.inr i)) => .rj i
    | .inr (.inl b) => .ss b
    | .inr (.inr b) => .kk b
  invFun
    | .old i c => .inl (.inl ⟨i, c⟩)
    | .term i => .inl (.inr (.inl i))
    | .rj i => .inl (.inr (.inr i))
    | .ss b => .inr (.inl b)
    | .kk b => .inr (.inr b)
  left_inv := by rintro ((⟨i, c⟩ | (i | i)) | (b | b)) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance (p : Par) : Fintype (N1 p) := Fintype.ofEquiv _ (N1.equiv p)

namespace Frame

variable {p : Par} (S : Frame p)

/-! ### The step on the layers -/

theorem last_add_one : (Fin.last S.L + 1 : Fin (S.L + 1)) = 0 := Fin.last_add_one S.L

theorem add_one_eq_zero {l : Fin (S.L + 1)} : l + 1 = 0 ↔ l = Fin.last S.L :=
  ⟨fun h => add_right_cancel (h.trans S.last_add_one.symm), fun h => h ▸ S.last_add_one⟩

/-- **The step on the layers** (Section 9.2). -/
noncomputable def turnK : Fin (S.L + 1) × S.B.P ≃ₜ Fin (S.L + 1) × S.B.P where
  toFun q := (q.1 + 1, if q.1 = Fin.last S.L then S.B.Λ q.2 else q.2)
  invFun q := (q.1 - 1, if q.1 = 0 then S.B.Λ.symm q.2 else q.2)
  left_inv := fun ⟨l, x⟩ => by
    change (l + 1 - 1, if l + 1 = 0 then S.B.Λ.symm (if l = Fin.last S.L then S.B.Λ x else x) else if l = Fin.last S.L then S.B.Λ x else x) = (l, x)
    rw [add_sub_cancel_right]
    by_cases h : l = Fin.last S.L
    · rw [ite_eq_left h, ite_eq_left (S.add_one_eq_zero.2 h), Homeomorph.symm_apply_apply]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (S.add_one_eq_zero.1 h')]
  right_inv := fun ⟨l, x⟩ => by
    have h1 : l - 1 = Fin.last S.L ↔ l = 0 := by rw [← S.add_one_eq_zero, sub_add_cancel]
    change (l - 1 + 1, if l - 1 = Fin.last S.L then S.B.Λ (if l = 0 then S.B.Λ.symm x else x) else if l = 0 then S.B.Λ.symm x else x) = (l, x)
    rw [sub_add_cancel]
    by_cases h : l = 0
    · rw [ite_eq_left h, ite_eq_left (h1.2 h), Homeomorph.apply_symm_apply]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun l => ?_
    by_cases h : l = Fin.last S.L
    · simp only [h, ite_true]; exact continuous_const.prodMk S.B.Λ.continuous
    · simp only [h, ite_false]; exact continuous_const.prodMk continuous_id
  continuous_invFun := by
    refine continuous_prod_of_discrete_left.2 fun l => ?_
    by_cases h : l = 0
    · simp only [h, ite_true]; exact continuous_const.prodMk S.B.Λ.symm.continuous
    · simp only [h, ite_false]; exact continuous_const.prodMk continuous_id

theorem turnK_last (x : S.B.P) : S.turnK (Fin.last S.L, x) = (0, S.B.Λ x) := by
  change (Fin.last S.L + 1, if Fin.last S.L = Fin.last S.L then S.B.Λ x else x) = _
  rw [ite_eq_left rfl, S.last_add_one]

theorem turnK_of_ne {l : Fin (S.L + 1)} (h : l ≠ Fin.last S.L) (x : S.B.P) : S.turnK (l, x) = (l + 1, x) := by
  change (l + 1, if l = Fin.last S.L then S.B.Λ x else x) = _
  rw [ite_eq_right h]

theorem turnK_iterate (k : ℕ) (hk : k ≤ S.L) (x : S.B.P) : S.turnK^[k] (0, x) = (⟨k, Nat.lt_succ_of_le hk⟩, x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), turnK_of_ne _ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    refine Prod.ext (Fin.ext ?_) rfl
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]

/-- The step taken `L + 1` times is `Λ` on each layer. -/
theorem turnK_round (l : Fin (S.L + 1)) (x : S.B.P) : S.turnK^[S.L + 1] (l, x) = (l, S.B.Λ x) := by
  have h1 : S.turnK^[S.L + 1] (0, x) = (0, S.B.Λ x) := by
    rw [iterate_succ_apply', S.turnK_iterate S.L le_rfl]; exact S.turnK_last x
  have h2 : ∀ y, S.turnK^[l.1] (0, y) = (l, y) := fun y => S.turnK_iterate l.1 (Nat.le_of_lt_succ l.2) y
  rw [← h2 x, ← iterate_add_apply, add_comm (S.L + 1) l.1, iterate_add_apply, h1, h2]

theorem turnK_no_periodic (q : Fin (S.L + 1) × S.B.P) {n : ℕ} (hn : 0 < n) : S.turnK^[n] q ≠ q := fun h => by
  obtain ⟨l, x⟩ := q
  have h1 : ∀ m : ℕ, S.turnK^[(S.L + 1) * m] (l, x) = (l, S.B.Λ^[m] x) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, add_comm ((S.L + 1) * m), iterate_add_apply, ih, turnK_round, iterate_succ_apply']
  have h2 : S.turnK^[(S.L + 1) * n] (l, x) = (l, x) := by rw [mul_comm, iterate_mul]; exact iterate_fixed h _
  exact S.B.no_periodic hn (congrArg Prod.snd ((h1 n).symm.trans h2))

/-- The pair on the layers is invariant under the step. -/
theorem kkPair_turnK {U : Set (Fin (S.L + 1) × S.B.P)} (hU : IsClopen U) : S.kkPair (S.turnK ⁻¹' U) = S.kkPair U := by
  change ∑ l, S.layerPair (Prod.mk l ⁻¹' (S.turnK ⁻¹' U)) = ∑ l, S.layerPair (Prod.mk l ⁻¹' U)
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (S.L + 1))) fun l => S.layerPair (Prod.mk l ⁻¹' U)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : IsClopen (Prod.mk (l + 1) ⁻¹' U : Set S.B.P) := hU.preimage (Continuous.prodMk_right _)
  by_cases h : l = Fin.last S.L
  · have h2 : Prod.mk l ⁻¹' (S.turnK ⁻¹' U) = S.B.Λ ⁻¹' (Prod.mk (l + 1) ⁻¹' U) := by
      ext x
      change S.turnK (l, x) ∈ U ↔ (l + 1, S.B.Λ x) ∈ U
      rw [h, turnK_last, S.last_add_one]
    rw [h2]
    exact Prod.ext (congrArg (fun r => (bracket p.d : S.B.K) * r) (S.B.ν_inv _ h1)) (S.B.μ_inv _ _ h1)
  · have h2 : Prod.mk l ⁻¹' (S.turnK ⁻¹' U) = Prod.mk (l + 1) ⁻¹' U := by
      ext x
      change S.turnK (l, x) ∈ U ↔ (l + 1, x) ∈ U
      rw [turnK_of_ne _ h]
    rw [h2]; rfl

/-! ### The edges -/

/-- The maps between the copies of `S`: the identity and `T₂`. -/
noncomputable def turnS (b : Bool) : SSpace S.B (p.Qu false) ≃ₜ SSpace S.B (p.Qu false) := if b then SSpace.step S.B (p.Qu false) else Homeomorph.refl _

/-- The maps between the copies of the layers: the identity and the step. -/
noncomputable def stepK (b : Bool) : Fin (S.L + 1) × S.B.P ≃ₜ Fin (S.L + 1) × S.B.P := if b then S.turnK else Homeomorph.refl _

theorem emb_ss' (b : Bool) : ClopenEmb (S.ss true ∘ S.turnS b) := (S.emb_ss true).comp (ClopenEmb.of_homeo _)
theorem emb_kk' (b : Bool) : ClopenEmb (S.kk true ∘ S.stepK b) := (S.emb_kk true).comp (ClopenEmb.of_homeo _)
theorem emb_term (i : Bool) : ClopenEmb (S.old i ∘ S.incl i) := (S.emb_old i).comp (S.emb_incl i)

theorem range_ss' (b : Bool) : range (S.ss true ∘ S.turnS b) = range (S.ss true) := (S.turnS b).surjective.range_comp _
theorem range_kk' (b : Bool) : range (S.kk true ∘ S.stepK b) = range (S.kk true) := (S.stepK b).surjective.range_comp _

theorem term_ne (i s : Bool) (z z' : p.Th i × S.B.P) : (S.old i ∘ S.incl i) z ≠ S.xx i s z' := fun h => by cases congrArg Sigma.fst h
theorem xx_ne (i : Bool) (z z' : p.Th i × S.B.P) : S.xx i (!i) z ≠ S.xx i i z' := fun h => by
  have h1 : Pc.xx i (!i) = Pc.xx i i := congrArg Sigma.fst h
  injection h1 with _ h2
  cases i <;> cases h2
theorem ss_ne (b : Bool) (z z' : SSpace S.B (p.Qu false)) : S.ss false z ≠ (S.ss true ∘ S.turnS b) z' := fun h => by cases congrArg Sigma.fst h
theorem kk_ne (b : Bool) (z z' : Fin (S.L + 1) × S.B.P) : S.kk false z ≠ (S.kk true ∘ S.stepK b) z' := fun h => by cases congrArg Sigma.fst h

theorem swap_term (i : Bool) : IsSwap (range (S.old i ∘ S.incl i)) (range (S.xx i (!i))) (link (S.old i ∘ S.incl i) (S.xx i (!i))) :=
  isSwap_link (S.emb_term i) (S.emb_xx i _) (S.term_ne i _)
theorem swap_rj (i : Bool) : IsSwap (range (S.xx i (!i))) (range (S.xx i i)) (link (S.xx i (!i)) (S.xx i i)) :=
  isSwap_link (S.emb_xx i _) (S.emb_xx i _) (S.xx_ne i)
theorem swap_ss (b : Bool) : IsSwap (range (S.ss false)) (range (S.ss true ∘ S.turnS b)) (link (S.ss false) (S.ss true ∘ S.turnS b)) :=
  isSwap_link (S.emb_ss _) (S.emb_ss' b) (S.ss_ne b)
theorem swap_kk (b : Bool) : IsSwap (range (S.kk false)) (range (S.kk true ∘ S.stepK b)) (link (S.kk false) (S.kk true ∘ S.stepK b)) :=
  isSwap_link (S.emb_kk _) (S.emb_kk' b) (S.kk_ne b)

/-- **The edges of stage 1.** -/
noncomputable def one : Sys (N1 p) S.Y where
  act
    | .old i c => S.old i '' {x | Kind.forget x.1 ∈ Kind.act c}
    | .term i => range (S.old i ∘ S.incl i) ∪ range (S.xx i (!i))
    | .rj i => range (S.xx i (!i)) ∪ range (S.xx i i)
    | .ss b => range (S.ss false) ∪ range (S.ss true ∘ S.turnS b)
    | .kk b => range (S.kk false) ∪ range (S.kk true ∘ S.stepK b)
  t
    | .old i c => extendBy (S.old i) (Prod.map (Kind.turnFun c) id)
    | .term i => link (S.old i ∘ S.incl i) (S.xx i (!i))
    | .rj i => link (S.xx i (!i)) (S.xx i i)
    | .ss b => link (S.ss false) (S.ss true ∘ S.turnS b)
    | .kk b => link (S.kk false) (S.kk true ∘ S.stepK b)
  inv
    | .old i c => isInv_extendBy (S.emb_old i).inj
        ⟨fun x => Prod.ext ((p.kind i).old.inv c |>.invol x.1) rfl, fun x hx => ((p.kind i).old.inv c).maps x.1 hx,
          fun x hx => Prod.ext (((p.kind i).old.inv c).off x.1 hx) rfl⟩
    | .term i => (S.swap_term i).isInv
    | .rj i => (S.swap_rj i).isInv
    | .ss b => (S.swap_ss b).isInv
    | .kk b => (S.swap_kk b).isInv

theorem top_one : S.one.Top where
  clopen
    | .old i c => (S.emb_old i).isClopen_image ((Kind.isClopen_act c).preimage (Kind.continuous_forget.comp continuous_fst))
    | .term i => (S.emb_term i).isClopen_range.union (S.emb_xx i _).isClopen_range
    | .rj i => (S.emb_xx i _).isClopen_range.union (S.emb_xx i _).isClopen_range
    | .ss b => (S.emb_ss _).isClopen_range.union (S.emb_ss' b).isClopen_range
    | .kk b => (S.emb_kk _).isClopen_range.union (S.emb_kk' b).isClopen_range
  cont
    | .old i c => continuous_extendBy (S.emb_old i) ((Kind.continuous_turnFun c).prodMap continuous_id)
    | .term i => (S.swap_term i).cont
    | .rj i => (S.swap_rj i).cont
    | .ss b => (S.swap_ss b).cont
    | .kk b => (S.swap_kk b).cont

/-! ### Where the edges lead -/

theorem one_old (i : Bool) (c : (p.kind i).Col) (q : (p.kind i).H) (x : S.B.P) : S.one.t (.old i c) (S.old i (q, x)) = S.old i (Kind.turnFun c q, x) :=
  extendBy_apply (S.emb_old i).inj _ _
theorem one_term (i : Bool) (q : p.Th i) (x : S.B.P) : S.one.t (.term i) (S.old i (q.1, x)) = S.xx i (!i) (q, x) :=
  link_left (S.emb_term i).inj (q, x)
theorem one_term' (i : Bool) (q : p.Th i) (x : S.B.P) : S.one.t (.term i) (S.xx i (!i) (q, x)) = S.old i (q.1, x) :=
  link_right (S.emb_xx i _).inj (S.term_ne i _) (q, x)
theorem one_rj (i : Bool) (z : p.Th i × S.B.P) : S.one.t (.rj i) (S.xx i (!i) z) = S.xx i i z := link_left (S.emb_xx i _).inj z
theorem one_rj' (i : Bool) (z : p.Th i × S.B.P) : S.one.t (.rj i) (S.xx i i z) = S.xx i (!i) z := link_right (S.emb_xx i _).inj (S.xx_ne i) z
theorem one_ss (b : Bool) (u : SSpace S.B (p.Qu false)) : S.one.t (.ss b) (S.ss false u) = S.ss true (S.turnS b u) := link_left (S.emb_ss _).inj u
theorem one_ss' (b : Bool) (u : SSpace S.B (p.Qu false)) : S.one.t (.ss b) (S.ss true u) = S.ss false ((S.turnS b).symm u) := by
  have h := link_right (S.emb_ss' b).inj (S.ss_ne b) ((S.turnS b).symm u)
  rwa [comp_apply, Homeomorph.apply_symm_apply] at h
theorem one_kk (b : Bool) (u : Fin (S.L + 1) × S.B.P) : S.one.t (.kk b) (S.kk false u) = S.kk true (S.stepK b u) := link_left (S.emb_kk _).inj u
theorem one_kk' (b : Bool) (u : Fin (S.L + 1) × S.B.P) : S.one.t (.kk b) (S.kk true u) = S.kk false ((S.stepK b).symm u) := by
  have h := link_right (S.emb_kk' b).inj (S.kk_ne b) ((S.stepK b).symm u)
  rwa [comp_apply, Homeomorph.apply_symm_apply] at h

/-! ### The edges at a vertex -/

theorem act_old {i : Bool} {q : (p.kind i).H × S.B.P} {n : N1 p} : S.old i q ∈ S.one.act n ↔
    (∃ c, n = .old i c ∧ Kind.forget q.1 ∈ Kind.act c) ∨ (n = .term i ∧ Kind.forget q.1 ∈ (p.kind i).terminals) := by
  match n with
  | .old j c =>
    constructor
    · rintro ⟨q', hq', h⟩
      obtain rfl : j = i := by injection congrArg Sigma.fst h
      exact Or.inl ⟨c, rfl, (S.emb_old j).inj h ▸ hq'⟩
    · rintro (⟨c', h, h'⟩ | ⟨h, -⟩)
      · cases h; exact ⟨q, h', rfl⟩
      · cases h
  | .term j =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩)
      · obtain rfl : j = i := by injection congrArg Sigma.fst h
        exact Or.inr ⟨rfl, (S.emb_old j).inj h ▸ z.1.2⟩
      · cases congrArg Sigma.fst h
    · rintro (⟨c', h, -⟩ | ⟨h, h'⟩)
      · cases h
      · cases h; exact Or.inl ⟨(⟨q.1, h'⟩, q.2), rfl⟩
  | .rj j =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h
  | .ss b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h
  | .kk b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨c', h, -⟩ | ⟨h, -⟩) <;> cases h

theorem act_xx {i s : Bool} {z : p.Th i × S.B.P} {n : N1 p} : S.xx i s z ∈ S.one.act n ↔ (n = .term i ∧ s = !i) ∨ n = .rj i := by
  match n with
  | .old j c =>
    refine ⟨?_, ?_⟩
    · rintro ⟨z, -, h⟩; cases congrArg Sigma.fst h
    · rintro (⟨h, -⟩ | h) <;> cases h
  | .term j =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩)
      · cases congrArg Sigma.fst h
      · have h1 : Pc.xx j (!j) = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨h, rfl⟩ | h)
      · cases h; exact Or.inr ⟨z, rfl⟩
      · cases h
  | .rj j =>
    constructor
    · rintro (⟨z, h⟩ | ⟨z, h⟩)
      · have h1 : Pc.xx j (!j) = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inr rfl
      · have h1 : Pc.xx j j = Pc.xx i s := congrArg Sigma.fst h
        cases h1; exact Or.inr rfl
    · rintro (⟨h, -⟩ | h)
      · cases h
      · cases h
        by_cases hs : s = i
        · subst hs; exact Or.inr ⟨z, rfl⟩
        · obtain rfl : s = !i := by cases s <;> cases i <;> simp_all
          exact Or.inl ⟨z, rfl⟩
  | .ss b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨h, -⟩ | h) <;> cases h
  | .kk b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro (⟨h, -⟩ | h) <;> cases h

theorem act_ss {s : Bool} {u : SSpace S.B (p.Qu false)} {n : N1 p} : S.ss s u ∈ S.one.act n ↔ ∃ b, n = .ss b := by
  match n with
  | .old j c =>
    refine ⟨?_, ?_⟩
    · rintro ⟨z, -, h⟩; cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .term j =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .rj j =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .ss b =>
    refine ⟨fun _ => ⟨b, rfl⟩, fun _ => ?_⟩
    change _ ∈ range _ ∪ range _
    rw [range_ss']
    cases s
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  | .kk b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h

theorem act_kk {s : Bool} {u : Fin (S.L + 1) × S.B.P} {n : N1 p} : S.kk s u ∈ S.one.act n ↔ ∃ b, n = .kk b := by
  match n with
  | .old j c =>
    refine ⟨?_, ?_⟩
    · rintro ⟨z, -, h⟩; cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .term j =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .rj j =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .ss b =>
    refine ⟨?_, ?_⟩
    · rintro (⟨z, h⟩ | ⟨z, h⟩) <;> cases congrArg Sigma.fst h
    · rintro ⟨b, h⟩; cases h
  | .kk b =>
    refine ⟨fun _ => ⟨b, rfl⟩, fun _ => ?_⟩
    change _ ∈ range _ ∪ range _
    rw [range_kk']
    cases s
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩

end Frame

end Paper11
