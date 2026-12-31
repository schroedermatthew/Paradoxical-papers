import Paper11.Recipe
import Paper11.Relative

/-!
# Paper 11: regular data give a regular load, and the clopen loads (Section 8.3)

A zone is a part of the vertex space that contains the copies of a terminal together with the terminal and both copies of a point of `S`. If the data of a load are
locally constant on a zone with its relative topology, then the load has this property.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} {S : Frame p} {J : S.Join}

/-- A part of the vertex space that is given by parts of the old spaces, of `S` and of the layers. -/
structure Zone (S : Frame p) where
  old : ∀ i, Set ((p.kind i).H × S.B.P)
  ss : Set (SSpace S.B (p.Qu false))
  kk : Set (Fin (S.L + 1) × S.B.P)
  step : ∀ u, SSpace.step S.B (p.Qu false) u ∈ ss ↔ u ∈ ss

/-- The points of a zone. -/
def Zone.set (z : Zone S) : Set S.Y := {y | match y with
  | ⟨.old i, q⟩ => q ∈ z.old i
  | ⟨.xx i _, q⟩ => S.incl i q ∈ z.old i
  | ⟨.ss _, u⟩ => u ∈ z.ss
  | ⟨.kk _, q⟩ => q ∈ z.kk}

theorem Zone.mem_old {z : Zone S} {i : Bool} {q : (p.kind i).H × S.B.P} : S.old i q ∈ z.set ↔ q ∈ z.old i := Iff.rfl
theorem Zone.mem_xx {z : Zone S} {i s : Bool} {q : p.Th i × S.B.P} : S.xx i s q ∈ z.set ↔ S.incl i q ∈ z.old i := Iff.rfl
theorem Zone.mem_ss {z : Zone S} {s : Bool} {u : SSpace S.B (p.Qu false)} : S.ss s u ∈ z.set ↔ u ∈ z.ss := Iff.rfl
theorem Zone.mem_kk {z : Zone S} {s : Bool} {q : Fin (S.L + 1) × S.B.P} : S.kk s q ∈ z.set ↔ q ∈ z.kk := Iff.rfl

/-- The whole space. -/
def Zone.all (S : Frame p) : Zone S := ⟨fun _ => univ, univ, univ, fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩⟩

theorem Zone.all_set : (Zone.all S).set = univ := eq_univ_of_forall fun y => by
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩ <;> exact trivial

namespace Recipe

/-- The data are locally constant on the zone. -/
structure IsReg (r : Recipe J) (z : Zone S) : Prop where
  old : ∀ i a, RelLC (z.old i) (r.old i a)
  dem : ∀ i, RelLC (z.old i) (r.dem i)
  mid : ∀ i, RelLC (z.old i) (r.mid i)
  fan : ∀ i, RelLC (z.old i) (r.fan i)
  al : ∀ i, RelLC (z.old i) (r.al i)
  out : ∀ e, RelLC z.ss (r.out e)
  stay : RelLC z.ss r.stay
  go : RelLC z.ss r.go
  kid : RelLC z.kk r.kid

variable {r : Recipe J} {z : Zone S}

/-- **Regular data give a regular load.** -/
theorem reg_load (h : r.IsReg z) : ∀ n, RelLC z.set (r.load n)
  | .inl (.inl (.old i a)) => RelLC.sigma fun
    | .old j => (h.old j _).and
    | .xx _ _ => RelLC.const 0
    | .ss _ => RelLC.const 0
    | .kk _ => RelLC.const 0
  | .inl (.inl (.term i)) => RelLC.sigma fun
    | .old j => by
      classical
      have h1 : IsClopen {q : (p.kind j).H × S.B.P | j = i ∧ Kind.forget q.1 ∈ (p.kind j).terminals} := by
        by_cases hj : j = i
        · simp only [hj, true_and]
          exact Kind.isClopen_terminals.preimage (Kind.continuous_forget.comp continuous_fst)
        · simp only [hj, false_and]
          exact isClopen_empty
      exact ((h.dem j).ite h1).congr fun q _ => by change (if _ then _ else _) = _; congr 1
    | .xx j _ => ((h.dem j).comp_continuous (S.emb_incl j).cont fun _ hq => hq).and
    | .ss _ => RelLC.const 0
    | .kk _ => RelLC.const 0
  | .inl (.inl (.rj i)) => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx j _ => ((h.mid j).comp_continuous (S.emb_incl j).cont fun _ hq => hq).and
    | .ss _ => RelLC.const 0
    | .kk _ => RelLC.const 0
  | .inl (.inl (.ss false)) => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx _ _ => RelLC.const 0
    | .ss _ => h.stay
    | .kk _ => RelLC.const 0
  | .inl (.inl (.ss true)) => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx _ _ => RelLC.const 0
    | .ss false => h.go
    | .ss true => h.go.comp_continuous (SSpace.step S.B (p.Qu false)).symm.continuous fun u hu => (z.step _).1 (by rw [Homeomorph.apply_symm_apply]; exact hu)
    | .kk _ => RelLC.const 0
  | .inl (.inl (.kk false)) => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx _ _ => RelLC.const 0
    | .ss _ => RelLC.const 0
    | .kk _ => h.kid
  | .inl (.inl (.kk true)) => RelLC.const 0
  | .inl (.inr e) => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx j _ => ((h.fan j).comp_continuous (S.emb_incl j).cont fun _ hq => hq).and
    | .ss s => by
      classical
      have h1 : IsClopen {u : SSpace S.B (p.Qu false) | s = !e ∧ u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e)} := by
        by_cases hs : s = !e
        · simp only [hs, true_and]
          exact SSpace.isClopen_over (SSpace.sec e)
        · simp only [hs, false_and]
          exact isClopen_empty
      exact ((h.out e).ite h1).congr fun q _ => by change (if _ then _ else _) = _; congr 1
    | .kk _ => RelLC.const 0
  | .inr (.rj _ _) => RelLC.const 0
  | .inr (.ss _) => RelLC.const 0
  | .inr (.kk _) => RelLC.const 0
  | .inr (.rs _) => RelLC.const 0
  | .inr (.ks _) => RelLC.const 0
  | .inr .al => RelLC.sigma fun
    | .old _ => RelLC.const 0
    | .xx j _ => ((h.al j).comp_continuous (S.emb_incl j).cont fun _ hq => hq).and
    | .ss _ => RelLC.const 0
    | .kk _ => RelLC.const 0

/-- Locally constant data give a locally constant load. -/
theorem load_lc (h : r.IsReg (Zone.all S)) (n : NN p) : IsLocallyConstant (r.load n) := RelLC.univ_iff.1 (Zone.all_set (S := S) ▸ reg_load h n)

end Recipe

/-! ### The load of an entry of `g` -/

/-- The coordinate `r` of the deficit of a terminal. -/
def defCoord (S : Frame p) (r : Fin p.d) (i : Bool) (q : (p.kind i).H × S.B.P) : ℕ := visBoxVal (cellOf (Kind.forget q.1)).2 r

theorem defCoord_le (r : Fin p.d) (i : Bool) (q : (p.kind i).H × S.B.P) : S.defCoord r i q ≤ p.g r := visBoxVal_le _ r

theorem defCoord_lc (S : Frame p) (r : Fin p.d) (i : Bool) : IsLocallyConstant (S.defCoord r i) :=
  ((locallyConstant_cellOf (p := p) i).comp fun v => visBoxVal v.2 r).comp_continuous (Kind.continuous_forget.comp continuous_fst)

/-- **The load of the entry `g_r`** (Section 8.3), with any load on the identity of the layers. -/
noncomputable def genRecipe (J : S.Join) (r : Fin p.d) (κ : Fin (S.L + 1) × S.B.P → ℕ) : Recipe J where
  old i a q := Par.coord (i := i) (.inr (.inr r)) a (Kind.forget q.1)
  dem := S.defCoord r
  mid i q := p.g r - S.defCoord r i q
  fan _ _ := 0
  al := S.defCoord r
  out _ _ := 0
  stay _ := p.g r
  go _ := 0
  kid := κ
  old_off i a q hq := Par.coord_off _ hq
  old_inv i a q x hq := by
    change Par.coord (i := i) _ a (Kind.forget (Kind.turnFun a q)) = _
    rw [Kind.forget_turnFun]; exact Par.coord_turn _ hq
  al_inv z z' h := by
    have h1 := J.respects .al trivial (S.xx false false z)
    rw [h] at h1
    exact congrArg (fun v : Fin (p.d + 1) × GBox p.g => visBoxVal v.2 r) (Sum.inl.inj (Option.some.inj h1))
  fan_inv _ _ _ _ _ := rfl

theorem genRecipe_reg (J : S.Join) (r : Fin p.d) {κ : Fin (S.L + 1) × S.B.P → ℕ} (hκ : IsLocallyConstant κ) : (genRecipe J r κ).IsReg (Zone.all S) where
  old i a := RelLC.of_lc ((Par.coord_lc (p := p) (i := i) (.inr (.inr r)) a).comp_continuous (Kind.continuous_forget.comp continuous_fst))
  dem i := RelLC.of_lc (S.defCoord_lc r i)
  mid i := RelLC.of_lc ((S.defCoord_lc r i).comp fun v => p.g r - v)
  fan _ := RelLC.const 0
  al i := RelLC.of_lc (S.defCoord_lc r i)
  out _ := RelLC.const 0
  stay := RelLC.const _
  go := RelLC.const _
  kid := RelLC.of_lc hκ

/-- All sums are `g_r`, except on the layers. -/
theorem genRecipe_sum (J : S.Join) (r : Fin p.d) (κ : Fin (S.L + 1) × S.B.P → ℕ) (y : S.Y) (hy : ∀ s q, y = S.kk s q → κ q = p.g r) :
    ∑ n, (genRecipe J r κ).load n y = p.g r := by
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, z, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩
  · by_cases hq : Kind.forget q.1 ∈ (p.kind i).terminals
    · rw [Recipe.sum_old_term _ hq]; exact Par.sum_coord_term hq r
    · rw [Recipe.sum_old_other _ hq]; exact Par.sum_coord_g hq r
  · have h1 := defCoord_le r i (S.incl i z)
    by_cases hs : s = i
    · subst hs
      rw [Recipe.sum_J]
      exact Nat.sub_add_cancel h1
    · obtain rfl : s = !i := Bool.eq_not.2 hs
      rw [Recipe.sum_R]
      exact Nat.add_sub_of_le h1
  · rw [Recipe.sum_S, Recipe.load_two]
    simp only [genRecipe, ite_self, add_zero]
  · rw [Recipe.sum_K]; exact hy s q rfl

end Frame

end Paper11
