import Paper11.BairePerfect

/-!
# Paper 11: the loads of the entries of the vectors (Section 8.5)

For the coordinate `b` of the vector `a_s` the old edges over the infinite marks carry the coordinate `b` of their vectors, and the demand of a terminal on side `s` is
the coordinate `b` of its deficit. The demand of a terminal on the other side is zero.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Par

variable {p : Par} {i : Bool}

/-- The vector `a_s`. -/
def av (p : Par) (s : Bool) : Fin p.d → ℕ := if s then p.a1 else p.a0

/-- The place of the coordinate `b` of the vector `a_s` in the vector `w`. -/
def place (p : Par) (s : Bool) (b : Fin p.d) : ThreeIdx p.d p.d p.d := if s then .inr (.inl b) else .inl b

theorem total_place (s : Bool) (b : Fin p.d) : ThreeTotal p.a0 p.a1 p.g (p.place s b) = p.av s b := by cases s <;> rfl

/-- At a nonterminal on side `s` the coordinates sum to the entry, and on the other side they sum to at most the entry. -/
theorem sum_coord_place {x : (p.kind i).T} (hx : x ∉ (p.kind i).terminals) (s : Bool) (b : Fin p.d) :
    (treeSide x = s → ∑ c, coord (p.place s b) c x = p.av s b) ∧ ∑ c, coord (p.place s b) c x ≤ p.av s b := by
  have h1 : (level x).1 < 2 * p.m := lt_of_le_of_ne (Nat.le_of_lt_succ (level x).2) fun h => hx (mem_terminals.2 h)
  have h2 := ((rootStar_mem x).2.2.2.2.1 h1).2
  rw [sum_coord]
  have h3 : levelSide i (rootStar x).1 = treeSide x := rfl
  rw [h3] at h2
  cases hs : treeSide x <;> rw [hs] at h2 <;> cases s
  · exact ⟨fun _ => h2.1 b, (h2.1 b).le⟩
  · exact ⟨fun h => Bool.noConfusion h, h2.2 b⟩
  · exact ⟨fun h => Bool.noConfusion h, h2.1 b⟩
  · exact ⟨fun _ => h2.2 b, (h2.2 b).le⟩

/-- The deficit of the coordinate at a terminal. -/
def missingAt (p : Par) (i s : Bool) (b : Fin p.d) (x : (p.kind i).T) : ℕ := p.av s b - ∑ c, coord (p.place s b) c x

theorem sum_coord_terminal {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) (s : Bool) (b : Fin p.d) : ∑ c, coord (p.place s b) c x ≤ p.av s b := by
  rw [sum_coord, ← total_place]
  exact (rootStar_mem x).2.2.2.2.2 (mem_terminals.1 hx) _

theorem missingAt_lc (s : Bool) (b : Fin p.d) : IsLocallyConstant (p.missingAt i s b) := by
  have h1 : IsLocallyConstant fun x : (p.kind i).T => fun c => coord (p.place s b) c x := locallyConstant_pi fun c => coord_lc _ c
  exact h1.comp fun f => p.av s b - ∑ c, f c

/-- **The flow of the coordinate `b` of the vector `a_s`**, with a residue. -/
def entryFlow (p : Par) (r : ZMod p.d) (s : Bool) (b : Fin p.d) : Flow p where
  k := p.av s b
  res := r
  co i c x := coord (i := i) (p.place s b) c x
  de i x := if i = s then p.missingAt i s b x else 0
  co_lc i c := coord_lc _ c
  de_lc i := by
    by_cases h : i = s
    · simp only [h, ite_true]; exact missingAt_lc _ _
    · simp only [h, ite_false]; exact IsLocallyConstant.const 0
  co_off i c x hx := coord_off _ hx
  co_inv i c x hx := coord_turn _ hx
  de_le i x hx := by
    split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

end Par

namespace Frame

variable {p : Par} {S : Frame p} (J : S.Join) (r : ZMod p.d) (κ : Fin (S.L + 1) × S.B.P → ℕ)

/-- **The sums of the load of an entry** are at most `k`, and equal to `k` on side `s`. -/
theorem entry_sums (s : Bool) (b : Fin p.d) (y : S.Y) (hκ : ∀ t q, y = S.kk t q → κ q = p.av s b) :
    (S.side y = s → ∑ n, (flowRecipe (p.entryFlow r s b) J κ).load n y = p.av s b) ∧ ∑ n, (flowRecipe (p.entryFlow r s b) J κ).load n y ≤ p.av s b := by
  have h0 : ∀ {n : ℕ}, n = p.av s b → (S.side y = s → n = p.av s b) ∧ n ≤ p.av s b := fun h => ⟨fun _ => h, h.le⟩
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, t, z, rfl⟩ | ⟨t, u, rfl⟩ | ⟨t, q, rfl⟩
  · by_cases hq : q.1 ∈ Kind.zset
    · by_cases ht : Kind.forget q.1 ∈ (p.kind i).terminals
      · rw [flow_old_term _ _ _ hq ht]
        have h1 := Par.sum_coord_terminal ht s b
        change (Par.treeSide (Kind.forget q.1) = s → ∑ c, Par.coord (p.place s b) c (Kind.forget q.1) + (if i = s then p.missingAt i s b (Kind.forget q.1) else 0) = p.av s b) ∧
          ∑ c, Par.coord (p.place s b) c (Kind.forget q.1) + (if i = s then p.missingAt i s b (Kind.forget q.1) else 0) ≤ p.av s b
        rw [treeSide_terminal ht]
        by_cases hi : i = s
        · rw [ite_eq_left hi]
          have h2 : ∑ c, Par.coord (p.place s b) c (Kind.forget q.1) + p.missingAt i s b (Kind.forget q.1) = p.av s b := Nat.add_sub_of_le h1
          exact ⟨fun _ => h2, h2.le⟩
        · rw [ite_eq_right hi, add_zero]
          exact ⟨fun h => absurd h hi, h1⟩
      · rw [flow_old_other _ _ _ hq ht]
        exact Par.sum_coord_place ht s b
    · exact h0 (flow_old_fin _ _ _ hq)
  · exact h0 (flow_xx _ _ _ i t z)
  · exact h0 (flow_ss _ _ _ t u)
  · exact h0 ((flow_kk _ _ _ t q).trans (hκ t q rfl))

/-! ### The pieces of the vertex space -/

/-- The three zones cover the vertex space. -/
noncomputable def zones (S : Frame p) : Pieces S.Y (Fin 3) := ⟨fun a => S.zoneOf ⁻¹' {a}, S.fsigma_zone, fun y => ⟨S.zoneOf y, rfl⟩⟩

/-- **The load of a flow** is locally constant on the zones, and the edges with positive load stay in the zones. -/
theorem flow_piecewise (F : Flow p) {κ : Fin (S.L + 1) × S.B.P → ℕ} (hκ : IsLocallyConstant κ) : Piecewise J.sys S.zones ((flowRecipe F J κ).load) where
  lc a n := by
    have h1 := Recipe.reg_load (flow_isReg F J hκ a) n
    rw [S.zone_set] at h1
    exact h1
  stay a n y hy h ha := by
    change S.zoneOf (J.sys.t n y) = a
    rw [zoneOf_t J (flow_used F J κ h) y hy]; exact ha

/-- The counts for which there is a regular load covering side `s`. -/
def Good (M : Sys (NN p) S.Y) (s : Bool) : AddSubmonoid ℕ where
  carrier := {k | ∃ f, Exact M S.side s k f ∧ Piecewise M S.zones f}
  zero_mem' := ⟨0, Exact.zero _ _, Piecewise.zero _⟩
  add_mem' := by
    rintro k k' ⟨f, h1, h2⟩ ⟨f', h1', h2'⟩
    exact ⟨f + f', h1.add h1', h2.add h2'⟩

/-- **Section 8.5.** Every count in the monoid generated by the entries of `a_s` has a regular load that covers side `s`. -/
theorem good_of_closure (s : Bool) : AddSubmonoid.closure (range (p.av s)) ≤ Good J.sys s := by
  rw [AddSubmonoid.closure_le]
  rintro _ ⟨b, rfl⟩
  refine ⟨(flowRecipe (p.entryFlow 0 s b) J fun _ => p.av s b).load, ⟨Recipe.isLoad _, fun y hy => ?_, fun y => ?_⟩, flow_piecewise J _ (IsLocallyConstant.const _)⟩
  · exact (entry_sums J 0 _ s b y fun _ _ _ => rfl).1 hy
  · exact (entry_sums J 0 _ s b y fun _ _ _ => rfl).2

end Frame

end Paper11
