import Paper6.LiftActualSetup
import Paper6.LiftActualUpdate

/-! # The two prescribed copies on arbitrary marked inputs (§7.1)

At a protected root the translated witness gives every outgoing and
incoming slot in each layer. The finite test for the incident arrows
identifies the list of incoming labels, including their origins.
-/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5 Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B} [TopologicalSpace Z] [MulAction Γ Z]
  (u : Input (setupII A d q D big room) J E w t Z)

variable {k j : ℕ} {z : Z} {g : Γ}

/-- The copied witness step agrees at each source adjacent to the root. -/
theorem step_at_hole (hg : g ∈ u.mark z j) (one : 1 ∈ hole J g j)
    {v : Γ} (near : D.d 1 v ≤ 1) (r : Fin n) :
    A.step r (v⁻¹ • u.base z) = A.step r (v⁻¹ • g • (w j).val.1.1) := by
  have entry := ((u.valid z).hist j ⟨g,hg⟩).entry j (Nat.lt_succ_self j)
  have hc : g⁻¹ • u.base z ∈ A.incidence D (w j).val.1.1 (J j).B :=
    (entry.subset ((u.valid z).adm j hg)).1
  have inv : g⁻¹*1 ∈ (J j).B := by
    obtain ⟨v,hv,e⟩ := (mem_hole J _ _ _).mp one
    rwa [← e,inv_mul_cancel_left]
  have le : D.d (g⁻¹*1) (g⁻¹*v) ≤ 1 := by rwa [D.left]
  have eq : A.step r ((g⁻¹*v)⁻¹ • (g⁻¹ • u.base z)) =
      A.step r ((g⁻¹*v)⁻¹ • (w j).val.1.1) :=
    Set.mem_iInter.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hc _ inv) _ le) r
  simpa [mul_smul] using eq

theorem incoming_at_hole (hg : g ∈ u.mark z j) (one : 1 ∈ hole J g j) :
    (A.pullback u.base u.eqv).incoming z = A.incoming (g • (w j).val.1.1) := by
  unfold Graph.incoming
  refine filter_congr fun e _ => ?_
  have near : D.d 1 e.2.val ≤ 1 := by
    have le := D.step e.2.val _ (arrow_sub A d _ e.2.property)
    rw [mul_inv_cancel,D.symm] at le
    exact le
  change A.step e.1 (u.base (e.2.val⁻¹ • z)) = e.2.val ↔
    A.step e.1 (e.2.val⁻¹ • g • (w j).val.1.1) = e.2.val
  rw [u.eqv,step_at_hole A d q D u hg one near]

/-- At a protected root, all layers agree with the witness in every
outgoing slot, independently of its endpoint. -/
theorem pre_out (kj : k ≤ j) (hg : g ∈ u.mark z j) (one : 1 ∈ hole J g j)
    (s : (format m n).slot k) :
    u.pre k z 1 s = (g • (w j).val.2.2 k) 1 s :=
  ((u.valid z).partial_row (transportII A d q D big room) k).hit _ kj _ hg 1 s (.inl one)

theorem pre_in_fixed (kj : k ≤ j) (hg : g ∈ u.mark z j) (one : 1 ∈ hole J g j)
    (b : Bool) (i : Fin (k+1)) (a : Index m) :
    u.pre k (d.pos a • z) 1 (b,i,.inl a) =
      (g • (w j).val.2.2 k) (d.pos a)⁻¹ (b,i,.inl a) := by
  have root := u.at_root k z (d.pos a)⁻¹ (b,i,.inl a)
  rw [inv_inv] at root
  refine root.trans (((u.valid z).partial_row (transportII A d q D big room) k).hit _ kj _ hg (d.pos a)⁻¹ (b,i,.inl a) ?_)
  right
  change (d.pos a)⁻¹ * d.pos a ∈ hole J g j
  rwa [inv_mul_cancel]

theorem pre_in_arrow (kj : k ≤ j) (hg : g ∈ u.mark z j) (one : 1 ∈ hole J g j)
    (b : Bool) (i : Fin (k+1)) (r : A.Candidate)
    (hr : r ∈ (A.pullback u.base u.eqv).incoming z) :
    u.pre k (r.2.val⁻¹ • z) 1 (b,i,.inr r.1) =
      (g • (w j).val.2.2 k) r.2.val (b,i,.inr r.1) := by
  refine (u.at_root k z r.2.val (b,i,.inr r.1)).trans ?_
  refine ((u.valid z).partial_row (transportII A d q D big room) k).hit _ kj _ hg r.2.val (b,i,.inr r.1) ?_
  right
  change A.endAt (u.base z) r.2.val r.1 ∈ hole J g j
  have eq := ((A.pullback u.base u.eqv).mem_incoming _ _).mp hr
  change r.2.val * (A.step r.1 (u.base (r.2.val⁻¹ • z)))⁻¹ = 1 at eq
  rw [u.eqv] at eq
  rwa [Graph.endAt,eq]

/-- In each copy the incoming fixed term uses the previous layer, while
the incoming arrow term stays in the current layer. -/
theorem pre_inside (k : ℕ) (b : Bool) (i : Fin (k+1)) (z : Z) (hz : z ∈ u.region k) :
    (∑ a, ((u.pre k z 1 (b,i,.inl a)).val -
      (u.pre k (d.pos a • z) 1 (b,prev (k+1) i,.inl a)).val)) +
      ((∑ r, (u.pre k z 1 (b,i,.inr r)).val) -
        ∑ r ∈ (A.pullback u.base u.eqv).incoming z,
          (u.pre k (r.2.val⁻¹ • z) 1 (b,i,.inr r.1)).val) = target q b := by
  obtain ⟨_,j,kj,_,g,hg,one⟩ := Set.mem_iUnion.mp hz
  let y := g • ((w j).val.1.1,(w j).val.2.2 k)
  have eq : layerDiv (rowGraph A k) d.pos (fixed k b) (arrow k b) i y = target q b :=
    (((w j).property k) g b i).1
  have inc : (rowGraph (m := m) A k).incoming y = (A.pullback u.base u.eqv).incoming z := by
    rw [incoming_at_hole A d q D u hg one]
    rfl
  refine Eq.trans ?_ eq
  rw [layerDiv,Graph.div,inc]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => ?_)
    (congrArg₂ (· - ·) (sum_congr rfl fun r _ => ?_) (sum_congr rfl fun r hr => ?_))
  · refine congrArg₂ (· - ·)
      (congrArg Subtype.val (pre_out A d q D u kj hg one (b,i,.inl a))) ?_
    have e := pre_in_fixed A d q D u kj hg one b (prev (k+1) i) a
    change _ = ((g • (w j).val.2.2 k) ((d.pos a)⁻¹*1) (b,prev (k+1) i,.inl a)).val
    rw [mul_one]
    exact congrArg Subtype.val e
  · exact congrArg Subtype.val (pre_out A d q D u kj hg one (b,i,.inr r))
  have e := pre_in_arrow A d q D u kj hg one b i r hr
  change _ = ((g • (w j).val.2.2 k) (r.2.val⁻¹⁻¹*1) (b,i,.inr r.1)).val
  rw [inv_inv,mul_one]
  exact congrArg Subtype.val e

theorem pre_zero_arrow (k : ℕ) (b : Bool) (i : Fin (k+1)) (r : Fin n)
    (z : Z) (hz : z ∉ u.region k) (ha : A.step r (u.base z) • z ∉ u.region k) :
    (u.pre k z 1 (b,i,.inr r)).val = 0 := by
  refine congrArg Subtype.val (((u.valid z).partial_row (transportII A d q D big room) k).off
    1 (b,i,.inr r) hz ?_)
  change A.endAt (u.base z) 1 r ∉ ⋃ j, protectedAt J (u.mark z) k j
  rw [← u.sites]
  simpa [Graph.endAt]

theorem pre_loops (k : ℕ) (b : Bool) (i : Fin (k+1)) (r : Fin n)
    (z : Z) (hr : A.step r (u.base z) = 1) :
    (u.pre k z 1 (b,i,.inr r)).val = 0 := by
  by_cases hz : z ∈ u.region k
  · obtain ⟨_,j,kj,_,g,hg,one⟩ := Set.mem_iUnion.mp hz
    have eq := step_at_hole A d q D u hg one (v := 1) (by rw [D.self]; omega) r
    simp only [inv_one,one_smul] at eq
    exact (congrArg Subtype.val (pre_out A d q D u kj hg one (b,i,.inr r))).trans
      ((((w j).property k) g b i).2 r (eq.symm.trans hr))
  exact pre_zero_arrow A d q D u k b i r z hz (by simpa [hr])

/-- The actual prescribed copy satisfies all inputs to the numerical
bounds for §7.1. The construction uses only the mark history. -/
def preII (k : ℕ) (b : Bool) :
    PreRow (A.pullback u.base u.eqv) d (k+1) q where
  P := u.region k
  p := target q b
  copy := by cases b <;> simp [target]
  f i a z := (u.pre k z 1 (b,i,.inl a)).val
  a i r z := (u.pre k z 1 (b,i,.inr r)).val
  boundF i a z := by
    simpa [format] using abs_le.mpr (u.pre k z 1 (b,i,.inl a)).property
  boundA i r z := by
    simpa [format] using abs_le.mpr (u.pre k z 1 (b,i,.inr r)).property
  loops := pre_loops A d q D u k b
  zeroF i a z hz ha := by
    refine congrArg Subtype.val (((u.valid z).partial_row (transportII A d q D big room) k).off
      1 (b,i,.inl a) hz ?_)
    change 1*d.pos a ∉ ⋃ j, protectedAt J (u.mark z) k j
    rwa [one_mul,← u.sites]
  zeroA := pre_zero_arrow A d q D u k b
  inside := pre_inside A d q D u k b

theorem preII_borel [MeasurableSpace Z] [BorelSpace Z] (k : ℕ) (b : Bool) :
    (preII A d q D u k b).BorelInput :=
  ⟨(u.open_region k).measurableSet,
   fun i j => measurable_subtypeVal.comp
     (u.pre_meas (transportII A d q D big room) k 1 (b,i,.inl j)),
   fun i r => measurable_subtypeVal.comp
     (u.pre_meas (transportII A d q D big room) k 1 (b,i,.inr r))⟩

theorem preII_count (k : ℕ) (b : Bool) :
    (preII A d q D u k b).Counts D (fixed_sub A d) (arrow_sub A d) h := by
  intro z
  have eq : (A.pullback u.base u.eqv).arrowCounts z D (arrow_sub A d) =
      A.arrowCounts (u.base z) D (arrow_sub A d) := by
    have e (v : Γ) (r : Fin n) :
        (A.pullback u.base u.eqv).endAt z v r = A.endAt (u.base z) v r := by
      simp only [Graph.endAt,Graph.pullback,u.eqv]
    simp only [Graph.arrowCounts,Graph.multiplicity,e]
  rw [eq]
  exact u.count (movesII A d q D big room) k z

end Paper6.Lift
