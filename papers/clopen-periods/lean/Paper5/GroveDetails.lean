import Paper5.GroveChoice
import Paper5.GroveEnds
import Paper5.GroveDetect

/-!
# Forest coordinates and finite changes (§§5–7)

The first-step description gives the closed set of bit patterns in (8).
We check the invariances used in (13) and identify the product space of
choices in the proof of Proposition 8.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical Finset Filter Paper5.Fixed Topology

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L

/-- §5.1. Translation bijects the actual outgoing edges, even if the
chosen finite bounds on the possible neighbors are asymmetric. -/
theorem rank_smul (g : Γ) (x : X) (v : W) :
    F.rank (g • v) (g • x) = F.rank v x := by
  have eq : (F.nbr (g • v)).filter (F.edge (g • x) (g • v)) =
      ((F.nbr v).filter (F.edge x v)).image (g • ·) := by
    ext w
    constructor
    · intro h
      have e : F.edge x v (g⁻¹ • w) := (F.eqv g x v _).mp (by
        rw [smul_inv_smul]
        exact (mem_filter.mp h).2)
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨F.bound (.inl e),e⟩,smul_inv_smul g w⟩
    intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have e := (F.eqv g x v u).mpr (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨F.bound (.inl e),e⟩
  simp only [rank_apply,r,F.active_eqv,eq,card_image_of_injective _ (MulAction.injective g)]

section Coordinates
variable (E : Set (Edge Γ L))

/-- The base point and the bits on the prescribed set of possible edges. -/
def coordinates : C(F.Whole,X × (E → Bool)) where
  toFun z := (z.val.val.1,fun e => decide (F.bit e.val z.val = 1))
  continuous_toFun := by
    refine (F.stopProj.continuous.comp F.includeWhole.continuous).prodMk
      (continuous_pi fun e => ?_)
    exact (continuous_of_discreteTopology (f := fun n : ℤ => decide (n = 1))).comp
      ((F.bit e.val).continuous.comp F.includeWhole.continuous)

/-- Use zero outside the edge index set when reading (8). -/
def readBit (b : E → Bool) (v w : W) : ℤ :=
  if h : (v,w) ∈ E then (if b ⟨(v,w),h⟩ then 1 else 0) else 0

variable {E}
variable (cover : ∀ {x v w}, F.edge x v w → (v,w) ∈ E)

include cover in
theorem read_coordinates (z : F.Whole) (v w : W) :
    readBit E (F.coordinates E z).2 v w = F.bit (v,w) z.val := by
  by_cases h : (v,w) ∈ E
  · rw [readBit,dite_eq_left h]
    change (if decide (F.bit (v,w) z.val = 1) then (1 : ℤ) else 0) = _
    rw [F.bit_apply]
    split_ifs <;> simp_all
  have absent : ¬F.edge z.val.val.1 v w := fun e => h (cover e)
  simp [readBit,h,F.bit_apply,absent]

include cover in
theorem coordinates_injective : Function.Injective (F.coordinates E) := by
  intro z u h
  have base := congrArg Prod.fst h
  refine Subtype.ext (F.separates z.val u.val base ?_)
  rintro ⟨v,w⟩
  have eq := F.read_coordinates cover z v w
  rw [h,F.read_coordinates cover,F.bit_apply,F.bit_apply] at eq
  change (F.edge z.val.val.1 v w ∧ z.val.val.2 v ≠ some w) ↔
    (F.edge u.val.val.1 v w ∧ u.val.val.2 v ≠ some w)
  split_ifs at eq
  · exact iff_of_true (by assumption) (by assumption)
  · contradiction
  · contradiction
  · exact iff_of_false (by assumption) (by assumption)

include cover in
/-- The image is precisely the solutions of (8) with absent bits zero. -/
theorem mem_coordinates_iff (x : X) (b : E → Bool) :
    (x,b) ∈ Set.range (F.coordinates E) ↔ F.Balanced x (readBit E b) := by
  constructor
  · rintro ⟨z,h⟩
    have hx : z.val.val.1 = x := congrArg Prod.fst h
    have hb : (F.coordinates E z).2 = b := congrArg Prod.snd h
    rw [← hx,← hb]
    constructor
    · intro v w
      rw [F.read_coordinates cover,F.bit_apply]
      split <;> simp
    · intro v w he
      simp [F.read_coordinates cover,F.bit_apply,he]
    intro v
    simp only [F.read_coordinates cover]
    exact (F.balance z.val v _ (Subset.refl _)).trans (by simp [z.property])
  intro h
  obtain ⟨z,hx,hb⟩ := h.realize
  refine ⟨z,Prod.ext hx (funext ?_)⟩
  rintro ⟨⟨v,w⟩,he⟩
  change decide (F.bit (v,w) z.val = 1) = b ⟨(v,w),he⟩
  rw [hb,readBit,dite_eq_left he]
  cases b ⟨(v,w),he⟩ <;> decide

include cover in
/-- §5.2. The first-step topology agrees with the topology induced by
the base and the bit coordinates. -/
theorem coordinates_closedEmbedding [CompactSpace X] [T2Space X] :
    IsClosedEmbedding (F.coordinates E) :=
  (F.coordinates E).continuous.isClosedEmbedding (F.coordinates_injective cover)

end Coordinates

section Closed
variable {E : Set (Edge Γ L)}
variable (cover : ∀ {x v w}, F.edge x v w → (v,w) ∈ E)
local notation "B" => X × (E → Bool)

include cover in
/-- The range is closed directly by the finite-coordinate tests in (8).
This direction does not require compactness of the base. -/
theorem coordinates_closed : IsClosed (Set.range (F.coordinates E)) := by
  have read (v w : W) : Continuous fun z : B => readBit E z.2 v w := by
    by_cases h : (v,w) ∈ E
    · simp only [readBit,dite_eq_left h]
      exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℤ) else 0)).comp
        ((continuous_apply (⟨(v,w),h⟩ : E)).comp continuous_snd)
    simp only [readBit,dite_eq_right h]
    exact continuous_const
  have range : Set.range (F.coordinates E) =
      {z : B | (∀ v w, F.edge z.1 v w ∨ readBit E z.2 v w = 0) ∧
        ∀ v, ∑ w ∈ F.nbr v, (readBit E z.2 v w - readBit E z.2 w v) = F.rank v z.1} := by
    ext ⟨x,b⟩
    rw [F.mem_coordinates_iff cover]
    constructor
    · intro h
      exact ⟨fun v w => or_iff_not_imp_left.mpr (h.absent v w),h.eqn⟩
    rintro ⟨absent,he⟩
    refine ⟨fun v w => ?_,fun v w e => (absent v w).resolve_left e,he⟩
    unfold readBit
    split_ifs <;> simp
  rw [range,Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall,Set.ofPred_or]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      ((F.cl v w).isClosed.preimage continuous_fst).union (isClosed_eq (read v w) continuous_const)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_eq
    (continuous_finsetSum _ fun w _ => (read v w).sub (read w v))
    ((F.rank v).continuous.comp continuous_fst)

/-- Transporting a present edge transports its recorded coordinate. -/
theorem coordinates_smul (g : Γ) (z : F.Whole) (e e' : E) (he : e'.val = g • e.val) :
    (F.coordinates E (g • z)).2 e' = (F.coordinates E z).2 e := by
  change decide (F.bit e'.val (g • z.val) = 1) = decide (F.bit e.val z.val = 1)
  rw [he,F.bit_smul]

/-- Compact metrizability and zero-dimensionality for §5.2. -/
theorem whole_space [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TotallyDisconnectedSpace X] [Countable Γ] [Finite L] :
    CompactSpace F.Whole ∧ TopologicalSpace.MetrizableSpace F.Whole ∧
    TotallyDisconnectedSpace F.Whole := by
  have : Countable W := Function.Surjective.countable
    (f := fun p : Γ × L => V.mk p.1 p.2) (fun v => ⟨(v.pos,v.layer),rfl⟩)
  have emb := F.coordinates_closedEmbedding (E := Set.univ) (fun _ => Set.mem_univ _)
  exact ⟨inferInstance,emb.toIsEmbedding.metrizableSpace,inferInstance⟩

/-- Reading a first step is continuous on the whole space, with the
value none at inactive vertices. -/
theorem first_step_continuous (v : W) :
    Continuous fun z : F.Whole => z.val.val.2 v :=
  (continuous_apply v).comp (continuous_snd.comp
    (continuous_subtypeVal.comp continuous_subtypeVal))

/-- Every base point admits a configuration, and projection commutes
with translations. -/
theorem whole_projection :
    Function.Surjective (F.stopProj.comp F.includeWhole) ∧
    ∀ g : Γ, ∀ z : F.Whole,
      (F.stopProj.comp F.includeWhole) (g • z) = g • (F.stopProj.comp F.includeWhole) z :=
  ⟨fun x => F.whole_at x,fun _ _ => rfl⟩

end Closed

section Changes
variable [CompactSpace X] [TotallySeparatedSpace X] {z u : F.Stopped}

/-- §6.1. A finite list of observed vertices misses all the changed
arrows and stops on all but finitely many translates. -/
theorem finite_change_near (base : z.val.1 = u.val.1)
    (h : {v | z.val.2 v ≠ u.val.2 v}.Finite) : Near Γ z u := by
  intro f
  obtain ⟨U,hU⟩ := F.controls f
  suffices ∀ᶠ g : Γ in cofinite, ∀ w ∈ U, z.val.2 (g⁻¹ • w) = u.val.2 (g⁻¹ • w) by
    filter_upwards [this] with g hg
    refine hU _ _ (congrArg (g • ·) base) fun w hw => ?_
    exact congrArg (Option.map (g • ·)) (hg w hw)
  apply (eventually_all_finset U).mpr
  intro w _
  have inj : Function.Injective (fun g : Γ => g⁻¹ • w) :=
    fun _ _ e => inv_injective (mul_right_cancel (congrArg V.pos e))
  exact mem_cofinite.mpr (h.preimage inj.injOn)

/-- The defect sum (13) is unchanged under every finite alteration
over the same base point. Finiteness of stops need only be assumed once. -/
theorem PathDefect.finite_change_total [ContinuousConstSMul Γ X]
    {c : C(X,ℤ)} (B : F.PathDefect c) (hz : (F.stops z).Finite)
    (base : z.val.1 = u.val.1) (h : {v | z.val.2 v ≠ u.val.2 v}.Finite) :
    total Γ B.f z = total Γ B.f u := by
  have hu : (F.stops u).Finite := by
    apply (hz.union h).subset
    intro v hv
    by_cases e : z.val.2 v = u.val.2 v
    · exact Or.inl ⟨base.symm ▸ hv.1,e.trans hv.2⟩
    exact Or.inr e
  have eq := (F.finite_change_near base h).zero B.eqn
  have hs (g : Γ) : (c.comp F.stopProj) (g • z) = (c.comp F.stopProj) (g • u) :=
    congrArg c (congrArg (g • ·) base)
  simp only [sub_apply,hs,sub_sub_sub_cancel_right] at eq
  rw [finsum_sub_distrib (B.finite hz) (B.finite hu)] at eq
  exact sub_eq_zero.mp eq

end Changes

section Lift
variable (Y : Type) [TopologicalSpace Y] [MulAction Γ Y]

/-- §7.5. The inverse to splitting the auxiliary coordinate uses exactly
the same arrows over the pair of base points. -/
def splitHomeomorph : (F.lift Y).Whole ≃ₜ F.Whole × Y where
  toFun := F.split Y
  invFun z := ⟨⟨((z.1.val.val.1,z.2),z.1.val.val.2),z.1.val.property⟩,z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (F.split Y).continuous
  continuous_invFun := by
    have h : Continuous fun z : F.Whole × Y => z.1.val.val :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    exact ((h.fst.prodMk continuous_snd).prodMk h.snd).subtype_mk _ |>.subtype_mk _

theorem splitHomeomorph_smul (g : Γ) (z : (F.lift Y).Whole) :
    F.splitHomeomorph Y (g • z) = g • F.splitHomeomorph Y z := rfl

theorem splitHomeomorph_symm_smul (g : Γ) (z : F.Whole × Y) :
    (F.splitHomeomorph Y).symm (g • z) = g • (F.splitHomeomorph Y).symm z := rfl

end Lift

end Paper5.Grove.Family
