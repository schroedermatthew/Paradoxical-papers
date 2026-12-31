import Paper5.TwoForestsUpper
import Paper5.ForestRelations

/-!
# Proposition 8 for the two forests of §8.4

Turn the labelled arrows of Proposition 9 into a family of type k.
Since at most one arrow ends at each vertex, its bit may be stored
at that vertex, with bit zero at a source.
-/

noncomputable section
namespace Paper5.Arrows.Family
open Classical Finset Grove

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n k : ℕ} (A : Arrows.Family Γ X n k)
local notation "S" => Site Γ (Levels n)
local notation "W" => V Γ (Levels n)

private def vertex {L : Type} : Site Γ L ≃ V Γ L where
  toFun v := ⟨v.pos,v.layer⟩
  invFun v := ⟨v.pos,v.layer⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def incident (x : X) (v w : W) : Prop :=
  ∃ i, A.edge x (vertex.symm v) i = vertex.symm w

private theorem incident_leaf (x : X) (U : Finset W) (hu : U.Nonempty) :
    ∃ v ∈ U, ∀ a b, a ∈ U → b ∈ U →
      (A.incident x v a ∨ A.incident x a v) →
      (A.incident x v b ∨ A.incident x b v) → a = b := by
  obtain ⟨v,hv,h⟩ := A.leaf x (U.image vertex.symm) (hu.image _)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  have back (w : W) (hw : w ∈ U) : ¬A.incident x u w := by
    rintro ⟨i,hi⟩
    exact h i (hi.symm ▸ mem_image_of_mem vertex.symm hw)
  refine ⟨u,hu,fun a b ha hb ea eb => ?_⟩
  obtain ⟨i,hi⟩ := ea.resolve_left (back a ha)
  obtain ⟨j,hj⟩ := eb.resolve_left (back b hb)
  exact vertex.symm.injective (A.inj _ _ _ _ _ (hi.trans hj.symm)).1

private theorem incident_asymm {x : X} {v w : W} (h : A.incident x v w) :
    ¬A.incident x w v := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  obtain ⟨u,hu,hn⟩ := A.leaf x {vertex.symm v,vertex.symm w} ⟨_,mem_insert_self _ _⟩
  rcases mem_insert.mp hu with e | e
  · rw [e] at hn
    exact hn i (by simp [hi])
  · rw [mem_singleton.mp e] at hn
    exact hn j (by simp [hj])


section Bits
variable (F : Grove.Family Γ X (Levels n))

private def headBit (z : F.Whole) (v : W) : Bool :=
  if ∃ u, F.edge z.val.val.1 u v ∧ z.val.val.2 v = some u then true else false

private theorem headBit_true (z : F.Whole) (v : W) :
    headBit F z v = true ↔ ∃ u, F.edge z.val.val.1 u v ∧ z.val.val.2 v = some u := by
  simp [headBit]

private theorem headBit_cont (v : W) : Continuous fun z : F.Whole => headBit F z v := by
  have h : IsClopen {z : F.Whole | headBit F z v = true} := by
    have e : {z : F.Whole | headBit F z v = true} =
        ⋃ u : ↥(F.nbr v), {z : F.Whole | F.edge z.val.val.1 u.val v ∧
          z.val.val.2 v = some u.val} := by
      ext z
      simp only [Set.mem_ofPred_eq,headBit_true,Set.mem_iUnion]
      exact ⟨fun ⟨u,hu,he⟩ => ⟨⟨u,F.bound (.inr hu)⟩,hu,he⟩,
        fun ⟨u,hu,he⟩ => ⟨u.val,hu,he⟩⟩
    rw [e]
    exact isClopen_iUnion_of_finite fun u =>
      (((F.cl u.val v).preimage F.stopProj.continuous).inter
        (F.cl_label v (some u.val))).preimage F.includeWhole.continuous
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  cases e : headBit F z v with
  | true => exact h.isOpen.mem_nhds (x := z) e
  | false =>
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds (x := z) (by simp [e])] with w hw
    simpa using hw

private theorem headBit_smul (g : Γ) (z : F.Whole) (v : W) :
    headBit F (g • z) (g • v) = headBit F z v := by
  rw [Bool.eq_iff_iff,headBit_true,headBit_true]
  have he (w : W) : (g • z).val.val.2 (g • v) = some (g • w) ↔
      z.val.val.2 v = some w := by
    change (z.val.val.2 (g⁻¹ • g • v)).map (g • ·) = some (g • w) ↔ _
    rw [inv_smul_smul]
    cases z.val.val.2 v <;> simp [(MulAction.injective g).eq_iff]
  constructor
  · rintro ⟨u,hu,eu⟩
    obtain ⟨w,rfl⟩ := MulAction.surjective g u
    exact ⟨w,(F.eqv _ _ _ _).mp hu,(he _).mp eu⟩
  rintro ⟨w,hw,ew⟩
  exact ⟨g • w,(F.eqv g _ _ _).mpr hw,(he _).mpr ew⟩

end Bits

variable [CompactSpace X] (hk : 1 ≤ k)

private def hypotheses : Grove.Hypotheses Γ X (Levels n) :=
  { active := fun _ _ => True
    edge := A.incident
    reps := (univ ×ˢ (Classical.choose_spec A.finite_orbits).1.toFinset).image
      (fun p : Levels n × S => (V.mk (1 : Γ) p.1,vertex p.2))
    cover := by
      rintro x v w ⟨i,hi⟩
      have ht := (Classical.choose_spec A.finite_orbits).2 x (vertex.symm v) i
      rw [hi] at ht
      refine ⟨_,mem_image.mpr ⟨(v.layer,v.pos⁻¹ • vertex.symm w),
        mem_product.mpr ⟨mem_univ _,(Classical.choose_spec A.finite_orbits).1.mem_toFinset.mpr ht⟩,
        rfl⟩,v.pos,?_⟩
      change (V.mk (v.pos * 1) v.layer,V.mk (v.pos * (v.pos⁻¹ * w.pos)) w.layer) = _
      rw [mul_one,mul_inv_cancel_left]
    cl := by
      intro e _
      simp only [incident,Set.ofPred_exists]
      exact isClopen_iUnion_of_finite fun i =>
        ⟨(A.lc _ i).isClosed_fiber _,(A.lc _ i).isOpen_fiber _⟩
    eqv := by
      intro g x v w
      change (∃ i, A.edge (g • x) (g • vertex.symm v) i = g • vertex.symm w) ↔ _
      simp only [A.eqv,(MulAction.injective g).eq_iff,incident]
    ends := fun _ => ⟨trivial,trivial⟩
    asymm := A.incident_asymm
    branching := by
      intro x v _
      let i : Fin (k+1) := ⟨1,by omega⟩
      exact ⟨vertex (A.edge x (vertex.symm v) 0),vertex (A.edge x (vertex.symm v) i),
        ⟨0,rfl⟩,⟨i,rfl⟩,fun e => by
          have h := (A.inj _ _ _ _ _ (vertex.injective e)).2
          exact Nat.zero_ne_one (congrArg Fin.val h)⟩
    leaf := A.incident_leaf }

variable [ContinuousConstSMul Γ X]

/-- The family of §5.1 obtained by forgetting the labels on the arrows. -/
def grove := (A.hypotheses hk).family

theorem grove_type : (A.grove hk).TypeK k := by
  intro x v
  have ha : (A.grove hk).active x v := ((A.hypotheses hk).active_iff x v).mpr trivial
  refine ⟨ha,?_⟩
  let target := fun i => vertex (A.edge x (vertex.symm v) i)
  have hi : Function.Injective target := fun _ _ e => (A.inj _ _ _ _ _ (vertex.injective e)).2
  have he : ((A.grove hk).nbr v).filter ((A.grove hk).edge x v) = univ.image target := by
    ext w
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨i,mem_univ _,vertex.symm.injective hi⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have he : (A.grove hk).edge x v (target i) := ⟨i,rfl⟩
      exact mem_filter.mpr ⟨(A.grove hk).bound (.inl he),he⟩
  simp [Grove.Family.rank_apply,Grove.Family.r,ha,he,card_image_of_injective _ hi]

private theorem headBit_edge (z : (A.grove hk).Whole) (v : S) (i : Fin (k+1)) :
    headBit (A.grove hk) z (vertex (A.edge z.val.val.1 v i)) = true ↔
      z.val.val.2 (vertex v) ≠ some (vertex (A.edge z.val.val.1 v i)) := by
  let w := vertex (A.edge z.val.val.1 v i)
  have he : (A.grove hk).edge z.val.val.1 (vertex v) w := ⟨i,rfl⟩
  rw [headBit_true]
  have eq := (z.val.property w).2 (vertex v) (.inr he)
  constructor
  · rintro ⟨u,⟨j,hj⟩,hu⟩
    have e : u = vertex v := vertex.symm.injective (A.inj _ _ _ _ _ hj).1
    exact eq.mp (e ▸ hu)
  exact fun h => ⟨vertex v,he,eq.mpr h⟩

/-- Equation (8), with the incoming bit at a source set to zero. -/
private theorem headBit_valid (z : (A.grove hk).Whole) :
    A.Valid z.val.val.1 (fun v => headBit (A.grove hk) z (vertex v)) := by
  constructor
  · intro v hv
    obtain ⟨u,⟨i,hi⟩,_⟩ := (headBit_true _ _ _).mp hv
    exact ⟨vertex.symm u,i,hi⟩
  intro v
  have hn : z.val.val.2 (vertex v) ≠ none :=
    fun h => z.property _ ⟨(A.grove_type hk _ _).1,h⟩
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hn
  rcases (z.val.property (vertex v)).1 w hw with he|he
  · have hv : headBit (A.grove hk) z (vertex v) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨u,hu,eu⟩ := (headBit_true _ _ _).mp h
      exact (A.grove hk).asymm he ((Option.some.inj (eu.symm.trans hw)) ▸ hu)
    obtain ⟨j,hj⟩ := he
    have eg : vertex (A.edge z.val.val.1 v j) = w := vertex.symm.injective hj
    have e (i : Fin (k+1)) :
        ((headBit (A.grove hk) z (vertex (A.edge z.val.val.1 v i))).toNat : ℤ) =
          1 - (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst i
        have hb := Bool.eq_false_iff.mpr (mt (A.headBit_edge hk z v j).mp
          (not_not.mpr (hw.trans (congrArg some eg.symm))))
        simp [hb]
      · have hb := (A.headBit_edge hk z v i).mpr fun hi =>
          h (A.inj _ _ _ _ _ (vertex.injective
            ((Option.some.inj (hi.symm.trans hw)).trans eg.symm))).2
        simp [hb,h]
    simp [e,sum_sub_distrib,hv]
  · have hv : headBit (A.grove hk) z (vertex v) = true :=
      (headBit_true _ _ _).mpr ⟨w,he,hw⟩
    have hb (i : Fin (k+1)) : headBit (A.grove hk) z
        (vertex (A.edge z.val.val.1 v i)) = true := by
      apply (A.headBit_edge hk z v i).mpr
      intro hi
      have h : w = vertex (A.edge z.val.val.1 v i) := Option.some.inj (hw.symm.trans hi)
      apply (A.grove hk).asymm he
      rw [h]
      exact ⟨i,rfl⟩
    simp [hb,hv]

/-- Store the bit of each edge at its head. -/
def storeBits : C((A.grove hk).Whole,A.Omega) where
  toFun z := ⟨(z.val.val.1,fun v => headBit (A.grove hk) z (vertex v)),A.headBit_valid hk z⟩
  continuous_toFun :=
    (((A.grove hk).stopProj.continuous.comp (A.grove hk).includeWhole.continuous).prodMk
      (continuous_pi fun v => headBit_cont _ (vertex v))).subtype_mk _

theorem storeBits_eqv (g : Γ) (z : (A.grove hk).Whole) :
    A.storeBits hk (g • z) = g • A.storeBits hk z := by
  refine Subtype.ext (Prod.ext rfl (funext fun v => ?_))
  obtain ⟨u,rfl⟩ := MulAction.surjective g v
  change headBit (A.grove hk) (g • z) (g • vertex u) =
    headBit (A.grove hk) z (vertex (g⁻¹ • g • u))
  rw [inv_smul_smul,headBit_smul]

variable {Y : Type} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
  [T2Space X] [TotallyDisconnectedSpace X] [CompactSpace Y] [T2Space Y]
  [TotallyDisconnectedSpace Y] [Nonempty Y]

include hk in
/-- In §8.4, (9) gives the upper bound and Proposition 8 gives the reverse
divisibility by pulling back along the map that stores the incoming bits. -/
theorem omega_period (μ : Charge Γ X ℤ) (mix : Mixing Γ Y) (hy : period Γ Y = 0)
    (free : ∀ g : Γ, IsOfFinOrder g → ∀ y : Y, g • y = y → g = 1) :
    period Γ (A.Omega × Y) = k := by
  have hu : period Γ (A.Omega × Y) ∣ period Γ A.Omega :=
    period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)
  refine Nat.dvd_antisymm (hu.trans A.upper) ?_
  let f : C((A.grove hk).Whole × Y,A.Omega × Y) :=
    ⟨fun z => (A.storeBits hk z.1,z.2),
      ((A.storeBits hk).continuous.comp continuous_fst).prodMk continuous_snd⟩
  have he (g : Γ) z : f (g • z) = g • f z := Prod.ext (A.storeBits_eqv hk g z.1) rfl
  have hd := period_dvd_of_map f he
  exact Int.natCast_dvd_natCast.mp
    (proposition8 (A.grove hk) (A.grove_type hk) μ mix hy free
      ((period_dvd_iff Γ _ _).mp (Int.natCast_dvd_natCast.mpr hd)))

end Paper5.Arrows.Family
