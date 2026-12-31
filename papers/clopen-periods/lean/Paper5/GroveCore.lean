import Paper5.TwoForestsSite
import Paper5.FixedDefect

/-! # Locally finite equivariant families of forests (§5.1) -/
noncomputable section
namespace Paper5.Grove
open Classical TopologicalSpace Filter Topology

structure V (Γ L : Type) where
  pos : Γ
  layer : L

abbrev Edge (Γ L : Type) := V Γ L × V Γ L

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

instance : MulAction Γ (V Γ L) where
  smul g v := ⟨g*v.pos,v.layer⟩
  one_smul v := by change V.mk (1*v.pos) v.layer = v; rw [one_mul]
  mul_smul g h v := by change V.mk (g*h*v.pos) v.layer = V.mk (g*(h*v.pos)) v.layer; rw [mul_assoc]

scoped instance neighborTopology : TopologicalSpace (Option (V Γ L)) := ⊥
scoped instance neighborDiscrete : DiscreteTopology (Option (V Γ L)) := ⟨rfl⟩

local notation "W" => V Γ L

structure Family (Γ X L : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] where
  edge : X → V Γ L → V Γ L → Prop
  nbr : V Γ L → Finset (V Γ L)
  bound : ∀ {x v w}, edge x v w ∨ edge x w v → w ∈ nbr v
  cl : ∀ v w, IsClopen {x | edge x v w}
  eqv : ∀ (g : Γ) x v w, edge (g • x) (g • v) (g • w) ↔ edge x v w
  asymm : ∀ {x v w}, edge x v w → ¬ edge x w v
  enough : ∀ {x v w}, edge x v w ∨ edge x w v →
    ∃ a b, edge x v a ∧ edge x v b ∧ a ≠ b
  leaf_away : ∀ x (U : Finset (V Γ L)) p, (∃ v ∈ U, v ≠ p) →
    ∃ v ∈ U, v ≠ p ∧ ∀ a b, a ∈ U → b ∈ U →
      (edge x v a ∨ edge x a v) → (edge x v b ∨ edge x b v) → a = b

namespace Family
variable (F : Family Γ X L)

def active (x : X) (v : W) := ∃ w, F.edge x v w
def adj (x : X) (v w : W) := F.edge x v w ∨ F.edge x w v

inductive Linked (F : Family Γ X L) (x : X) (p : W) : W → Prop
  | self : Linked F x p p
  | edge {v w : W} : Linked F x p v → F.adj x v w → Linked F x p w

def ClosedAt (x : X) (a : W → Option W) (v : W) :=
  (∀ w, a v = some w → F.adj x v w) ∧ ∀ w, F.adj x v w → (a v = some w ↔ a w ≠ some v)

abbrev Stopped := {z : X × (W → Option W) // ∀ v, F.ClosedAt z.1 z.2 v}

def stopProj : C(F.Stopped,X) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtypeVal⟩

def stops (z : F.Stopped) : Set W := {v | F.active z.val.1 v ∧ z.val.2 v = none}

theorem adj_symm {x v w} (h : F.adj x v w) : F.adj x w v := Or.symm h

theorem adj_active {x v w} (h : F.adj x v w) : F.active x v := by
  obtain ⟨a,_,ha,_⟩ := F.enough h
  exact ⟨_,ha⟩

theorem adj_ne {x v w} (h : F.adj x v w) : v ≠ w := by
  rintro rfl
  have e := or_self_iff.mp h
  exact F.asymm e e

theorem adj_eqv (g : Γ) (x : X) (v w : W) :
    F.adj (g • x) (g • v) (g • w) ↔ F.adj x v w := or_congr (F.eqv _ _ _ _) (F.eqv _ _ _ _)

theorem active_eqv (g : Γ) (x : X) (v : W) : F.active (g • x) (g • v) ↔ F.active x v := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨g⁻¹ • w,(F.eqv _ _ _ _).mp (by rwa [smul_inv_smul])⟩
  rintro ⟨w,hw⟩
  exact ⟨_,(F.eqv g _ _ _).mpr hw⟩

theorem cl_adj (v w : W) : IsClopen {x | F.adj x v w} := (F.cl v w).union (F.cl w v)

theorem cl_active (v : W) : IsClopen {x | F.active x v} := by
  have e : {x | F.active x v} = ⋃ w : ↥(F.nbr v), {x | F.edge x v w.val} := by
    ext x
    exact ⟨fun ⟨w,hw⟩ => Set.mem_iUnion.mpr ⟨⟨w,F.bound (.inl hw)⟩,hw⟩,
      fun h => by obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h; exact ⟨_,hw⟩⟩
  rw [e]
  exact isClopen_iUnion_of_finite fun w => F.cl v w.val

abbrev Whole := {z : F.Stopped // ∀ p, p ∉ F.stops z}
def includeWhole : C(F.Whole,F.Stopped) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem cl_label (v : W) (a : Option W) : IsClopen {z : F.Stopped | z.val.2 v = a} :=
  (isClopen_discrete {a}).preimage ((continuous_apply v).comp (continuous_snd.comp continuous_subtypeVal))

theorem stop_clopen (v : W) : IsClopen {z : F.Stopped | v ∈ F.stops z} :=
  ((F.cl_active v).preimage F.stopProj.continuous).inter (F.cl_label v none)

def bit (e : Edge Γ L) : C(F.Stopped,ℤ) :=
  charFn ⟨_,((F.cl e.1 e.2).preimage F.stopProj.continuous).inter (F.cl_label e.1 (some e.2)).compl⟩

theorem bit_apply (e : Edge Γ L) (z : F.Stopped) :
    F.bit e z = if F.edge z.val.1 e.1 e.2 ∧ z.val.2 e.1 ≠ some e.2 then 1 else 0 := by
  rw [bit,charFn_apply]
  exact if_congr Iff.rfl rfl rfl


instance : MulAction Γ F.Stopped where
  smul g z := ⟨(g • z.val.1,fun v => (z.val.2 (g⁻¹ • v)).map (g • ·)),by
    intro v
    obtain ⟨u,rfl⟩ := MulAction.surjective g v
    have h := z.property u
    have m (a b : W) : (z.val.2 (g⁻¹ • g • a)).map (g • ·) = some (g • b) ↔
        z.val.2 a = some b := by
      rw [inv_smul_smul]
      cases z.val.2 a <;> simp [MulAction.injective g |>.eq_iff]
    constructor
    · intro w hw
      obtain ⟨t,rfl⟩ := MulAction.surjective g w
      exact (F.adj_eqv g _ _ _).mpr (h.1 _ ((m _ _).mp hw))
    intro w hw
    obtain ⟨t,rfl⟩ := MulAction.surjective g w
    exact (m _ _).trans ((h.2 t ((F.adj_eqv g _ _ _).mp hw)).trans (not_congr (m _ _)).symm)⟩
  one_smul z := by
    refine Subtype.ext (Prod.ext (one_smul _ _) (funext fun v => ?_))
    change (z.val.2 ((1 : Γ)⁻¹ • v)).map ((1 : Γ) • ·) = _
    simp
  mul_smul g h z := by
    refine Subtype.ext (Prod.ext (mul_smul _ _ _) (funext fun v => ?_))
    change (z.val.2 ((g*h)⁻¹ • v)).map ((g*h) • ·) =
      ((z.val.2 (h⁻¹ • g⁻¹ • v)).map (h • ·)).map (g • ·)
    simp [mul_inv_rev,mul_smul,Option.map_map,Function.comp_def]

instance [ContinuousConstSMul Γ X] : ContinuousConstSMul Γ F.Stopped where
  continuous_const_smul g := ((continuous_const_smul g |>.comp F.stopProj.continuous).prodMk
    (continuous_pi fun v => (continuous_of_discreteTopology
      (f := (Option.map (g • ·) : Option W → Option W))).comp ((continuous_apply (g⁻¹ • v)).comp
       (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _

theorem stop_smul (g : Γ) (z : F.Stopped) (v : W) : g • v ∈ F.stops (g • z) ↔ v ∈ F.stops z := by
  change F.active (g • z.val.1) (g • v) ∧ (z.val.2 (g⁻¹ • g • v)).map (g • ·) = none ↔ _
  rw [F.active_eqv,inv_smul_smul,Option.map_eq_none_iff]
  rfl

theorem stop_iff (z : F.Stopped) (g : Γ) (v : W) : v ∈ F.stops (g • z) ↔ g⁻¹ • v ∈ F.stops z := by
  simpa only [smul_inv_smul] using F.stop_smul g z (g⁻¹ • v)

instance : MulAction Γ F.Whole where
  smul g z := ⟨g • z.val,fun p h => z.property _ ((F.stop_iff z.val g p).mp h)⟩
  one_smul z := Subtype.ext (one_smul _ z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

instance [ContinuousConstSMul Γ X] : ContinuousConstSMul Γ F.Whole where
  continuous_const_smul g := ((continuous_const_smul g).comp F.includeWhole.continuous).subtype_mk _


theorem closed_stop : IsClosed {z : X × (W → Option W) | ∀ v, F.ClosedAt z.1 z.2 v} := by
  have b (v w : W) : IsClopen {z : X × (W → Option W) | z.2 v = some w} :=
    (isClopen_discrete ({some w} : Set (Option W))).preimage ((continuous_apply v).comp continuous_snd)
  have c (v w : W) : IsClopen {z : X × (W → Option W) | F.adj z.1 v w} :=
    (F.cl_adj v w).preimage continuous_fst
  simp only [ClosedAt,Set.ofPred_forall,Set.ofPred_and]
  apply isClosed_iInter
  intro v
  apply IsClosed.inter
  · apply isClosed_iInter
    intro w
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact (b v w).isOpen.isClosed_compl.union (c v w).isClosed
  · apply isClosed_iInter
    intro w
    simp only [iff_iff_and_or_not_and_not,ne_eq,not_not,imp_iff_not_or,Set.ofPred_or,Set.ofPred_and]
    exact (c v w).isOpen.isClosed_compl.union
      (((b v w).isClosed.inter (b w v).isOpen.isClosed_compl).union
       ((b v w).isOpen.isClosed_compl.inter (b w v).isClosed))

instance [CompactSpace X] : CompactSpace F.Stopped := by
  let R (v : W) := insert none (some '' (F.nbr v : Set W))
  have hc : ∀ v, IsCompact (R v) := fun v =>
    (((F.nbr v).finite_toSet.image some).insert none).isCompact
  refine isCompact_iff_compactSpace.mp ((isCompact_univ.prod (isCompact_pi_infinite hc)).of_isClosed_subset F.closed_stop ?_)
  intro z h
  refine ⟨Set.mem_univ _,fun v => ?_⟩
  cases e : z.2 v with
  | none => exact Set.mem_insert _ _
  | some w => exact Set.mem_insert_of_mem _ ⟨w,F.bound ((h v).1 _ e),rfl⟩

instance [CompactSpace X] : CompactSpace F.Whole := by
  have he : IsClosed {z : F.Stopped | ∀ p, p ∉ F.stops z} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => (F.stop_clopen p).isOpen.isClosed_compl
  exact isCompact_iff_compactSpace.mp he.isCompact

def stepTest (i : W × Option W) : Clopens F.Stopped :=
  ⟨{z | z.val.2 i.1 = i.2}, (isClopen_discrete ({i.2} : Set (Option W))).preimage
    ((continuous_apply i.1).comp (continuous_snd.comp continuous_subtypeVal))⟩

theorem controls [CompactSpace X] [TotallySeparatedSpace X] (f : C(F.Stopped,ℤ)) :
    ∃ U : Finset W, ∀ z w : F.Stopped, z.val.1 = w.val.1 →
      (∀ v ∈ U, z.val.2 v = w.val.2 v) → f z = f w := by
  have hs : ∀ z w : F.Stopped, F.stopProj z = F.stopProj w →
      (∀ i, z ∈ F.stepTest i ↔ w ∈ F.stepTest i) → z = w := by
    intro z w he hm
    exact Subtype.ext (Prod.ext he (funext fun v => (hm (v,w.val.2 v)).mpr rfl))
  obtain ⟨D,hD⟩ := Paper5.Forest.controls _ _ hs f
  let site (i : Paper5.Forest.Key X (W × Option W)) :=
    i.elim (fun _ => (∅ : Finset W)) (fun p => {p.1})
  refine ⟨D.biUnion site,fun z w he hv => hD _ _ ?_⟩
  rintro (U|⟨v,a⟩) hi
  · exact congrArg (charFn U) he
  · simp only [Paper5.Forest.test,charFn_apply]
    apply if_congr _ rfl rfl
    change z.val.2 v = a ↔ w.val.2 v = a
    rw [hv v (Finset.mem_biUnion.mpr ⟨_,hi,Finset.mem_singleton_self _⟩)]


end Family
end Paper5.Grove
