import Paper7.StonePortsPackBase

/-! # Paper 7 §2.3. Clopen port selections imply comparison

A linked pair has a common tagged target and opposite output bits.
Following the link acts by the inverse label of its partner multiplied
by its own label. A valid selection keeps at most one port above every
tagged target, so the two output copies can be identified.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Stone
namespace PortPacking

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {B : Set X} {i j : ℕ}

/-- The restricted label must be extended to a code on the ambient space.
The open complement of the clopen subset can take a constant value. -/
theorem extend_label {Y : Type} (h : IsClopen B) (f : Vertex B i → Y)
    (c : IsLocallyConstant f) (d : Y) :
    ∃ l : X × Fin i → Y, IsLocallyConstant l ∧
      ∀ p : Vertex B i, l (p.1.val,p.2) = f p := by
  let l := fun p : X × Fin i => if hp : p.1 ∈ B then f (⟨p.1,hp⟩,p.2) else d
  have e (p : Vertex B i) : l (p.1.val,p.2) = f p := dite_eq_left p.1.property
  refine ⟨l,(IsLocallyConstant.iff_exists_open l).mpr ?_,e⟩
  intro p
  by_cases hp : p.1 ∈ B
  · let q : Vertex B i := (⟨p.1,hp⟩,p.2)
    obtain ⟨U,hu,mem,eq⟩ := c.exists_open q
    have op : IsOpenMap (fun v : Vertex B i => (v.1.val,v.2)) :=
      h.isOpen.isOpenMap_subtypeVal.prodMap (show IsOpenMap (id : Fin i → Fin i) from IsOpenMap.id)
    refine ⟨_,op U hu,⟨q,mem,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (e v).trans ((eq v hv).trans (e q).symm)
  · refine ⟨_,h.isClosed.isOpen_compl.preimage continuous_fst,hp,fun v hv => ?_⟩
    exact (show l v = d from dite_eq_right (show v.1 ∉ B from hv)).trans
      (show l p = d from dite_eq_right hp).symm

namespace Data
variable [T2Space X] [ContinuousConstSMul G X] [CompactSpace ↥B]
variable (A : Data G B i j) (o : IsOpen B)

def board : Ports (Vertex B i) where
  dst v k := (A.mate (v,k)).1
  rev v k := (A.mate (v,k)).2
  link v k := decide (A.Used (v,k))
  bit v k := (A.label (v,k)).2.2
  cdst k := (A.mate_cont o).fst.comp (continuous_id.prodMk continuous_const)
  crev k := (IsLocallyConstant.iff_continuous _).mpr
    ((A.mate_cont o).snd.comp (continuous_id.prodMk continuous_const))
  clink k := (A.used_lc o).comp_continuous (continuous_id.prodMk continuous_const)
  cbit k := (A.lc.comp fun t => t.2.2).comp_continuous
    (continuous_id.prodMk continuous_const)
  back v k e := congrArg Prod.fst (A.reverse (of_decide_eq_true e)).2
  flip v k e := congrArg Prod.snd (A.reverse (of_decide_eq_true e)).2
  linked v k e := decide_eq_true (A.reverse (of_decide_eq_true e)).1
  diff v k e := by
    have eq := congrArg (fun t => t.2.2) (A.paired (of_decide_eq_true e))
    change (A.label (A.mate (v,k))).2.2 = !(A.label (v,k)).2.2 at eq
    rw [eq]
    exact Bool.not_ne_self _

def labels : (A.board o).Labels G X where
  pt v := v.1.val
  cpt := continuous_subtypeVal.comp continuous_fst
  bound := i
  idx := Prod.snd
  inj _ _ e f := Prod.ext (Subtype.ext e) f
  step v k := (A.label (A.mate (v,k))).1⁻¹ * (A.label (v,k)).1
  cstep k := ((A.lc.comp_continuous (A.mate_cont o)).comp₂ A.lc
    (fun a b => a.1⁻¹ * b.1)).comp_continuous (continuous_id.prodMk continuous_const)
  move v k e := by
    have h : A.Used (v,k) := of_decide_eq_true e
    have eq := congrArg Prod.fst (A.paired h)
    change (A.label (A.mate (v,k))).1 • (A.mate (v,k)).1.1.val =
      (A.label (v,k)).1 • v.1.val at eq
    rw [mul_smul,← eq,inv_smul_smul]
    rfl
  inverse v k e := by
    have h : A.Used (v,k) := of_decide_eq_true e
    change (A.label (A.mate (A.mate (v,k)))).1⁻¹ * (A.label (A.mate (v,k))).1 =
      ((A.label (A.mate (v,k))).1⁻¹ * (A.label (v,k)).1)⁻¹
    rw [(A.reverse h).2,mul_inv_rev,inv_inv]

def reduce (a : End B i) := ((A.label a).1,(A.label a).2.1)

theorem distinct {s : Vertex B i → Option (Fin 3)} (hs : (A.board o).Valid s)
    {a b : End B i} (ha : s a.1 = some a.2) (hb : s b.1 = some b.2)
    (same : ((A.target a).1,(A.target a).2.1) = ((A.target b).1,(A.target b).2.1)) :
    a = b := by
  obtain ⟨x,t⟩ := Prod.mk.inj same
  by_cases bits : (A.target a).2.2 = (A.target b).2.2
  · exact A.inj (Prod.ext x (Prod.ext t bits))
  have meet : A.Meets a b := by
    refine Prod.ext x.symm (Prod.ext t.symm ?_)
    change (A.target b).2.2 = !(A.target a).2.2
    generalize (A.target a).2.2 = u at *
    generalize (A.target b).2.2 = v at *
    cases u <;> cases v <;> first | contradiction | rfl
  obtain ⟨use,eq⟩ := A.match_of meet
  have ban := hs a.1 a.2 ha (decide_eq_true use)
  change s (A.mate a).1 ≠ some (A.mate a).2 at ban
  exact (ban (eq.symm ▸ hb)).elim

theorem compress (cl : IsClopen B) (hj : 1 ≤ j) (s : Vertex B i → Option (Fin 3))
    (lc : IsLocallyConstant s) (hs : (A.board cl.isOpen).Valid s)
    (all : ∀ x, s x ≠ none) : Pack G B i j := by
  let t : Vertex B i → Fin 3 := fun v => (s v).getD 0
  have ct : Continuous t := (lc.comp (fun a => a.getD 0)).continuous
  have ht (v) : s v = some (t v) := by
    unfold t
    cases e : s v
    · exact (all _ e).elim
    · rfl
  let lift : Vertex B i → End B i := fun v => (v,t v)
  have reg : IsLocallyConstant (A.reduce ∘ lift) :=
    (A.lc.comp (fun t => (t.1,t.2.1))).comp_continuous (continuous_id.prodMk ct)
  obtain ⟨l,c,e⟩ := extend_label cl _ reg (1,⟨0,hj⟩)
  have eq (v : Vertex B i) : dispatch l (v.1.val,v.2) =
      ((A.target (lift v)).1,(A.target (lift v)).2.1) := by
    rw [dispatch,e]
    rfl
  refine ⟨l,c,?_,?_⟩
  · intro p hp
    let v : Vertex B i := (⟨p.1,hp.1⟩,p.2)
    rw [show dispatch l p = _ from eq v]
    exact ⟨A.lands _,mem_univ _⟩
  · intro p hp q hq he
    let v : Vertex B i := (⟨p.1,hp.1⟩,p.2)
    let w : Vertex B i := (⟨q.1,hq.1⟩,q.2)
    have e' : lift v = lift w := A.distinct cl.isOpen hs (ht v) (ht w)
      ((eq v).symm.trans (he.trans (eq w)))
    exact congrArg (fun a : End B i => (a.1.1.val,a.1.2)) e'

end Data
end PortPacking

theorem comparison_of_ports (G : Type) [Group G]
    (H : ∀ (V X : Type) [TopologicalSpace V] [CompactSpace V] [ZeroDimensionalSpace V]
      [TopologicalSpace X] [MulAction G X] (P : Ports V),
      P.Labels G X → Amenable G X →
      ∃ s : V → Option (Fin 3), IsLocallyConstant s ∧ P.Valid s ∧ ∀ x, s x ≠ none) :
    Comparison G := by
  intro X _ _ _ _ _ _ _ amen B cl i j hj h
  let : CompactSpace ↥B := isCompact_iff_compactSpace.mp cl.isClosed.isCompact
  obtain ⟨A⟩ := PortPacking.data_of_pack h
  obtain ⟨s,c,v,a⟩ := H (PortPacking.Vertex B i) X (A.board cl.isOpen) (A.labels cl.isOpen) amen
  exact A.compress cl hj s c v a

end Paper7.Stone
