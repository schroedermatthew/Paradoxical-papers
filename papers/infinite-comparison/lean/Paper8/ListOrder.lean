import Paper8.FiberClopen

/-! §8.4. A packing between clopen lists need only specify a move
on each source. Extend it by identity moves with private labels,
use the three-to-two selection on whole copies, then restrict back. -/

open Set TopologicalSpace
namespace Paper8.Fiber
open Selection

variable {H Z I L : Type} [Group H] [MetricSpace Z] [MulAction H Z]
    {A : I → Set Z} {B : L → Set Z}

/-- Locally constant moves and labels give an injection of the
labeled source subsets into the labeled target subsets. -/
def PacksOn (H : Type) [Group H] [MulAction H Z] (A : I → Set Z) (B : L → Set Z) : Prop :=
  ∃ f : (i : I) → A i → H × L,
    (∀ i, IsLocallyConstant (f i)) ∧
    (∀ i x, (f i x).1 • x.val ∈ B (f i x).2) ∧
    ∀ i j x y, (f i x).2 = (f j y).2 →
      (f i x).1 • x.val = (f j y).1 • y.val → i = j ∧ x.val = y.val

namespace PacksOn

private lemma extend_lc {W : Type} {U : Set Z} (hu : IsClopen U)
    (d : W) (f : U → W) (hf : IsLocallyConstant f) [DecidablePred (· ∈ U)] :
    IsLocallyConstant (fun x : Z => if h : x ∈ U then f ⟨x,h⟩ else d) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ U
  · let a : U := ⟨x,hx⟩
    have op := hu.isOpen.isOpenMap_subtypeVal _ (hf.isClopen_fiber (f a)).isOpen
    filter_upwards [op.mem_nhds (show x ∈ _ from ⟨a,rfl,rfl⟩)] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [dite_eq_left z.property,dite_eq_left hx]
    exact hz
  · filter_upwards [hu.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [dite_eq_right (show y ∉ U from hy),dite_eq_right hx]

variable [CompactSpace Z] [ZeroDimensionalSpace Z] [ContinuousConstSMul H Z] [Fintype I]

/-- Three copies of each clopen source into two copies of each target
give a packing of the original lists. Targets can be arbitrary subsets. -/
theorem select (ha : TopologicallyAmenable H Z) (ho : ∀ i, IsClopen (A i))
    (h : PacksOn H (fun i : I × Port => A i.1) (fun j : L × Bool => B j.1)) :
    PacksOn H A B := by
  classical
  obtain ⟨f,hf,hit,inj⟩ := h
  let E := L ⊕ (I × Port)
  let lift (b : H × L × Bool) : H × E × Bool := (b.1,Sum.inl b.2.1,b.2.2)
  let step (i : I × Port) (x : Z) : H × E × Bool :=
    if h : x ∈ A i.1 then lift (f i ⟨x,h⟩) else (1,Sum.inr i,false)
  have lc (i) : IsLocallyConstant (step i) :=
    extend_lc (ho i.1) (1,Sum.inr i,false) _ ((hf i).comp lift)
  have sep (i j : I × Port) (x y : Z) (hl : (step i x).2 = (step j y).2)
      (he : (step i x).1 • x = (step j y).1 • y) : i = j ∧ x = y := by
    by_cases hx : x ∈ A i.1 <;> by_cases hy : y ∈ A j.1 <;>
      simp [step,hx,hy,lift] at hl he
    · exact inj i j ⟨x,hx⟩ ⟨y,hy⟩ (Prod.ext (Sum.inl.inj hl.1) hl.2) he
    · exact ⟨Sum.inr.inj hl,he⟩
  let p : Triple H Z I E := ⟨step,lc,sep⟩
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : MetricSpace I := metrizableSpaceMetric I
  obtain ⟨q,hq⟩ := Triple.select p ha
  have realStep (i : I) (x : A i) : ∃ r : H × L,
      q.step i x.val = (r.1,Sum.inl r.2) ∧ r.1 • x.val ∈ B r.2 := by
    obtain ⟨t,ht⟩ := hq i x.val
    refine ⟨((f (i,t) x).1,(f (i,t) x).2.1),?_,hit (i,t) x⟩
    simpa [p,step,x.property,lift] using ht
  choose r eq inside using realStep
  refine ⟨r,?_,inside,?_⟩
  · intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [((q.lc i).comp_continuous
      (continuous_subtypeVal : Continuous (Subtype.val : A i → Z))).eventually_eq x] with y hy
    change q.step i y.val = q.step i x.val at hy
    rw [eq,eq] at hy
    exact Prod.ext (congrArg (fun u : H × E => u.1) hy)
      (Sum.inl.inj (congrArg (fun u : H × E => u.2) hy))
  · intro i j x y hl he
    exact q.inj i j x.val y.val (by rw [eq,eq]; exact congrArg Sum.inl hl)
      (by rw [eq,eq]; exact he)

omit [CompactSpace Z] [ZeroDimensionalSpace Z] [ContinuousConstSMul H Z] [Fintype I] in
/-- Rename the two sets of indices without changing the moves. -/
private theorem reindex {J M : Type} (h : PacksOn H A B) (e : J ≃ I) (d : M ≃ L) :
    PacksOn H (fun j => A (e j)) (fun m => B (d m)) := by
  obtain ⟨f,hf,hit,inj⟩ := h
  let lift (r : H × L) := (r.1,d.symm r.2)
  refine ⟨fun j x => lift (f (e j) x),fun j => (hf (e j)).comp lift,?_,?_⟩
  · intro j x
    simpa only [lift,Equiv.apply_symm_apply] using hit (e j) x
  · intro i j x y hl he
    have h := inj (e i) (e j) x y (d.symm.injective hl) he
    exact ⟨e.injective h.1,h.2⟩

private def single (I : Type) (b : ℕ) : I ≃ I × Fin (b^0) where
  toFun i := (i,⟨0,by simp⟩)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,⟨m,hm⟩⟩
    simp only [pow_zero] at hm
    exact Prod.ext rfl (Fin.ext (by change 0 = m; omega))

private noncomputable def groupCopies (I W : Type) [Fintype W] (b k : ℕ) (hc : Fintype.card W = b) :
    (I × Fin (b^k)) × W ≃ I × Fin (b^(k+1)) :=
  (Equiv.prodAssoc I (Fin (b^k)) W).trans (Equiv.prodCongr (Equiv.refl I)
    (Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,hc,Fintype.card_fin,
      pow_succ])))

/-- Iterate the three-to-two implication on clopen lists. -/
theorem reduce (ha : TopologicallyAmenable H Z) (ho : ∀ i, IsClopen (A i)) (k : ℕ)
    (h : PacksOn H (fun i : I × Fin (3^k) => A i.1) (fun j : L × Fin (2^k) => B j.1)) :
    PacksOn H A B := by
  induction k with
  | zero => exact h.reindex (single I 3) (single L 2)
  | succ k ih =>
    apply ih
    apply select (A := fun i : I × Fin (3^k) => A i.1)
      (B := fun j : L × Fin (2^k) => B j.1) ha (fun i => ho i.1)
    exact h.reindex (groupCopies I Port 3 k (by simp [Port]))
      (groupCopies L Bool 2 k Fintype.card_bool)

end PacksOn
end Paper8.Fiber
