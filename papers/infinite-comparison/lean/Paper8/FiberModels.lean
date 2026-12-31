import Mathlib.Topology.Separation.DisjointCover
import Paper8.FiberThicken
import Paper8.RestrictAmenable

/-! §§8.3–8.4. A model carries its own compact zero-dimensional space.
The clopen comparison statement of Liu, Ma and Wu is formulated
here and proved directly in FiberClopen. We also derive its iterated
form and the passage to open targets. -/

open Set TopologicalSpace
namespace Paper8.Fiber
variable {H P Z L : Type} [Group H] [MetricSpace P] [MulAction H P]

/-- One zero-dimensional model of the given action. -/
structure Model (H P : Type) [Group H] [MetricSpace P] [MulAction H P] where
  space : Type
  [metric : MetricSpace space]
  [compact : CompactSpace space]
  [zeroDim : ZeroDimensionalSpace space]
  [action : MulAction H space]
  [smul : ContinuousConstSMul H space]
  proj : space → P
  continuous : Continuous proj
  onto : Function.Surjective proj
  equiv : ∀ (h : H) z, proj (h • z) = h • proj z

attribute [instance] Model.metric Model.compact Model.zeroDim Model.action Model.smul

def Model.single (M : Model H P) (x : P) := (M.proj ⁻¹' {x}).Subsingleton

theorem Model.amenable (M : Model H P) (ha : TopologicallyAmenable H P) :
    TopologicallyAmenable H M.space := ha.factorDomain M.proj M.continuous M.equiv

/-- When one moved point is known to have come from a whole fiber
contained in L, its whole fiber belongs to the translated cell. -/
theorem Model.move_whole (M : Model H P) (h : H) {x : P} {L : Set M.space}
    (hx : x ∈ descend M.proj L) {z : M.space} (he : M.proj z = h • x) :
    h⁻¹ • z ∈ L :=
  whole hx (by rw [M.equiv,he,inv_smul_smul])

variable [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]

/-- A clopen partition subordinate to a possibly infinite open cover. -/
theorem clopen_refinement {D : Type} (U : D → Set Z)
    (ho : ∀ i, IsOpen (U i)) (cov : ∀ z : Z, ∃ i, z ∈ U i) :
    ∃ (n : ℕ) (W : Fin n → Set Z) (d : Fin n → D),
      (∀ i, IsClopen (W i)) ∧ (∀ z, ∃ i, z ∈ W i) ∧
      (∀ i j z, z ∈ W i → z ∈ W j → i = j) ∧ ∀ i, W i ⊆ U (d i) := by
  have h := IsOpenCover.of_sets ho (iUnion_eq_univ_iff.mpr cov)
  obtain ⟨n,W,sub,cover,sep⟩ := h.exists_finite_nonempty_disjoint_clopen_cover
  choose d hd using fun i => (sub i).2
  refine ⟨n,fun i => W i,d,fun i => (W i).isClopen',
    fun z => mem_iUnion.mp (cover (mem_univ z)),?_,hd⟩
  intro i j z hi hj
  by_contra ne
  have hz : z ∈ (((W i ⊓ W j : Clopens Z)) : Set Z) := ⟨hi,hj⟩
  rw [disjoint_iff.mp (sep ne)] at hz
  exact hz

variable [MulAction H Z] [ContinuousConstSMul H Z]

/-- Pack n copies of Z into m copies of a list B, with clopen source
partitions and disjoint destinations for each pair of target indices. -/
def Pack (H : Type) [Group H] [MulAction H Z] (B : L → Set Z) (n m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → Set Z) (a : I → Fin n) (g : I → H)
    (b : I → L) (c : I → Fin m),
    (∀ i, IsClopen (U i)) ∧ (∀ j z, ∃ i, a i = j ∧ z ∈ U i) ∧
    (∀ i j z, a i = a j → z ∈ U i → z ∈ U j → i = j) ∧
    (∀ i z, z ∈ U i → g i • z ∈ B (b i)) ∧
    ∀ i j x y, b i = b j → c i = c j → x ∈ U i → y ∈ U j → g i • x = g j • y → i = j

/-- The clopen comparison implication of §8.4 in the
multiplicities needed here, stated separately from its uses. -/
def LMWClopen (H : Type) [Group H] : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
    [MulAction H Z] [ContinuousConstSMul H Z], TopologicallyAmenable H Z →
    ∀ (L : Type) [Fintype L] (B : L → Set Z), (∀ j, IsClopen (B j)) →
    ∀ n m : ℕ, Pack H B (3*n) (2*m) → Pack H B n m

theorem Pack.reduce (lmw : LMWClopen H) (ha : TopologicallyAmenable H Z)
    [Fintype L] {B : L → Set Z} (hb : ∀ j, IsClopen (B j)) (k : ℕ)
    (h : Pack H B (3^k) (2^k)) : Pack H B 1 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',pow_succ'] at h
    exact ih (lmw Z ha L B hb _ _ h)

/-- The actual image sets of the original packing give a clopen
subtarget. Thus the numerical implication applies to open targets too. -/
theorem Pack.reduce_open (lmw : LMWClopen H) (ha : TopologicallyAmenable H Z)
    [Fintype L] {B : L → Set Z} (k : ℕ)
    (h : Pack H B (3^k) (2^k)) : Pack H B 1 1 := by
  classical
  obtain ⟨I,fi,U,a,g,b,c,ho,cov,apart,hit,sep⟩ := h
  let C (j : L) := ⋃ i : {i // b i = j}, (fun x => g i.val • x) '' U i.val
  have clop (j) : IsClopen (C j) := by
    exact ⟨isClosed_iUnion_of_finite fun i =>
      (((ho _).1.isCompact.image (continuous_const_smul _)).isClosed),
      isOpen_iUnion fun i => isOpenMap_smul _ _ (ho _).2⟩
  have sub (j) : C j ⊆ B j := by
    intro z hz
    obtain ⟨⟨i,hi⟩,x,hx,rfl⟩ := mem_iUnion.mp hz
    subst j
    exact hit i x hx
  have small : Pack H C (3^k) (2^k) := ⟨I,fi,U,a,g,b,c,ho,cov,apart,
    fun i x hx => mem_iUnion.mpr ⟨⟨i,rfl⟩,x,hx,rfl⟩,sep⟩
  obtain ⟨J,fj,T,p,r,l,w,op,cover,dis,into,fin⟩ := Pack.reduce lmw ha clop k small
  exact ⟨J,fj,T,p,r,l,w,op,cover,dis,fun j z hz => sub _ (into j z hz),fin⟩

end Paper8.Fiber
