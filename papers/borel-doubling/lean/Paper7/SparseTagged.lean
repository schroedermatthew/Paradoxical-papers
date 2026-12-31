import Paper7.SparseTaggedMoves
import Paper7.SparseBase

/-! # Paper 7, §13.3. A chart for the two-copy matching problem

The two sorts of neighbors inhabit opposite summands. This turns the
two one-sided inequalities into expansion for arbitrary finite sets.
A symmetric partial matching then restricts to two Borel graphs. The
three inclusions are continuous open maps, so all three exceptional
sets are meagre in the original space.
-/

noncomputable section
open Function Set Classical Filter
open Paper7.Threshold Paper7.Comeager
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame (generator)
open scoped Topology
namespace Paper7.Sparse
namespace Tagged
variable {n q : ℕ} {V : Type}
variable [TopologicalSpace V] [MulAction (Γ n) V] [ContinuousConstSMul (Γ n) V]
  (cl : ∀ i : Palette n, IsClopen {x : V | generator i • x ≠ x})

def chart : Chart (Bool × Palette n) (Space V) where
  τ p := ⟨⟨exchange p.1 p.2,exchange p.1 p.2,twice p.1 p.2,twice p.1 p.2⟩,
    continuous p.1 p.2 (cl p.2),continuous p.1 p.2 (cl p.2)⟩
  inv p := twice p.1 p.2
  side := side
  flip p := changes p.1 p.2

theorem crosses (a : Bool) (x y : V) :
    (chart cl).edge (.inl (a,x)) (.inr y) ↔ (graph n V).Adj x y := by
  rw [← across]
  constructor
  · rintro ⟨_,⟨b,i⟩,e⟩
    exact ⟨b,i,e⟩
  · rintro ⟨b,i,e⟩
    exact ⟨by simp,(b,i),e⟩

theorem opposite {x y : Space V} (h : (chart cl).edge x y) : side x ≠ side y := by
  obtain ⟨hn,i,rfl⟩ := h
  exact Ne.symm ((chart cl).flip i x hn.symm)

theorem whole [(graph n V).LocallyFinite] (A : Finset (Space V)) :
    (chart cl).N univ A =
      (fromRight (graph n V) A.toRight).disjSum (fromLeft (graph n V) A.toLeft) := by
  ext v
  simp only [Chart.mem_N,mem_univ,true_and]
  rcases v with ⟨a,x⟩ | y
  · rw [Finset.inl_mem_disjSum,right_iff]
    constructor
    · rintro ⟨(⟨b,z⟩ | y),h,e⟩
      · exact (opposite cl e rfl).elim
      · exact ⟨y,Finset.mem_toRight.mpr h,(crosses cl _ _ _).mp ((chart cl).edge_symm e)⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨.inr y,Finset.mem_toRight.mp hy,(chart cl).edge_symm ((crosses cl _ _ _).mpr e)⟩
  · rw [Finset.inr_mem_disjSum,left_iff]
    constructor
    · rintro ⟨(⟨b,z⟩ | x),h,e⟩
      · exact ⟨(b,z),Finset.mem_toLeft.mpr h,(crosses cl _ _ _).mp e⟩
      · exact (opposite cl e rfl).elim
    · rintro ⟨p,hp,e⟩
      exact ⟨.inl p,Finset.mem_toLeft.mp hp,(crosses cl _ _ _).mpr e⟩

theorem expands [(graph n V).LocallyFinite] (forest : (graph n V).IsAcyclic)
    (reg : (graph n V).IsRegularOfDegree q) (hq : 5 ≤ q) (A : Finset (Space V)) :
    2*A.card ≤ ((chart cl).N univ A).card := by
  obtain ⟨l,r⟩ := tagged_expansion _ forest reg hq
  rw [whole cl,Finset.card_disjSum]
  have hl := l A.toLeft
  have hr := r A.toRight
  have e : A.toLeft.card + A.toRight.card = A.card := Finset.card_toLeft_add_card_toRight
  omega

def left (b : Bool) (x : V) : Space V := .inl (b,x)
def right (x : V) : Space V := .inr x

theorem open_left (b : Bool) : IsOpenMap (left (V := V) b) := by
  apply isOpenMap_inl.comp (f := fun x : V => (b,x))
  intro U hU
  have e : (fun x => (b,x)) '' U = ({b} : Set Bool) ×ˢ U := by
    ext ⟨c,x⟩
    simp [eq_comm,and_comm]
  rw [e]
  exact (isOpen_discrete _).prod hU

variable [MeasurableSpace V]

theorem restrict (full : (chart cl).Full) : MatchesOffMeagre (graph n V) := by
  obtain ⟨R,mR,edge,symm,unique,small⟩ := full
  let P := fun b => {p : V × V | (left b p.1,right p.2) ∈ R}
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · intro b
    have l : Measurable (left (V := V) b) :=
      measurable_inl.comp (measurable_const.prodMk measurable_id)
    exact ((l.comp measurable_fst).prodMk (measurable_inr.comp measurable_snd)) mR
  · intro b x y h
    exact (crosses cl _ _ _).mp (edge _ _ h)
  · intro b x y z h e
    exact Sum.inr.inj (unique (left b x) (right y) (right z) h e)
  · intro b c x z y h e
    exact Prod.mk.inj (Sum.inl.inj
      (unique (right y) (left b x) (left c z) (symm _ _ h) (symm _ _ e)))
  · intro b
    have l : Continuous (left (V := V) b) :=
      continuous_inl.comp (continuous_const.prodMk continuous_id)
    apply (small.preimage_of_isOpenMap l (open_left b)).mono
    rintro x hx ⟨(p | y),h⟩
    · exact opposite cl (edge _ _ h) rfl
    · exact hx ⟨y,h⟩
  · have r : Continuous (right (V := V)) := continuous_inr
    apply (small.preimage_of_isOpenMap r isOpenMap_inr).mono
    rintro y hy ⟨(⟨b,x⟩ | x),h⟩
    · exact hy ⟨b,x,symm _ _ h⟩
    · exact opposite cl (edge _ _ h) rfl

end Tagged

/-- The graph in Proposition 4 has a finite chart of continuous
involutions and satisfies the required twofold expansion. -/
theorem tagged {n q : ℕ} {V : Type} [TopologicalSpace V] [MeasurableSpace V]
    [T2Space V] [MulAction (Γ n) V] [ContinuousConstSMul (Γ n) V]
    [(graph n V).LocallyFinite] (forest : (graph n V).IsAcyclic)
    (reg : (graph n V).IsRegularOfDegree q) (hq : 5 ≤ q) :
    ∃ C : Chart (Bool × Palette n) ((Bool × V) ⊕ V),
      (∀ A : Finset ((Bool × V) ⊕ V), 2*A.card ≤ (C.N Set.univ A).card) ∧
      (C.Full → MatchesOffMeagre (graph n V)) := by
  have cl := Tagged.moving_clopen reg
  exact ⟨Tagged.chart cl,Tagged.expands cl forest reg hq,Tagged.restrict cl⟩

end Paper7.Sparse
