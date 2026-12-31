import Paper9.StabilizerAgreement

/-! §8.2. A row is a partial equivalence relation with a finite
bound on displacements and clopen edge predicates on a subgroup.
The active set consists of points related to themselves. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {X G I : Type} [TopologicalSpace X]

theorem LC.conj {a b : X → Prop} (h : LC a) (k : LC b) : LC fun x => a x ∧ b x := by
  intro x
  filter_upwards [h x,k x] with y e f
  rw [e,f]

theorem LC.disj {a b : X → Prop} (h : LC a) (k : LC b) : LC fun x => a x ∨ b x := by
  intro x
  filter_upwards [h x,k x] with y e f
  rw [e,f]

theorem lc_exists (F : Finset I) {f : I → X → Prop} (h : ∀ i ∈ F, LC (f i)) :
    LC (fun x => ∃ i ∈ F, f i x) := by
  intro x
  filter_upwards [F.eventually_all.mpr fun i hi => h i hi x] with y e
  exact propext ⟨fun ⟨i,hi,a⟩ => ⟨i,hi,Eq.mp (e i hi) a⟩,
    fun ⟨i,hi,a⟩ => ⟨i,hi,Eq.mpr (e i hi) a⟩⟩

theorem lc_all [Finite I] {f : I → X → Prop} (h : ∀ i, LC (f i)) :
    LC (fun x => ∀ i, f i x) := by
  intro x
  have e : ∀ᶠ y in 𝓝 x, ∀ i, f i y = f i x := eventually_all.mpr fun i => h i x
  filter_upwards [e] with y hy
  exact propext (forall_congr' fun i => iff_of_eq (hy i))

theorem LC.clopen {f : X → Prop} (h : LC f) : IsClopen {x | f x} := by
  constructor
  · apply isOpen_compl_iff.mp
    exact isOpen_iff_eventually.mpr fun x hx => (h x).mono fun y hy e => hx (Eq.mp hy e)
  exact isOpen_iff_eventually.mpr fun x hx => (h x).mono fun y hy => Eq.mpr hy hx

structure Row (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (D : Subgroup G) where
  E : X → X → Prop
  sym : ∀ {x y}, E x y → E y x
  trans : ∀ {x y z}, E x y → E y z → E x z
  M : Finset G
  sub : ∀ g ∈ M, g ∈ D
  bound : ∀ x y, E x y → ∃ g ∈ M, g • x = y
  edge : ∀ g ∈ D, LC (fun x => E x (g • x))

variable [Group G] [MulAction G X] {D : Subgroup G}

namespace Row
variable (r : Row G X D)

def active (x : X) : Prop := r.E x x
def links (A : Finset G) : Prop :=
  ∀ g ∈ A, ∀ x, r.active x → r.active (g • x) → r.E x (g • x)

theorem left {x y : X} (h : r.E x y) : r.active x := r.trans h (r.sym h)

theorem right {x y : X} (h : r.E x y) : r.active y := r.trans (r.sym h) h

theorem lc : LC r.active := by
  have e := r.edge 1 D.one_mem
  simp only [one_smul] at e
  exact e

def restrict [ContinuousConstSMul G X] (f : X → Prop) (h : LC f) : Row G X D where
  E x y := f x ∧ f y ∧ r.E x y
  sym e := ⟨e.2.1,e.1,r.sym e.2.2⟩
  trans a b := ⟨a.1,b.2.1,r.trans a.2.2 b.2.2⟩
  M := r.M
  sub := r.sub
  bound x y e := r.bound x y e.2.2
  edge g hg := h.conj ((h.comp (continuous_const_smul g)).conj (r.edge g hg))

def meets (f : X → Prop) (x : X) := ∃ y, r.E x y ∧ f y

theorem meets_lc [ContinuousConstSMul G X] {f : X → Prop} (h : LC f) :
    LC (r.meets f) := by
  have e : r.meets f = fun x => ∃ g ∈ r.M, r.E x (g • x) ∧ f (g • x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,h,f⟩
      obtain ⟨g,hg,rfl⟩ := r.bound _ _ h
      exact ⟨g,hg,h,f⟩
    rintro ⟨g,_,a,b⟩
    exact ⟨_,a,b⟩
  rw [e]
  exact lc_exists _ fun g hg =>
    (r.edge g (r.sub g hg)).conj (h.comp (continuous_const_smul g))

end Row

def DimRows (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    (D : Subgroup G) (b : ℕ) :=
  ∀ A : Finset G, (∀ g ∈ A, g ∈ D) →
    ∃ r : Fin b → Row G X D, (∀ i, (r i).links A) ∧ ∀ x, ∃ i, (r i).active x

end Paper9.Embed
