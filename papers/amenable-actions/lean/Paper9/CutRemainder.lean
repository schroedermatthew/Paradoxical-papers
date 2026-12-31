import Paper9.CutAlgebra

/-! §2.1. The order on representatives. A packing gives a bijective
packing onto an admissible part of the target stack. The remaining
pieces represent the summand to add to the source type. -/
open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut

variable {G X I J : Type} [Group G] [MulAction G X]
    {C : Set X → Prop} {A B : Set X}

namespace Chart

def output (p : Chart G C A B I J) (v : I × X) : J × X :=
  ((p.step v.1 v.2).2,(p.step v.1 v.2).1 • v.2)

/-- The pieces arriving in target row j. -/
def filled (p : Chart G C A B I J) (j : J) : Set X :=
  {y | ∃ i x, x ∈ A ∧ (p.step i x).2 = j ∧ (p.step i x).1 • x = y}

lemma filled_sub (p : Chart G C A B I J) (j : J) : p.filled j ⊆ B := by
  rintro _ ⟨i,x,hx,_,rfl⟩
  exact p.into _ _ hx

/-- Finite union of the translates of the instruction fibers. -/
theorem filled_admissible [Finite I] (p : Chart G C A B I J)
    (law : Law G C) (ha : C A) (j : J) : C (p.filled j) := by
  let := Fintype.ofFinite I
  let T (i : I) := (p.read i).1.toFinset
  let D (i : I) (v : G × J) : Set X :=
    if v.2 = j then (v.1⁻¹ • ·) ⁻¹' (A ∩ {x | p.step i x = v}) else ∅
  have eq : p.filled j = ⋃ i ∈ Finset.univ, ⋃ v ∈ T i, D i v := by
    ext y
    constructor
    · rintro ⟨i,x,hx,e,rfl⟩
      refine mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,mem_iUnion₂.mpr ⟨p.step i x,?_,?_⟩⟩
      · exact (p.read i).1.mem_toFinset.mpr (mem_range_self x)
      · simp [D,e,hx]
    · intro h
      obtain ⟨i,_,k⟩ := mem_iUnion₂.mp h
      obtain ⟨v,_,e⟩ := mem_iUnion₂.mp k
      by_cases a : v.2 = j
      · rw [show D i v = _ from ite_eq_left a] at e
        obtain ⟨b,c⟩ := e
        change p.step i (v.1⁻¹ • y) = v at c
        exact ⟨i,v.1⁻¹ • y,b,by rw [c,a],by rw [c,smul_inv_smul]⟩
      simp [D,a] at e
  rw [eq]
  refine law.someOf _ _ fun i => law.someOf _ _ fun v => ?_
  unfold D
  split
  · exact law.shift _ (law.inter ha ((p.read i).2 v))
  · simpa using law.compl law.all

theorem onto_filled (p : Chart G C A B I J) :
    BijOn p.output (univ ×ˢ A) {v | v.2 ∈ p.filled v.1} := by
  refine ⟨fun ⟨i,x⟩ h => ⟨i,x,h.2,rfl,rfl⟩,?_,?_⟩
  · rintro ⟨i,x⟩ a ⟨j,y⟩ b e
    obtain ⟨u,v⟩ := p.inj i j x y a.2 b.2 (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext u v
  rintro ⟨j,y⟩ ⟨i,x,h,e,f⟩
  exact ⟨(i,x),⟨mem_univ _,h⟩,Prod.ext e f⟩

end Chart

/-- The packing order equals the order obtained by leaving an
admissible remainder in each target row. -/
theorem packing_iff_remainder [Finite I] (law : Law G C) (ha : C A) (hb : C B) :
    Nonempty (Chart G C A B I J) ↔
    ∃ D : J → Set X, (∀ j, D j ⊆ B ∧ C (D j) ∧ C (B \ D j)) ∧
      ∃ p : Chart G C A univ I J, BijOn p.output (univ ×ˢ A) {v | v.2 ∈ D v.1} := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.filled,fun j => ?_,⟨p.step,p.read,fun _ _ _ => mem_univ _,p.inj⟩,p.onto_filled⟩
    have a := p.filled_admissible law ha j
    exact ⟨p.filled_sub j,a,law.inter hb (law.compl a)⟩
  rintro ⟨D,h,p,b⟩
  exact ⟨⟨p.step,p.read,fun i x a => (h (p.step i x).2).1
    (b.1 (show (i,x) ∈ univ ×ˢ A from ⟨mem_univ _,a⟩)),p.inj⟩⟩

end Paper9.Cut
