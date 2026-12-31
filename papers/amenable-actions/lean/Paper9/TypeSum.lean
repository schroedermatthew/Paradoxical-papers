import Paper9.TypeStacks

/-! §2.1. Equidecomposition, relabeling and disjoint sums on representatives. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

/-- Packings, and bijective packings respectively. -/
def Into (G : Type) [Group G] [MulAction G X] (A B : Stack C) :=
  ∃ f : A.Pt → B.Pt, Function.Injective f ∧ Nonempty (Cover G f)

def Same (G : Type) [Group G] [MulAction G X] (A B : Stack C) :=
  ∃ f : A.Pt ≃ B.Pt, Nonempty (Cover G (⇑f))

theorem Same.into (p : Same G A B) : Into G A B := by
  obtain ⟨f,r⟩ := p
  exact ⟨f,f.injective,r⟩

theorem Into.trans (p : Into G A B) (q : Into G B D) (law : Law G C) : Into G A D := by
  obtain ⟨f,i,⟨u⟩⟩ := p
  obtain ⟨g,j,⟨v⟩⟩ := q
  exact ⟨g ∘ f,j.comp i,⟨u.comp v law⟩⟩

theorem Same.refl (G : Type) [Group G] [MulAction G X] (A : Stack C) : Same G A A :=
  ⟨Equiv.refl _,⟨Cover.sheets G _ id (fun _ => rfl)⟩⟩

theorem Same.symm (p : Same G A B) (law : Law G C) : Same G B A := by
  obtain ⟨f,⟨r⟩⟩ := p
  exact ⟨f.symm,⟨r.inverse law⟩⟩

theorem Same.trans (p : Same G A B) (q : Same G B D) (law : Law G C) : Same G A D := by
  obtain ⟨f,⟨u⟩⟩ := p
  obtain ⟨g,⟨v⟩⟩ := q
  exact ⟨f.trans g,⟨u.comp v law⟩⟩

/-- Renaming the sheets, possibly adjoining empty sheets. -/
theorem rename (G : Type) [Group G] [MulAction G X] (σ : A.I ↪ B.I)
    (h : ∀ x i, (x,σ i) ∈ B.carrier ↔ (x,i) ∈ A.carrier)
    (onto : ∀ x j, (x,j) ∈ B.carrier → ∃ i, σ i = j) : Same G A B := by
  let f (a : A.Pt) : B.Pt := ⟨(a.val.1,σ a.val.2),(h _ _).mpr a.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      obtain ⟨x,i⟩ := Prod.mk.inj (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext x (σ.injective i))
    · rintro ⟨⟨x,j⟩,m⟩
      obtain ⟨i,rfl⟩ := onto _ _ m
      exact ⟨⟨(x,i),(h _ _).mp m⟩,rfl⟩
  exact ⟨Equiv.ofBijective f bij,⟨Cover.sheets G _ σ (fun _ => rfl)⟩⟩

theorem permute (G : Type) [Group G] [MulAction G X] (σ : A.I ≃ B.I)
    (h : ∀ x i, (x,σ i) ∈ B.carrier ↔ (x,i) ∈ A.carrier) : Same G A B :=
  rename G σ.toEmbedding h fun _ j _ => σ.surjective j

namespace Stack

/-- Disjoint copy of each summand, padding the other with empty sheets. -/
def plus (A B : Stack C) : Stack C where
  I := A.I ⊕ B.I
  carrier := {p | Sum.elim (fun i => (p.1,i) ∈ A.carrier) (fun j => (p.1,j) ∈ B.carrier) p.2}
  adm := Sum.rec A.adm B.adm

def left (B : Stack C) (a : A.Pt) : (A.plus B).Pt :=
  ⟨(a.val.1,Sum.inl a.val.2),a.property⟩

def right (A : Stack C) (b : B.Pt) : (A.plus B).Pt :=
  ⟨(b.val.1,Sum.inr b.val.2),b.property⟩

theorem left_inj (A B : Stack C) : Function.Injective (left (A := A) B) := by
  intro a b e
  obtain ⟨x,i⟩ := Prod.mk.inj (congrArg Subtype.val e)
  exact Subtype.ext (Prod.ext x (Sum.inl.inj i))

theorem right_inj (A B : Stack C) : Function.Injective (right (B := B) A) := by
  intro a b e
  obtain ⟨x,i⟩ := Prod.mk.inj (congrArg Subtype.val e)
  exact Subtype.ext (Prod.ext x (Sum.inr.inj i))

theorem split {p : (A.plus B).Pt} : (∃ a, p = left B a) ∨ ∃ b, p = right A b := by
  rcases p with ⟨⟨x,i|j⟩,h⟩
  · exact Or.inl ⟨⟨(x,i),h⟩,rfl⟩
  · exact Or.inr ⟨⟨(x,j),h⟩,rfl⟩

def join (f : A.Pt → D.Pt) (g : B.Pt → D.Pt) : (A.plus B).Pt → D.Pt
  | ⟨⟨x,.inl i⟩,h⟩ => f ⟨(x,i),h⟩
  | ⟨⟨x,.inr j⟩,h⟩ => g ⟨(x,j),h⟩

/-- Combine two chart families with disjoint ranges filling the target. -/
theorem glue {f : A.Pt → D.Pt} {g : B.Pt → D.Pt}
    (p : Cover G f) (q : Cover G g) (hf : Function.Injective f) (hg : Function.Injective g)
    (dis : ∀ a b, f a ≠ g b) (all : ∀ d, (∃ a, f a = d) ∨ ∃ b, g b = d) :
    Same G (A.plus B) D := by
  have bij : Function.Bijective (join f g) := by
    constructor
    · intro x y
      rcases split (p := x) with ⟨a,rfl⟩|⟨b,rfl⟩ <;>
        rcases split (p := y) with ⟨c,rfl⟩|⟨d,rfl⟩
      · exact fun e => congrArg (left B) (hf e)
      · exact fun e => (dis a d e).elim
      · exact fun e => (dis c b e.symm).elim
      exact fun e => congrArg (right A) (hg e)
    · intro d
      rcases all d with ⟨a,rfl⟩|⟨b,rfl⟩
      · exact ⟨left B a,rfl⟩
      exact ⟨right A b,rfl⟩
  refine ⟨Equiv.ofBijective _ bij,⟨⟨p.K ⊕ q.K,
    Sum.elim (Sum.inl ∘ p.i) (Sum.inr ∘ q.i), Sum.elim p.j q.j,
    Sum.elim p.g q.g, Sum.elim p.U q.U,?_,?_,?_⟩⟩⟩
  · exact Sum.rec p.adm q.adm
  · intro s
    rcases split (p := s) with ⟨a,rfl⟩|⟨b,rfl⟩
    · obtain ⟨k,i,m⟩ := p.covers a
      exact ⟨.inl k,congrArg Sum.inl i,m⟩
    obtain ⟨k,i,m⟩ := q.covers b
    exact ⟨.inr k,congrArg Sum.inr i,m⟩
  · rintro (k|k) x hx
    · obtain ⟨a,e,m⟩ := p.acts k x hx
      exact ⟨left B a,by simp [left,e]; rfl,m⟩
    obtain ⟨b,e,m⟩ := q.acts k x hx
    exact ⟨right A b,by simp [right,e]; rfl,m⟩

end Stack

open Stack

theorem Same.plus (p : Same G A B) (q : Same G D E) (law : Law G C) :
    Same G (A.plus D) (B.plus E) := by
  obtain ⟨f,⟨u⟩⟩ := p
  obtain ⟨g,⟨v⟩⟩ := q
  refine glue (u.comp (Cover.sheets G (left E) Sum.inl (fun _ => rfl)) law)
    (v.comp (Cover.sheets G (right B) Sum.inr (fun _ => rfl)) law)
    ((left_inj B E).comp f.injective) ((right_inj B E).comp g.injective) ?_ ?_
  · intro a b e
    exact Sum.inl_ne_inr (Prod.mk.inj (congrArg Subtype.val e)).2
  intro d
  rcases split (p := d) with ⟨a,rfl⟩|⟨b,rfl⟩
  · exact Or.inl ⟨f.symm a,congrArg (left E) (f.apply_symm_apply a)⟩
  exact Or.inr ⟨g.symm b,congrArg (right B) (g.apply_symm_apply b)⟩

end Paper9.Cut.Types
