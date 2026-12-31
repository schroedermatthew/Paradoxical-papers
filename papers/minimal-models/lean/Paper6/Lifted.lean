import Paper6.Retained

/-! # The lifted forest (§§4.3, 10.2)
A positive edge advances by a permutation of the finite layer set. -/
noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Grove Paper5.Exterior
variable {Γ X L : Type} [Group Γ] [MulAction Γ X]
  {m : ℕ} (d : Basis Γ m) (advance : Equiv.Perm L)

def go (v : V Γ L) (j : Index m) : V Γ L := ⟨v.pos * d.pos j, advance v.layer⟩

theorem go_injective (v : V Γ L) : Function.Injective (go d advance v) := by
  intro i j h
  have eq : v.pos * d.step (i,true) = v.pos * d.step (j,true) := congrArg V.pos h
  exact (Prod.mk.inj (d.injective (mul_left_cancel eq))).1

def neighbor (v : V Γ L) (t : Letter m) : V Γ L :=
  ⟨v.pos * d.step t, if t.2 then advance v.layer else advance.symm v.layer⟩

variable (S : X → L → Finset (Index m))

def edge (x : X) (v w : V Γ L) : Prop :=
  ∃ j ∈ S (v.pos⁻¹ • x) v.layer, go d advance v j = w

theorem incident {x : X} {v w : V Γ L} (e : edge d advance S x v w ∨ edge d advance S x w v) :
    ∃ t, neighbor d advance v t = w := by
  rcases e with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
  · exact ⟨(j,true),rfl⟩
  · exact ⟨(j,false),by simp [neighbor,go]⟩

theorem leaf (x : X) (U : Finset (V Γ L)) (ne : U.Nonempty) :
    ∃ v ∈ U, ∀ a b, a ∈ U → b ∈ U →
      (edge d advance S x v a ∨ edge d advance S x a v) →
      (edge d advance S x v b ∨ edge d advance S x b v) → a = b := by
  obtain ⟨p,hp,h⟩ := d.leaf (U.image V.pos) (ne.image V.pos)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  refine ⟨v,hv,fun a b ha hb ea eb => ?_⟩
  obtain ⟨i,rfl⟩ := incident d advance S ea
  obtain ⟨j,rfl⟩ := incident d advance S eb
  exact congrArg (neighbor d advance v) (h i j (mem_image_of_mem V.pos ha)
    (mem_image_of_mem V.pos hb))

theorem asymmetric {x : X} {v w : V Γ L} (e : edge d advance S x v w) :
    ¬edge d advance S x w v := by
  obtain ⟨i,_,rfl⟩ := e
  rintro ⟨j,_,back⟩
  have eq : v.pos * d.pos i * d.pos j = v.pos := congrArg V.pos back
  have hr : d.step (i,true) = d.step (j,false) := by
    rw [d.step_false,d.step_true]
    exact eq_mul_inv_of_mul_eq (show d.pos i * d.pos j = 1 from
      mul_left_cancel (a := v.pos) (by rw [← mul_assoc,eq,mul_one])) |>.trans (one_mul _)
  exact Bool.noConfusion (Prod.mk.inj (d.injective hr)).2

structure Selection (X L : Type) [TopologicalSpace X] [MulAction Γ X]
    (d : Basis Γ m) (advance : Equiv.Perm L) where
  active : X → L → Prop
  chosen : X → L → Finset (Index m)
  lc : ∀ l j, IsClopen {x | j ∈ chosen x l}
  source : ∀ x l j, j ∈ chosen x l → active x l
  target : ∀ x l j, j ∈ chosen x l → active ((d.pos j)⁻¹ • x) (advance l)
  degree : ∀ x l, active x l → 2 ≤ (chosen x l).card

namespace Selection
variable [TopologicalSpace X] {d advance} [Fintype L] (P : Selection X L d advance)

/-- §10.2. The selected lifted edges meet all assumptions of Paper 5, Lemma 7. -/
def hyp : Hypotheses Γ X L where
  active x v := P.active (v.pos⁻¹ • x) v.layer
  edge := edge d advance P.chosen
  reps := univ.image fun p : L × Index m => (V.mk 1 p.1,go d advance (V.mk 1 p.1) p.2)
  cover := by
    rintro x ⟨g,l⟩ _ ⟨i,_,rfl⟩
    refine ⟨_,mem_image_of_mem _ (mem_univ (l,i)),g,?_⟩
    change (V.mk (g*1) l,V.mk (g*(1*d.pos i)) (advance l)) = _
    simp [go]
  cl := by
    rintro _ he
    obtain ⟨⟨l,i⟩,_,rfl⟩ := mem_image.mp he
    have eq : {x | edge d advance P.chosen x (V.mk 1 l) (go d advance (V.mk 1 l) i)} =
        {x | i ∈ P.chosen x l} := by
      ext x
      simp [edge,(go_injective d advance (V.mk 1 l)).eq_iff]
    exact eq.symm ▸ P.lc l i
  eqv := by
    rintro g x ⟨v,l⟩ ⟨w,k⟩
    change edge d advance P.chosen (g • x) ⟨g*v,l⟩ ⟨g*w,k⟩ ↔ _
    simp [edge,go,mul_inv_rev,mul_smul,mul_assoc]
  ends := by
    rintro x v _ ⟨i,hi,rfl⟩
    refine ⟨P.source _ _ _ hi,?_⟩
    simpa [go,mul_inv_rev,mul_smul] using P.target _ _ _ hi
  asymm := asymmetric d advance P.chosen
  branching := by
    intro x v active
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (P.degree _ _ active)
    exact ⟨_,_,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩, (go_injective d advance v).ne hij⟩
  leaf := leaf d advance P.chosen

variable [ContinuousConstSMul Γ X]

theorem rank (x : X) (l : L) (ha : P.active x l) :
    P.hyp.family.rank ⟨1,l⟩ x = ((P.chosen x l).card : ℤ) - 1 := by
  let v : V Γ L := ⟨1,l⟩
  have active : P.hyp.family.active x v := (P.hyp.active_iff x v).mpr
    (show P.active ((1:Γ)⁻¹ • x) l by simpa)
  have eq : (P.hyp.family.nbr v).filter (P.hyp.family.edge x v) =
      (P.chosen x l).image (go d advance v) := by
    ext w
    rw [mem_filter,mem_image]
    have h : P.hyp.family.edge x v w ↔ ∃ i ∈ P.chosen x l, go d advance v i = w := by
      change edge d advance P.chosen x v w ↔ _
      simp [edge,v]
    exact ⟨fun he => h.mp he.2, fun he => ⟨P.hyp.family.bound (Or.inl (h.mpr he)),h.mpr he⟩⟩
  change P.hyp.family.r x v = _
  rw [Family.r,ite_eq_left active,eq,card_image_of_injective _ (go_injective d advance v)]

end Selection
end Paper6.Lift
