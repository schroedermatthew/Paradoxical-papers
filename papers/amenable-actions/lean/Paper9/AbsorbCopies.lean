import Paper9.AbsorbRange
import Paper9.AbsorbDefs

/-! §6.3. Construct the copies and the shift of the copies. The
source parameter space includes a distinguished summand for the
original exceptional set. The target omits this summand. -/

open Set OnePoint
namespace Paper9.Absorb
variable {X : Type} [TopologicalSpace X] {E R : X → X → Prop} {Y : Set X}

structure Copies (R E : X → X → Prop) (Y : Set X) where
  p : Row → Y → X
  cont : Continuous fun t : Row × Y => p t.1 t.2
  miss : ∀ i y, p i y ∉ sat R Y
  row : ∀ ⦃i j y z⦄, R (p i y) (p j z) → i = j
  inj : ∀ i : ℕ, Function.Injective (p i)
  last : ∀ y z, p ∞ y = p ∞ z
  rel : ∀ (i : ℕ) (y z : Y), R (p i y) (p i z) ↔ E y z

def Copies.carrier (d : Copies R E Y) := range fun t : Row × Y => d.p t.1 t.2

/-- Equation (14) with the additional thinness requirement. -/
theorem make_copies [MeasurableSpace X]
    (emb : EmbedsE0 (fun u v : Y => E u v))
    {q : Bits → X} (cq : Continuous q) (iq : Function.Injective q)
    (rq : ∀ u v, R (q u) (q v) ↔ E0 u v)
    (mq : ∀ u, q u ∉ sat R Y) (tq : Thin R (range q)) :
    ∃ d : Copies R E Y, Thin R d.carrier := by
  obtain ⟨f,cf,fi,ef⟩ := emb
  let d : Copies R E Y := {
    p := fun i y => q (code i (f y))
    cont := cq.comp (continuous_code.comp
      (continuous_fst.prodMk (cf.comp continuous_snd)))
    miss := fun _ _ => mq _
    row := fun _ _ _ _ h => code_index ((rq _ _).mp h)
    inj := fun i => iq.comp ((code_inj i).comp fi)
    last := fun y z => by simp
    rel := fun i y z => (rq _ _).trans ((code_iff i _ _).trans (ef y z).symm) }
  refine ⟨d,fun μ hp hi => MeasureTheory.measure_mono_null ?_ (tq μ hp hi)⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨code t.1 (f t.2),rfl⟩

namespace Copies
variable (d : Copies R E Y)

def source : Y ⊕ (Row × Y) → X := Sum.elim Subtype.val fun p => d.p p.1 p.2

def target : Y ⊕ (Row × Y) → X :=
  Sum.elim (d.p (OnePoint.some 0)) fun p => d.p (p.1.map Nat.succ) p.2

lemma continuous_source : Continuous d.source := continuous_subtypeVal.sumElim d.cont

lemma continuous_target : Continuous d.target :=
  (d.cont.comp (continuous_const.prodMk continuous_id)).sumElim
    (d.cont.comp ((continuous_next.comp continuous_fst).prodMk continuous_snd))

lemma range_source : range d.source = Y ∪ d.carrier := by
  ext x
  constructor
  · rintro ⟨y|t,rfl⟩
    · exact Or.inl y.property
    · exact Or.inr ⟨t,rfl⟩
  · rintro (h|⟨t,rfl⟩)
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr t,rfl⟩

lemma range_target : range d.target = d.carrier := by
  ext x
  constructor
  · rintro ⟨y|t,rfl⟩
    · exact ⟨(OnePoint.some 0,y),rfl⟩
    · exact ⟨(t.1.map Nat.succ,t.2),rfl⟩
  · rintro ⟨⟨i,y⟩,rfl⟩
    cases i using OnePoint.rec with
    | infty => exact ⟨.inr (∞,y),rfl⟩
    | coe n =>
      cases n with
      | zero => exact ⟨.inl y,rfl⟩
      | succ m => exact ⟨.inr (OnePoint.some m,y),rfl⟩

lemma off {x y} (hx : x ∈ d.carrier) (hy : y ∈ Y) : ¬ R x y := by
  obtain ⟨t,rfl⟩ := hx
  exact fun h => d.miss _ _ ⟨y,hy,h⟩

lemma ker (hr : Equivalence R) (x y) : d.source x = d.source y ↔ d.target x = d.target y := by
  have miss (i : Row) (u v : Y) : d.p i u ≠ v.val := by
    intro h
    exact d.miss i u ⟨v,v.property,by rw [h]; exact hr.refl _⟩
  have neq (i : Row) (u v : Y) : d.p (i.map Nat.succ) u ≠ d.p (OnePoint.some 0) v := by
    intro h
    exact next_ne_zero i (d.row (y := u) (z := v) (by rw [h]; exact hr.refl _))
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
  · exact Subtype.val_injective.eq_iff.trans (d.inj 0).eq_iff.symm
  · exact iff_of_false (miss _ _ _).symm (neq _ _ _).symm
  · exact iff_of_false (miss _ _ _) (neq _ _ _)
  · by_cases hij : i = j
    · subst j
      cases i using OnePoint.rec with
      | infty => exact iff_of_true (d.last _ _) (d.last _ _)
      | coe i => exact (d.inj i).eq_iff.trans (d.inj (i+1)).eq_iff.symm
    · refine iff_of_false (fun h => hij (d.row (y := x) (z := y) ?_)) (fun h => hij (next_inj (d.row (y := x) (z := y) ?_)))
      · rw [show d.p i x = d.p j y from h]
        exact hr.refl _
      · rw [show d.p (i.map Nat.succ) x = d.p (j.map Nat.succ) y from h]
        exact hr.refl _

end Copies
end Paper9.Absorb
