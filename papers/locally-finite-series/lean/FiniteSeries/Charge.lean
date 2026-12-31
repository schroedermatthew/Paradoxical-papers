import FiniteSeries.Components
import Mathlib.Algebra.BigOperators.Fin

/-! # §4.2. Each separating output can be charged to a different separating input -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls

/-- Number of partitions separating x and y. -/
def loss {m : ℕ} (R : Fin m → Part X) (x y : X) :=
  (Finset.univ.filter (fun i => ¬ (R i).r x y)).card

/-- Right side of (6) controls the left side by an injection of separating indices. -/
theorem charge {m d : ℕ} (R : Fin m → Part X) (P : Fin d → Part X) (x y : X)
    (w : Fin d → Fin m → Prop)
    (witness : ∀ j, ¬ (P j).r x y → ∃ i, w j i)
    (hit : ∀ j i, w j i → ¬ (R i).r x y)
    (once : ∀ j k i, j < k → w j i → ¬ w k i) :
    loss P x y ≤ loss R x y := by
  let S := Finset.univ.filter (fun j => ¬ (P j).r x y)
  let T := Finset.univ.filter (fun i => ¬ (R i).r x y)
  choose f hf using fun j : ↥S => witness j.val (Finset.mem_filter.mp j.prop).2
  let g (j : ↥S) : ↥T := ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit _ _ (hf j)⟩⟩
  have inj : Function.Injective g := by
    intro j k he
    have eq : f j = f k := congrArg Subtype.val he
    have h := hf k
    rw [← eq] at h
    rcases lt_trichotomy j.val k.val with l|l|l
    · exact (once _ _ _ l (hf j) h).elim
    · exact Subtype.ext l
    · exact (once _ _ _ l h (hf j)).elim
  have card := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe] at card
  exact card

variable (D : Balls G) {m a s : ℕ} (R : Fin m → Part X)
    (hr : ∀ i, D.Bounded (R i) s) (C : D.Cover X m a)

def W (s j : ℕ) (i : Fin m) (x : X) :=
  ∃ z, (R i).r x z ∧ ∃ u, C.U i u ∧ D.Near (3*j*s) z u

theorem enters (j : ℕ) (i : Fin m) {x u : X} (hu : C.U i u) (near : D.Near (3*j*s) x u) :
    D.W R C s j i x := ⟨x,(R i).refl _,u,hu,near⟩

include hr in
theorem close {j : ℕ} {i : Fin m} {x : X} (h : D.W R C s j i x) :
    ∃ u, C.U i u ∧ D.Near ((3*j+1)*s) x u := by
  obtain ⟨z,r,u,hu,e⟩ := h
  refine ⟨u,hu,((hr i _ _ r).trans e).mono ?_⟩
  rw [Nat.add_mul (3*j) 1 s,one_mul]
  omega

include hr in
theorem measurable_W [MeasurableConstSMul G X] (j : ℕ) (i : Fin m) :
    Measurable (D.W R C s j i) := by
  have e : D.W R C s j i = fun x => ∃ g : ↥(D.B s), (R i).r x (g.val • x) ∧
      ∃ t : ↥(D.B (3*j*s)), C.U i (t.val • (g.val • x)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨z,r,u,hu,t,ht,rfl⟩
      obtain ⟨g,hg,rfl⟩ := hr i _ _ r
      exact ⟨⟨g,hg⟩,r,⟨t,ht⟩,hu⟩
    · rintro ⟨g,r,t,h⟩
      exact ⟨_,r,_,h,t.val,t.prop,rfl⟩
  rw [e]
  exact Measurable.exists fun g =>
    ((R i).test.comp (measurable_id.prodMk (measurable_const_smul g.val))).and
    (Measurable.exists fun t =>
      (C.meas i).comp ((measurable_const_smul t.val).comp (measurable_const_smul g.val)))

include hr in
theorem later {j k : ℕ} {i : Fin m} {x y : X} (h : D.W R C s j i x)
    (n : D.Near s x y) (l : j < k) : D.W R C s k i y := by
  obtain ⟨u,hu,e⟩ := D.close R hr C h
  apply D.enters R C k i hu ((n.symm.trans e).mono _)
  rw [Nat.add_mul (3*j) 1 s,one_mul]
  have := Nat.mul_le_mul_right s (show 3*j+2 ≤ 3*k by omega)
  rw [Nat.add_mul, two_mul] at this
  omega

end Balls
end FiniteSeries
