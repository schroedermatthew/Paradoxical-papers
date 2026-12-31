import FiniteDeadlines.Adding

/-! # §5. The last bad digit and the finite partition at a specified level -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


def last (x : B.X) := Nat.find x.property.2.2

theorem after (x : B.X) : B.Tail x.val (last x) := Nat.find_spec x.property.2.2

theorem last_le (x : B.X) {j : ℕ} (h : B.Tail x.val j) : last x ≤ j :=
  Nat.find_min' x.property.2.2 h

theorem m_last (B : Plan) : Measurable (last (B := B)) := by
  exact Measurable.find (f := fun i (_ : B.X) => i)
    (p := fun i (x : B.X) => B.Tail x.val i) (fun _ => measurable_const)
    (fun i => ((B.m_tail i).comp measurable_subtypeVal).setOf) (fun x => x.property.2.2)

theorem down (x y : B.X) (i : ℕ) (e : x.val (i+1) = y.val (i+1)) : x.val i = y.val i := by
  have d := x.property.2.1 i
  rw [e] at d
  have w := dvd_sub d (y.property.2.1 i)
  rw [sub_sub_sub_cancel_left] at w
  exact (cut_fixed (x.property.1 i)).symm.trans ((cut_same w).trans (cut_fixed (y.property.1 i)))

theorem earlier (x y : B.X) {n : ℕ} (e : x.val n = y.val n) (i : ℕ) (hi : i ≤ n) :
    x.val i = y.val i := by
  induction n generalizing i with
  | zero => simpa [show i = 0 by omega] using e
  | succ n ih =>
    rcases hi.eq_or_lt with rfl|l
    · exact e
    exact ih (down _ _ _ e) i (by omega)

def same (m : ℕ) (x y : B.X) :=
  ∀ i, m ≤ i → y.val i - x.val i = y.val m - x.val m

theorem same_move {x y : B.X} {m : ℕ} (e : same m x y) :
    z (y.val m - x.val m) • x = y := by
  let g := z (y.val m - x.val m)
  have late (i : ℕ) (hi : m ≤ i) : (g • x).val i = y.val i := by
    rw [act]
    have w : x.val i + g.toAdd = y.val i := by
      change x.val i + (y.val m - x.val m) = y.val i
      have := e i hi
      omega
    rw [w]
    exact cut_fixed (y.property.1 i)
  exact Subtype.ext (funext fun i => (le_total m i).elim (late i) (earlier _ _ (late m le_rfl) i))

/-- With last bad position l, forget through level l+1. For l=0
and for l larger than the stage use a singleton. -/
def level (B : Plan) (k : ℕ) : Setoid B.X where
  r x y := x = y ∨ last x = last y ∧ 1 ≤ last x ∧ last x ≤ k ∧ same (last x+1) x y
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl|⟨a,b,c,d⟩)
      · exact Or.inl rfl
      refine Or.inr ⟨a.symm,by omega,by omega,?_⟩
      rw [← a]
      intro i hi
      have := d i hi
      omega
    trans := by
      rintro x y t (rfl|⟨a,b,c,d⟩) u
      · exact u
      rcases u with rfl|⟨f,_,_,g⟩
      · exact Or.inr ⟨a,b,c,d⟩
      refine Or.inr ⟨a.trans f,b,c,fun i hi => ?_⟩
      rw [← a] at g
      have := d i hi
      have := g i hi
      omega }

theorem nested {x y : B.X} {k l : ℕ} (h : k ≤ l) (e : B.level k x y) : B.level l x y := by
  rcases e with rfl|⟨a,b,c,d⟩
  · exact Or.inl rfl
  exact Or.inr ⟨a,b,c.trans h,d⟩

theorem inside {x y : B.X} {k : ℕ} (e : B.level k x y) :
    MulAction.orbitRel Z B.X x y := by
  rcases e with rfl|⟨_,_,_,d⟩
  · exact ⟨1,one_smul _ _⟩
  exact ⟨_,inv_smul_eq_iff.mpr (same_move d).symm⟩

end Plan
end FiniteDeadlines.Clockwork
