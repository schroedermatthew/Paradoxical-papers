import Paper6.MarkGood
import Paper5.ShapeOuter

/-!
# Mark geometry, §§5.2–5.4

Index j represents scale j+1 and k represents row k+1. We use the
shapes and lists of Paper 5. Here the graph varies with the base
point and only admissible sites have to be covered.
-/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {M : ℕ → Set Γ} {n i j k : ℕ}

structure Geometry (D : Proper S) (J : ℕ → Shape Γ) (n : ℕ) : Prop where
  one : ∀ i < n, 1 ∈ (J i).B
  inner : ∀ i < n, ListOK J i (J i).B (J i).inner
  gap : ∀ i < n, 3 ≤ (J i).L
  diam : ∀ i < n, ∀ a ∈ (J i).B, ∀ b ∈ (J i).B, D.d a b ≤ (J i).diam
  mono : ∀ i j, i ≤ j → j < n → (J i).L ≤ (J j).L
  radius : ∀ i < n, T (J i) + Q J i + (J i).a + (J i).diam ≤ (J i).R

/-- (M2), with the smaller mark first. -/
def Separated (D : Proper S) (J : ℕ → Shape Γ) (M : ℕ → Set Γ) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → ∀ g ∈ M i, ∀ h ∈ M j, (g,i) ≠ (h,j) →
    (h⁻¹*g,i) ∉ (J j).inner → ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y

def Nested (J : ℕ → Shape Γ) (M : ℕ → Set Γ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ g ∈ M i, ∀ u j, (u,j) ∈ (J i).inner → g*u ∈ M j

theorem Geometry.center (hr : Geometry D J n) (hi : i < n) (g : Γ) : g ∈ hole J g i :=
  (mem_hole J _ _ _).mpr ⟨1,hr.one i hi,mul_one _⟩

theorem Geometry.inside (hr : Geometry D J n) {g h : Γ}
    (hj : j < n) (e : (h⁻¹*g,i) ∈ (J j).inner) : hole J g i ⊆ hole J h j := by
  simpa using copy_subset J (g := h) (hr.inner j hj _ _ e).2.1

theorem Geometry.rad (hr : Geometry D J n) {g x : Γ}
    (hi : i < n) (hx : x ∈ hole J g i) : D.d g x ≤ (J i).diam := by
  obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hx
  simpa using (D.left g 1 u).trans_le (hr.diam i hi 1 (hr.one i hi) u hu)

/-- (13), separation of outer marks. -/
theorem outer_distance (hs : Separated D J M n) {g h : Γ}
    (hg : Outer J M n i g) (hh : Outer J M n j h)
    (le : i ≤ j) (ne : (g,i) ≠ (h,j)) :
    ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y :=
  hs i j le hh.1 _ hg.2.1 _ hh.2.1 ne (hg.2.2 _ hh.1 _ hh.2.1)

theorem outer_close (hr : Geometry D J n) (hs : Separated D J M n) {g h x y : Γ}
    (hg : Outer J M n i g) (hh : Outer J M n j h)
    (hx : x ∈ hole J g i) (hy : y ∈ hole J h j) (d : D.d x y ≤ 3) :
    (g,i) = (h,j) := by
  by_contra ne
  rcases le_total i j with le|le
  · exact (not_lt_of_ge (d.trans (hr.gap i hg.1))) (outer_distance hs hg hh le ne _ hx _ hy)
  rw [D.symm] at d
  exact (not_lt_of_ge (d.trans (hr.gap j hh.1))) (outer_distance hs hh hg le (Ne.symm ne) _ hy _ hx)


/-- (13), including uniqueness. Climb strictly increasing scales and
use transitivity of the lists to retain the starting mark. -/
theorem outer13 (hr : Geometry D J n) (hs : Separated D J M n)
    (hi : i < n) {g : Γ} (hg : g ∈ M i) :
    ∃! p : Mark Γ, Outer J M n p.2 p.1 ∧
      ((g,i) = p ∨ (p.1⁻¹*g,i) ∈ (J p.2).inner) := by
  have ex : ∃ j h, Outer J M n j h ∧ ((g,i) = (h,j) ∨ (h⁻¹*g,i) ∈ (J j).inner) := by
    induction fuel : n-i using Nat.strong_induction_on generalizing i g with
    | ind t ih =>
      by_cases e : Outer J M n i g
      · exact ⟨i,g,e,.inl rfl⟩
      have : ¬ ∀ j < n, ∀ h ∈ M j, (h⁻¹*g,i) ∉ (J j).inner := fun k => e ⟨hi,hg,k⟩
      push Not at this
      obtain ⟨j,hj,h,hh,mem⟩ := this
      obtain ⟨r,u,hu,eq|sub⟩ := ih (n-j) (by have := (hr.inner j hj _ _ mem).1; omega) hj hh rfl
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨_,_,hu,.inr mem⟩
      · exact ⟨_,_,hu,.inr (by simpa [mul_assoc] using
          (hr.inner r hu.1 _ _ sub).2.2 _ _ mem)⟩
  have center (p : Mark Γ) (ho : Outer J M n p.2 p.1)
      (e : (g,i) = p ∨ (p.1⁻¹*g,i) ∈ (J p.2).inner) : g ∈ hole J p.1 p.2 := by
    rcases e with rfl|e
    · exact hr.center hi g
    exact hr.inside ho.1 e (hr.center hi g)
  obtain ⟨j,h,ho,e⟩ := ex
  refine ⟨(h,j),⟨ho,e⟩,fun p hp => ?_⟩
  exact outer_close hr hs hp.1 ho (center p hp.1 hp.2) (center (h,j) ho e)
    (by rw [D.self]; omega)

def protectedAt (J : ℕ → Shape Γ) (M : ℕ → Set Γ) (k n : ℕ) : Set Γ :=
  {x | ∃ i, k ≤ i ∧ i < n ∧ ∃ g ∈ M i, x ∈ hole J g i}

theorem byOuter (hr : Geometry D J n) (hs : Separated D J M n) {x : Γ} :
    x ∈ protectedAt J M k n ↔ ∃ i, k ≤ i ∧ ∃ g, Outer J M n i g ∧ x ∈ hole J g i := by
  constructor
  · rintro ⟨i,hk,hi,g,hg,hx⟩
    obtain ⟨⟨h,j⟩,⟨ho,e⟩,_⟩ := outer13 hr hs hi hg
    change (g,i) = (h,j) ∨ (h⁻¹*g,i) ∈ (J j).inner at e
    rcases e with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨_,hk,_,ho,hx⟩
    exact ⟨_,hk.trans (hr.inner j ho.1 _ _ e).1.le,_,ho,hr.inside ho.1 e hx⟩
  · rintro ⟨i,hk,g,ho,hx⟩
    exact ⟨i,hk,ho.1,g,ho.2.1,hx⟩

end Paper6
