import FiniteSeries.Ratio

/-! # §5.1. Both earlier growth tests imply the one-layer condition -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

theorem Ratio.rescale {f g : ℕ → ℕ} (r : Ratio f) (a d : ℕ)
    (sub : ∀ i j, a+d*i ≤ j → g i ≤ f j) : Ratio g := by
  intro p m
  let c := a+d*p
  obtain ⟨j,hj,t⟩ := r c (a+d*m+c)
  let n := max m (p*logStar (f j))
  have h : a+d*n ≤ j := by
    have v : a+d*(p*logStar (f j)) ≤ j := by
      by_cases b : logStar (f j) = 0
      · rw [b,mul_zero,mul_zero,add_zero]
        omega
      have l : a ≤ a*logStar (f j) := Nat.le_mul_of_pos_right _ (by omega)
      unfold c at t
      rw [add_mul,mul_assoc] at t
      omega
    unfold n
    rcases le_total m (p*logStar (f j)) with e|e
    · rwa [max_eq_right e]
    rw [max_eq_left e]
    omega
  exact ⟨n,le_max_left ..,(Nat.mul_le_mul_left p (star_mono (sub _ _ h))).trans
    (le_max_right ..)⟩

omit [Group G] in
theorem uniform_length {J : ℕ → Set G} (inc : Monotone J) {S : Finset G}
    (h : ∀ g ∈ S, ∃ i, g ∈ J i) : ∃ a : ℕ, ∀ g ∈ S, g ∈ J a := by
  choose i hi using fun x : ↥S => h x x.property
  exact ⟨Finset.univ.sup i,fun g hg =>
    inc (Finset.le_sup (f := i) (Finset.mem_univ ⟨g,hg⟩)) (hi ⟨g,hg⟩)⟩

def Generates (A : Alphabet G) := ∀ g, ∃ n : ℕ, g ∈ A.T^n

theorem length {A : Alphabet G} (h : Generates A) (S : Finset G) :
    ∃ a : ℕ, S ⊆ A.T^a := by
  obtain ⟨a,e⟩ := uniform_length (J := fun n => (↑(A.T^n) : Set G))
    (fun i j l => Finset.pow_subset_pow_right A.one l) (S := S) (fun g _ => h g)
  exact ⟨a,fun g hg => e g hg⟩

/-- The group in (7). -/
def short (A : Alphabet G) (M : Subgroup G) (n : ℕ) :=
  Subgroup.closure ((↑M : Set G) ∩ ↑(A.T^n))

variable {Q : Type} [Group Q] {π : G →* Q}

theorem short_sub (A : Alphabet G) (M : Subgroup G) (i : ℕ) :
    short A M i ≤ M := (Subgroup.closure_le _).mpr inter_subset_left

theorem short_finite (loc : LocallyFinite π) (A : Alphabet G) (i : ℕ) :
    (↑(short A π.ker i) : Set G).Finite := loc _
      ((A.T^i).finite_toSet.subset inter_subset_right) inter_subset_left

theorem ball_inclusion {A : Alphabet G} {U : Finset G} {S : Alphabet G}
    {a d : ℕ} (m : ∀ g ∈ U, g ∈ π.ker) (u : U ⊆ A.T^a) (s : S.T ⊆ A.T^d)
    (i j : ℕ) (l : a+2*d*i ≤ j) :
    Gen U S i ≤ short A π.ker j := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,g,hg,rfl⟩
  apply Subgroup.subset_closure
  refine ⟨Subgroup.Normal.conj_mem _ (m _ hg) _,?_⟩
  have h : w ∈ A.T^(d*i) := by rw [pow_mul];exact Finset.pow_subset_pow_left s hw
  have t : d*i+a+d*i ≤ j := by rw [mul_assoc] at l;omega
  exact A.words.mono t (A.words.mul (A.words.mul h (u hg)) (A.words.inv h))

theorem given_bound (loc : LocallyFinite π) (f : ℕ → ℕ)
    (r : Ratio f) (a d : ℕ) (U : Finset G) (u : ∀ g ∈ U, g ∈ π.ker)
    (S : Alphabet G) (sub : ∀ i j, a+d*i ≤ j →
      (↑(Gen U S i) : Set G).ncard ≤ f j) :
    Ratio (fun i => orderMod ⊥ (Gen U S i)) :=
  r.rescale a d (fun i j e => (Set.ncard_image_le
    (gen_finite loc le_rfl u S i)).trans (sub i j e))

/-- Equation (7) implies (1) for the single factor. -/
theorem from_ball (loc : LocallyFinite π) {A : Alphabet G} (h : Generates A)
    (r : Ratio (fun n => (↑(short A π.ker n) : Set G).ncard)) : Slow ⊥ π.ker := by
  apply (slow_iff loc le_rfl ⊥).mpr
  intro U u S
  obtain ⟨a,la⟩ := length h U
  obtain ⟨d,ld⟩ := length h S.T
  exact given_bound loc _ r a (2*d) U u S fun i j l => Set.ncard_le_ncard
    (ball_inclusion u la ld i j l) (short_finite loc A j)

def Stepwise (A : Alphabet G) (H : ℕ → Subgroup G) :=
  ∀ i, ∀ t ∈ A.T, ∀ x ∈ H i, t*x*t⁻¹ ∈ H (i+1)

theorem advance {A : Alphabet G} {H : ℕ → Subgroup G} (s : Stepwise A H)
    (a d : ℕ) {x w : G} (hx : x ∈ H a) (hw : w ∈ A.T^d) :
    w*x*w⁻¹ ∈ H (a+d) := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hw
    simpa [hw] using hx
  | succ d ih =>
    rw [pow_succ'] at hw
    obtain ⟨t,ht,y,hy,rfl⟩ := Finset.mem_mul.mp hw
    rw [show t*y*x*(t*y)⁻¹ = t*(y*x*y⁻¹)*t⁻¹ by group]
    exact s _ t ht _ (ih hy)

/-- Equation (8) implies (1) for the single factor. -/
theorem from_stepwise (loc : LocallyFinite π) {A : Alphabet G} (h : Generates A)
    (H : ℕ → Subgroup G) (fin : ∀ i, (↑(H i) : Set G).Finite)
    (inc : Monotone H) (ex : ∀ g ∈ π.ker, ∃ a, g ∈ H a) (s : Stepwise A H)
    (r : Ratio (fun n => (↑(H n) : Set G).ncard)) : Slow ⊥ π.ker := by
  apply (slow_iff loc le_rfl ⊥).mpr
  intro U u S
  obtain ⟨a,la⟩ := uniform_length (J := fun n => ↑(H n)) (fun _ _ e => inc e)
    (S := U) (fun g hg => ex g (u _ hg))
  obtain ⟨d,ld⟩ := length h S.T
  apply given_bound loc _ r a d U u S
  intro i j e
  apply Set.ncard_le_ncard _ (fin j)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,g,hg,rfl⟩
  have l : w ∈ A.T^(d*i) := by rw [pow_mul];exact Finset.pow_subset_pow_left ld hw
  exact inc e (advance s a _ (la g hg) l)

#print axioms from_ball
#print axioms from_stepwise

end Paint
end FiniteSeries
