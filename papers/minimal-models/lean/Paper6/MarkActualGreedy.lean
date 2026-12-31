import Paper6.MarkActualRadius
import Paper6.FlowPatch

/-! # Fixed greedy passes at all stages (§§6.3 and 9.3)

Choose a proper coloring once for each radius. At a new scale,
perform the lower passes with that very same choice. For one insertion
start the lower passes with just its center. A finite window bounds
the dependence of each pass on the larger marks.
-/

noncomputable section
namespace Paper6.Greedy
open Classical Finset Filter Topology Paper5 Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
  {S : Finset Γ} {D : Proper S} {hf : Paper1.IsFreeAction Γ B}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m i : ℕ}
  {P Q : Set (Mark Γ)} {b : B} {x : Γ}

def steps (D : Proper S) (r : ℕ) := ((D.finite 1 r).sdiff (t := {1})).toFinset

theorem mem_steps {r : ℕ} : x ∈ steps D r ↔ D.d 1 x ≤ r ∧ x ≠ 1 :=
  Set.Finite.mem_toFinset _

theorem sym (D : Proper S) (r : ℕ) : ∀ x ∈ steps D r, x⁻¹ ∈ steps D r := by
  intro x h
  obtain ⟨le,n⟩ := mem_steps.mp h
  refine mem_steps.mpr ⟨?_,inv_ne_one.mpr n⟩
  rw [← D.left x,mul_inv_cancel,mul_one,D.symm]
  exact le

theorem color_exists (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) :
    ∃ c : B → Coloring (steps D r), Continuous c ∧ ∀ (g : Γ) b, c (g • b) = g • c b :=
  Coloring.exists_equivariant (fun h => (mem_steps.mp h).2 rfl) (sym D r) hf

def pick (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (b : B) (A : Set Γ) :=
  ((color_exists D hf r).choose b).greedy A

theorem pick_sub (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (b : B) (A : Set Γ) :
    pick D hf r b A ⊆ A := Coloring.greedy_subset _ _

theorem pick_sep (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (b : B) (A : Set Γ) :
    ∀ i ∈ pick D hf r b A, ∀ j ∈ pick D hf r b A, i ≠ j → r < D.d i j := by
  intro i hi j hj ne
  by_contra! bad
  refine Coloring.greedy_separated (sym D r) _ _ hi hj
    (mem_steps.mpr ⟨?_,mt inv_mul_eq_one.mp ne⟩)
  rw [← D.left i,mul_one,mul_inv_cancel_left]
  exact bad

theorem pick_cover (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (b : B) (A : Set Γ) :
    ∀ x ∈ A, ∃ y ∈ pick D hf r b A, D.d x y ≤ r := by
  intro x hx
  obtain ⟨s,hs,t⟩ := Coloring.greedy_covers ((color_exists D hf r).choose b) _ hx
  refine ⟨_,t,?_⟩
  rw [← D.left x⁻¹,inv_mul_cancel,inv_mul_cancel_left]
  rcases hs with h|h
  · rw [h,D.self]; omega
  exact (mem_steps.mp h).1

theorem pick_shift (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (g : Γ) (b : B)
    {A A' : Set Γ} (eq : ∀ x, x ∈ A' ↔ g⁻¹*x ∈ A) (x : Γ) :
    x ∈ pick D hf r (g • b) A' ↔ g⁻¹*x ∈ pick D hf r b A := by
  have e : A' = g • A := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact eq y
  rw [e,pick,pick,(color_exists D hf r).choose_spec.2,Coloring.greedy_smul,
    Set.mem_smul_set_iff_inv_smul_mem]
  rfl

def reach (D : Proper S) (r : ℕ) : ℕ :=
  (Coloring.window_finite (steps D r) (steps D r).card).toFinset.sup (D.d 1)

theorem pick_local (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (r : ℕ) (b : B)
    (A A' : Set Γ) (x : Γ) (eq : ∀ y, D.d x y ≤ reach D r → (y ∈ A ↔ y ∈ A')) :
    x ∈ pick D hf r b A ↔ x ∈ pick D hf r b A' := by
  apply Coloring.greedy_local
  intro t ht
  refine ⟨rfl,eq _ ?_⟩
  rw [← D.left x⁻¹,inv_mul_cancel,inv_mul_cancel_left]
  exact le_sup (f := D.d 1) ((Set.Finite.mem_toFinset _).mpr ht)

def available (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (i : ℕ) (b : B) (P : Set (Mark Γ)) := Paper6.sites Γ E b i ∩ fresh D J P i

def layer (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (i : ℕ) (b : B) (P : Set (Mark Γ)) :=
  pick D hf (J i).R b (available D J E i b P)

def add (P : Set (Mark Γ)) (i : ℕ) (A : Set Γ) :=
  P ∪ {p | p.2 = i ∧ p.1 ∈ A}

def descend (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (b : B) : ℕ → Set (Mark Γ) → Set (Mark Γ)
  | 0,P => P
  | i+1,P => descend D hf J E b i (add P i (layer D hf J E i b P))

def marks (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) := descendants J (descend D hf J E b n ∅)

def single (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) := descendants J (descend D hf J E b n {(1,n)})

def top (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) := layer D hf J E n b ∅

def Bounded (P : Set (Mark Γ)) (n : ℕ) := ∀ p ∈ P, p.2 < n

omit [Group Γ] in
theorem bound_add (hp : Bounded P n) (hi : i < n) (A : Set Γ) :
    Bounded (add P i A) n := by
  rintro p (h|⟨e,_⟩)
  · exact hp _ h
  simpa only [e]

theorem bound_descend (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (b : B) (hp : Bounded P n) (le : m ≤ n) :
    Bounded (descend D hf J E b m P) n := by
  induction m generalizing P with
  | zero => exact hp
  | succ i ih => exact ih (bound_add hp le _) (Nat.le_of_succ_le le)

/-- With no larger centers every admissible site is eligible. -/
theorem top_eq (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) :
    top D hf J E n b = pick D hf (J n).R b (Paper6.sites Γ E b n) := by
  have e : available D J E n b ∅ = Paper6.sites Γ E b n := by
    ext v
    simp [available,fresh,descendants]
  rw [top,layer,e]

/-- The centers of the last scale chosen by the very same passes. -/
def sites (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (cl : IsClopen (E n)) :
    Flow.Sites (B := B) D (J n).R where
  N := top D hf J E n
  cl v := by
    simp only [top_eq]
    exact Coloring.greedy_clopen (color_exists D hf (J n).R).choose_spec.1
      (A := fun b => Paper6.sites Γ E b n) (site_test cl) v
  eqv g b x := by
    rw [top_eq,top_eq]
    exact pick_shift D hf _ _ _ (sites_shift g b n) _
  sep b := by rw [top_eq]; exact pick_sep _ _ _ _ _

theorem top_admissible {g : Γ} (h : g ∈ top D hf J E n b) : g⁻¹ • b ∈ E n := by
  rw [top_eq] at h
  exact pick_sub D hf (J n).R b (Paper6.sites Γ E b n) h

theorem top_cover (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) (v : Γ) (hv : v⁻¹ • b ∈ E n) :
    ∃ g ∈ top D hf J E n b, D.d v g ≤ (J n).R := by
  rw [top_eq]
  exact pick_cover _ _ _ _ _ v hv

end Paper6.Greedy
