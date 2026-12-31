import Paper6.LiftActualTest

/-! # Choosing the fixed generators and the numerical constants (§4.2)

Use the conjugates σ^i τ σ^(-i) for i from 1 through m+3. The lifted
generator index type is Fin (m+3). The arrow injection is chosen only
after the height, incident bound and generator count are known. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper1 Paper5 Paper5.Exterior Paper5.Reduction Paper6.Flow
open TopologicalSpace

variable {Γ B : Type} [Group Γ]

def letter (m : ℕ) (j : Fin m) : Scale.Basis m := j.succ.succ

theorem letter_inj (m : ℕ) : Function.Injective (letter m) := by
  intro j i he
  exact Fin.ext (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val he)))

/-- The conjugates form a subfamily of the free basis of the cyclic
kernel in Paper 5, Lemma 11. Skip the power and the zeroth conjugate. -/
def freeMap (φ : FreeGroup Bool →* Γ) (m : ℕ) : FreeGroup (Fin m) →* Γ :=
  φ.comp ((Scale.inclusion m).comp (FreeGroup.map (letter m)))

theorem freeMap_inj (φ : FreeGroup Bool →* Γ) (inj : Function.Injective φ) (m : ℕ) :
    Function.Injective (freeMap φ m) :=
  inj.comp ((Scale.inclusion_injective _).comp (FreeGroup.map_injective (letter_inj m)))

/-- §4.2 for every rank, including one and two. -/
theorem freeMap_of (φ : FreeGroup Bool →* Γ) (m : ℕ) (j : Fin m) :
    freeMap φ m (FreeGroup.of j) =
      φ Scale.a ^ (j.val+1) * φ Scale.b * (φ Scale.a ^ (j.val+1))⁻¹ := by
  simp [freeMap,letter]

def conjugates (φ : FreeGroup Bool →* Γ) (inj : Function.Injective φ) (m : ℕ) :
    Basis Γ m where
  map := freeMap φ (m+3)
  inj := freeMap_inj φ inj (m+3)

theorem conjugate_eq (φ : FreeGroup Bool →* Γ) (inj : Function.Injective φ)
    (m : ℕ) (j : Index m) :
    (conjugates φ inj m).pos j =
      φ Scale.a ^ (j.val+1) * φ Scale.b * (φ Scale.a ^ (j.val+1))⁻¹ :=
  freeMap_of φ (m+3) j

theorem conjugates_in (H : Subgroup Γ) (φ : FreeGroup Bool →* Γ) (inj : Function.Injective φ)
    (eq : H = φ.range) (m : ℕ) :
    ∀ s ∈ (conjugates φ inj m).S, s ∈ H := by
  rintro _ hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  rw [eq]
  exact ⟨Scale.inclusion (m+3) (FreeGroup.map (letter (m+3)) (FreeGroup.mk [j])),rfl⟩

/-- The ceiling in Case II equals ℓ+3 and is independent of both
the final number of arrows and the rank of the tree. -/
theorem ceiling_II (n ℓ m : ℕ) (hn : ℓ ≤ n) :
    ⌈(((2*(m+3) + (n+ℓ) : ℕ) : ℝ) -
      ((2*((m:ℝ)+3)-2) + ((n-ℓ:ℕ):ℝ)) + 3)/2⌉₊ = ℓ+3 := by
  rw [Nat.cast_sub hn]
  push_cast
  apply le_antisymm
  · rw [Nat.ceil_le]
    push_cast
    linarith
  have lb := Nat.le_ceil (((2*((m:ℝ)+3) + (n+ℓ)) -
    ((2*((m:ℝ)+3)-2) + ((n:ℝ)-ℓ)) + 3)/2)
  by_contra! he
  have h' := Nat.le_of_lt_succ he
  have he' : (⌈((2*((m:ℝ)+3) + (n+ℓ)) -
    ((2*((m:ℝ)+3)-2) + ((n:ℝ)-ℓ)) + 3)/2⌉₊ : ℝ) ≤ ℓ + 2 := by exact_mod_cast h'
  linarith

variable [TopologicalSpace B] [MulAction Γ B]

structure Parameters (H : Subgroup Γ) (B : Type) [TopologicalSpace B] [MulAction Γ B] where
  ℓ : ℕ
  h : ℕ
  q : ℕ
  m : ℕ
  r : ℕ
  A : Graph Γ B (r*ℓ) ℓ
  d : Basis Γ m
  D : Proper (d.S ∪ A.T.image Inv.inv)
  stack : 1 ≤ ℓ
  mult : 1 ≤ r
  inside : ∀ s ∈ d.S, s ∈ H
  stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H
  chosen : h = ℓ+3
  size : q = 2*h+4
  slots : q+2*h+4 ≤ m+3
  big : 6 < r*ℓ - ℓ
  large : q+1+h+ℓ+2 ≤ r*ℓ-ℓ-h

theorem parameters [Countable Γ] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
    (H : Subgroup Γ) [ContinuousConstSMul H B] (φ : FreeGroup Bool →* Γ)
    (inj : Function.Injective φ) (eq : H = φ.range) (none : ¬HasInvariantProbability H B) :
    Nonempty (Parameters H B) := by
  obtain ⟨ℓ,hl,graphs⟩ := Graph.graphs H none
  let h := ℓ+3
  let q := 2*h+4
  let m := q+2*h+1
  let d := conjugates φ inj m
  let r := q+2*h+2*ℓ+10
  obtain ⟨A,stay⟩ := graphs r
  obtain ⟨D⟩ := metric (d.S ∪ A.T.image Inv.inv)
  have le := Nat.le_mul_of_pos_right r hl
  refine ⟨⟨ℓ,h,q,m,r,A,d,D,hl,?_,conjugates_in H φ inj eq m,stay,rfl,rfl,?_,?_,?_⟩⟩ <;>
    dsimp [m,r,q,h] at * <;> omega

end Paper6.Lift
