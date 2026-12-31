import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Coinvariants of the regular module for a finite group

The finite group P permutes the entries. We use a function P → A
for the free module induced from A, with left translations. The norm
is an integral sum. Its kernel is exactly the subgroup of differences.
-/

noncomputable section
namespace Paper5.Regular
open Classical

variable {P A B : Type*} [Group P] [AddCommGroup A] [AddCommGroup B]

def shift (g : P) : (P → A) →+ (P → A) where
  toFun q h := q (g⁻¹*h)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shift_apply (g : P) (q : P → A) (h : P) : shift g q h = q (g⁻¹*h) := rfl

theorem shift_mul (g h : P) (q : P → A) : shift (g*h) q = shift g (shift h q) := by
  ext
  simp [shift_apply,mul_assoc]

def equivariant (d : (P → A) →+ (P → B)) :=
  ∀ g : P, ∀ x, d (shift g x) = shift g (d x)

def rel (P A : Type*) [Group P] [AddCommGroup A] : AddSubgroup (P → A) :=
  AddSubgroup.closure {x | ∃ (g : P) (q : P → A), x = q - shift g q}

variable [Fintype P]

def norm : (P → A) →+ (P → A) where
  toFun q := ∑ g : P, shift g q
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem norm_apply (q : P → A) : norm q = ∑ g : P, shift g q := rfl

theorem norm_shift (g : P) (q : P → A) : norm (shift g q) = norm q := by
  simp_rw [norm_apply,← shift_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => shift h q)

theorem norm_comm {d : (P → A) →+ (P → B)} (hd : equivariant d) (q : P → A) :
    norm (d q) = d (norm q) := by
  rw [norm_apply,norm_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hd i q).symm

def atOne (P : Type*) [Group P] : A →+ (P → A) where
  toFun a g := if g = 1 then a else 0
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp; split <;> simp

theorem norm_one (q : P → A) : norm q 1 = ∑ g, q g := by
  simp only [norm_apply, Finset.sum_apply,shift_apply,mul_one]
  exact Equiv.sum_comp (Equiv.inv P) q

theorem mem_rel (q : P → A) : q ∈ rel P A ↔ norm q = 0 := by
  constructor
  · suffices rel P A ≤ (norm : (P → A) →+ (P → A)).ker from fun h => this h
    rw [rel, AddSubgroup.closure_le]
    rintro _ ⟨g,x,rfl⟩
    change norm (x - shift g x) = 0
    rw [map_sub,norm_shift,sub_self]
  · intro h
    have zero : ∑ g, atOne P (q g) = 0 := by
      rw [← map_sum,← norm_one,h,Pi.zero_apply,map_zero]
    have decomp : ∑ g, shift g (atOne P (q g)) = q := by
      ext i
      simp [Finset.sum_apply,shift_apply,atOne, inv_mul_eq_one]
    have aux : ∑ g, (atOne P (q g) - shift g (atOne P (q g))) ∈ rel P A :=
      AddSubgroup.sum_mem _ fun g _ => AddSubgroup.subset_closure ⟨g, _,rfl⟩
    rwa [Finset.sum_sub_distrib, zero, decomp, zero_sub, AddSubgroup.neg_mem_iff] at aux


end Paper5.Regular
