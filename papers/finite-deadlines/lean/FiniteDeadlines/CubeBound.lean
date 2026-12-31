import FiniteDeadlines.Compactness
import LampDimension.Simplex
import Mathlib.Data.Int.Interval

/-! # §§3.3. Arbitrary finite ranks inside a group with a proper length -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open LampDimension.Cube

abbrev Vec (m : ℕ) := Fin m → ℤ

structure Copy (m : ℕ) (G : Type*) [Group G] where
  f : Vec m → G
  inj : Function.Injective f
  add : ∀ x y, f (x+y) = f x * f y

variable {m d : ℕ} {G : Type*} [Group G]

theorem upper_box {S : Set (Vec m)} (h : S.Finite) :
    ∃ b : ℕ, ∀ x ∈ S, ∀ i, |x i| < b := by
  obtain ⟨b,hb⟩ := ((h.prod (Set.finite_univ (α := Fin m))).image
    (fun z => (z.1 z.2).natAbs)).bddAbove
  refine ⟨b+1,fun x hx i => ?_⟩
  have a : (x i).natAbs ≤ b := hb ⟨(x,i),⟨hx,Set.mem_univ _⟩,rfl⟩
  rw [← Int.natCast_natAbs]
  omega

theorem box_radius (B : Balls G) (f : Vec m → G) (b : ℤ) :
    ∃ r : ℕ, 0 < r ∧ ∀ x, (∀ i, |x i| ≤ b) → f x ∈ B.K r := by
  have fin := (Set.Finite.pi' (fun _ : Fin m => Set.finite_Icc (-b) b)).image f
  obtain ⟨r,h⟩ := B.finite_radius fin.toFinset
  exact ⟨r+1,by omega,fun x hx => B.mono (Nat.le_succ r) (h (fin.mem_toFinset.mpr
    ⟨x,fun i => abs_le.mp (hx i),rfl⟩))⟩

theorem lower (B : Balls G) (L : Copy m G) (h : AsdimGroup B d) : m ≤ d := by
  obtain ⟨r,pr,box⟩ := box_radius B L.f 1
  obtain ⟨R,s,bounded,over⟩ := h r pr
  obtain ⟨H,w⟩ := upper_box ((B.K s).finite_toSet.preimage L.inj.injOn)
  let hit (A : Set G) (i : Fin m) := ∃ y : Vec m, L.f y ∈ A ∧ y i = 0
  let tag (A : Set G) := if h : ∃ i, hit A i then h.choose.val+1 else 0
  let pt := fun x : V => fun i : Fin m => (x i.val : ℤ)
  let C (x : V) := cell R (L.f (pt x))
  have mark : Marking H m (tag ∘ C) := by
    constructor
    · intro x
      simp only [Function.comp_apply,tag]
      split
      · exact Fin.isLt _
      omega
    · intro i hi x e
      have a : ∃ j, hit (C x) j := ⟨⟨i,hi⟩,pt x,R.refl _,by simp [pt,e]⟩
      simp [tag,a]
    intro i hi x e eq
    simp only [Function.comp_apply,tag] at eq
    split at eq
    · rename_i a
      obtain ⟨y,rel,zero⟩ := a.choose_spec
      have j : a.choose.val = i := by omega
      have val : pt x a.choose = H := by simp [pt,j,e]
      obtain ⟨g,hg,move⟩ := bounded rel
      have shift : L.f (y-pt x) = g := by
        apply mul_right_cancel (b := L.f (pt x))
        rw [← L.add,sub_add_cancel]
        exact move.symm
      have b := w (y-pt x) (show L.f (y-pt x) ∈ B.K s by rw [shift]; exact hg) a.choose
      rw [Pi.sub_apply,zero,val,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at b
      omega
    omega
  obtain ⟨v,hv,step⟩ := sperner mark
  have inj : Function.Injective (C ∘ v) := by
    intro i j e
    exact Fin.ext ((hv i).symm.trans ((congrArg tag e).trans (hv j)))
  have maps : Set.MapsTo (C ∘ v) Set.univ (cell R '' B.around r (L.f (pt (v 0)))) := by
    intro i _
    refine ⟨L.f (pt (v i)),⟨L.f (pt (v i)-pt (v 0)),box _ ?_,?_⟩,rfl⟩
    · intro j
      simp only [Pi.sub_apply,pt,abs_le]
      rcases step i 0 with a|a <;> have := a j.val j.isLt <;> omega
    change L.f _ * L.f _ = _
    rw [← L.add, sub_add_cancel]
  have b := (Set.encard_le_encard_of_injOn maps inj.injOn).trans (over _)
  simpa using b

end Lattice
end FiniteDeadlines
