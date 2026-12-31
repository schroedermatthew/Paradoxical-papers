import FiniteDeadlines.CubeBound
import LampSpeed.PhaseGroup

/-! # §3.3. Finite integer lattices, the countable direct sum and the wreath product -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open LampSpeed.Phase

abbrev Grid (m : ℕ) := Multiplicative (Vec m)
abbrev Direct := Multiplicative ArrayZ
abbrev W := Lamp 1

instance (m : ℕ) : Countable (Grid m) := Countable.of_equiv (Vec m) Multiplicative.ofAdd
instance : Countable Direct := Countable.of_equiv ArrayZ Multiplicative.ofAdd

def grid (m : ℕ) : Copy m (Grid m) :=
  ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective,fun _ _ => rfl⟩

def axes (m : ℕ) : Fin m ↪ ℤ := ⟨fun i => i.val, fun _ _ e => Fin.ext (Int.ofNat_inj.mp e)⟩

def lift (m : ℕ) (x : Vec m) := Finsupp.embDomain (axes m) (Finsupp.equivFunOnFinite.symm x)

theorem lift_inj (m : ℕ) : Function.Injective (lift m) :=
  (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective

theorem lift_add (m : ℕ) (x y : Vec m) : lift m (x+y) = lift m x + lift m y := by
  have e : Finsupp.equivFunOnFinite.symm (x+y) =
      Finsupp.equivFunOnFinite.symm x + Finsupp.equivFunOnFinite.symm y := by
    ext i
    simp
  unfold lift
  rw [e,Finsupp.embDomain_add]

def direct (m : ℕ) : Copy m Direct :=
  ⟨fun x => Multiplicative.ofAdd (lift m x),Multiplicative.ofAdd.injective.comp (lift_inj m),
    fun x y => congrArg Multiplicative.ofAdd (lift_add m x y)⟩

def lamp (m : ℕ) : Copy m W where
  f x := ⟨lift m x,0⟩
  inj := fun _ _ e => lift_inj _ (congrArg Lamp.lamps e)
  add x y := Lamp.ext (by simp [mul_lamps,lift_add]) (by simp)

theorem inf {m : ℕ} {G : Type*} [Group G] (L : Copy m G) (p : 0 < m) : Infinite G :=
  Infinite.of_injective (fun i : ℤ => L.f (fun _ => i)) fun _ _ e =>
    congrFun (L.inj e) ⟨0,p⟩

instance : Infinite Direct := inf (direct 1) (by decide)
instance : Infinite W := inf (lamp 1) (by decide)
instance (m : ℕ) [NeZero m] : Infinite (Grid m) := inf (grid m) (Nat.pos_of_ne_zero (NeZero.ne m))

end Lattice
end FiniteDeadlines
