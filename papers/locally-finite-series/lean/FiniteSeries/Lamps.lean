import FiniteSeries.Fast
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # §6.1. The A₅ lamp obstruction to virtual solvability -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Lamps
open Equiv Equiv.Perm Subgroup

abbrev Lamp := ↥(alternatingGroup (Fin 5))

theorem sixty : Nat.card Lamp = 60 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem noncommuting : ¬ ∀ a b : Lamp, a*b = b*a := by
  let a : Lamp := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
    mem_alternatingGroup.mpr (by rw [map_mul,sign_swap (by decide),sign_swap (by decide)];simp)⟩
  let b : Lamp := ⟨Equiv.swap 0 3 * Equiv.swap 3 4,
    mem_alternatingGroup.mpr (by rw [map_mul,sign_swap (by decide),sign_swap (by decide)];simp)⟩
  intro h
  have e := congrArg (fun x : Lamp => x.val 0) (h a b)
  change (3 : Fin 5) = 1 at e
  exact (by decide : (3 : Fin 5) ≠ 1) e

theorem simple : IsSimpleGroup Lamp :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])

/-- Every quotient with a finite-order translation kills the lamp. -/
theorem killed (t : G) (f : Lamp →* G)
    (dis : ∀ n : ℕ, 0 < n → ∀ a b : Lamp, f a * Paint.Forward t (f b) n =
      Paint.Forward t (f b) n * f a)
    {P : Type} [Group P] [Finite P] (q : G →* P) : ∀ a, q (f a) = 1 := by
  have := simple
  have commute (a b : Lamp) : q (f a) * q (f b) = q (f b) * q (f a) := by
    simpa [Paint.Forward,pow_orderOf_eq_one] using
      congrArg q (dis _ (orderOf_pos (q t)) a b)
  rcases Subgroup.Normal.eq_bot_or_eq_top (q.comp f).ker with h|h
  · have inj := (MonoidHom.ker_eq_bot_iff (q.comp f)).mp h
    exact (noncommuting fun a b => inj (by rw [map_mul,map_mul];exact commute a b)).elim
  exact fun a => show a ∈ (q.comp f).ker by rw [h];exact Subgroup.mem_top _

/-- Passing to the coset action forces every finite-index subgroup
to contain the lamp, ruling out a solvable one. -/
theorem not_virtual (t : G) (f : Lamp →* G) (inj : Function.Injective f)
    (dis : ∀ n : ℕ, 0 < n → ∀ a b : Lamp, f a * Paint.Forward t (f b) n =
      Paint.Forward t (f b) n * f a)
    (H : Subgroup G) [H.FiniteIndex] : ¬ Group.IsSolvable H := by
  have sub (a : Lamp) : f a ∈ H := by
    have e := killed t f dis (MulAction.toPermHom G (G ⧸ H)) a
    have q : (↑(1 : G) : G ⧸ H) = ↑(f a * 1) :=
      (congrArg (fun p : Perm (G ⧸ H) => p (↑(1 : G))) e).symm
    simpa using QuotientGroup.eq.mp q
  let g := f.codRestrict H sub
  have gi : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  intro h
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := H)
  have a : Group.IsSolvable Lamp := by
    refine ⟨n,eq_bot_iff.mpr ?_⟩
    intro x hx
    have l := Subgroup.map_derivedSeries_le_derivedSeries g n
      (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [hn,Subgroup.mem_bot] at l
    exact Subgroup.mem_bot.mpr (gi (l.trans (map_one g).symm))
  have := simple
  exact noncommuting (IsSimpleGroup.comm_iff_isSolvable.mpr a)

#print axioms not_virtual

end Lamps
end FiniteSeries
