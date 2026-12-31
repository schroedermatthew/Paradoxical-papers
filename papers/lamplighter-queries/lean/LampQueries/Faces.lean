import LampQueries.Exit
import LampQueries.Defect

/-! # §§2, 5. Exact inverse probabilities and outgoing counts -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries

theorem inverse_error (f : X → ℂ) (g : W) {z : ℂ} (nz : z ≠ 0) :
    ν.real {x | f (act g⁻¹ x) ≠ z⁻¹ * f x} = ν.real {x | f (act g x) ≠ z * f x} := by
  apply le_antisymm
  · exact Defect.inv (show Defect f g z _ from le_rfl) nz
  simpa [Defect] using Defect.inv
    (show Defect f g⁻¹ z⁻¹ (ν.real {x | f (act g⁻¹ x) ≠ z⁻¹ * f x}) from le_rfl) (inv_ne_zero nz)

namespace Box
variable {N : ℕ}

/-- The reverse count encodes the original value alongside a point
of the last face. Recover the point by inverting the permutation. -/
theorem outgoing (s : W) (f : Code N → Fin N) (u : Fin N → Code N → Code N)
    (inj : ∀ i, Function.Injective (u i))
    (last : ∀ x, (f (u (f x) x)).val + 1 = N)
    (outside : ∀ x, (f x).val + 1 = N → ∀ y : Code N, loc x * s ≠ loc y) :
    (window N 1).card ≤ N * (window N s \ window N 1).card := by
  let D := window N s \ window N 1
  have mem (x : Code N) : entry s (u (f x) x) ∈ D := by
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    intro h
    obtain ⟨y,_,e⟩ := mem_image.mp h
    exact outside _ (last x) y (by simpa only [entry,mul_one,inv_inj] using e.symm)
  let encode (x : Code N) : Fin N × ↥D := (f x,⟨_,mem x⟩)
  have inje : Function.Injective encode := by
    intro x y e
    have a : f x = f y := (Prod.mk.inj e).1
    have b : entry s (u (f x) x) = entry s (u (f y) y) :=
      congrArg Subtype.val (Prod.mk.inj e).2
    rw [a] at b
    exact inj _ (entry_inj _ b)
  have h := Fintype.card_le_of_injective encode inje
  conv_lhs => rw [window,card_image_of_injective _ (entry_inj _),card_univ]
  refine h.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]

theorem exact_t (pos : 0 < N) :
    N * (window N t \ window N 1).card = (window N 1).card := by
  let k : Fin N := ⟨N-1,by omega⟩
  refine le_antisymm (exit_t pos) (outgoing t Prod.fst (fun i x => (Equiv.swap i k x.1,x.2))
    (fun i x y h => Prod.ext ((Equiv.swap i k).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun x => by simp [k];omega) ?_)
  intro x hx y e
  have h : (x.1.val:ℤ)+1 = y.1.val := congrArg (fun g : W => g.height) e
  omega

theorem exact_a (pos : 0 < N) :
    N * (window N a \ window N 1).card = (window N 1).card := by
  let k : Fin N := ⟨N-1,by omega⟩
  refine le_antisymm (exit_a pos) (outgoing a (fun x => x.2 x.1)
    (fun i x => (x.1,fun j => Equiv.swap i k (x.2 j)))
    (fun i x y h => Prod.ext (Prod.mk.inj h).1
      (funext fun j => (Equiv.swap i k).injective (congrFun (Prod.mk.inj h).2 j)))
    (fun x => by simp [k];omega) ?_)
  intro x hx y e
  have h := congrArg (fun g : W => g.lamps x.1.val) e
  change (loc x * a).lamps x.1.val = (loc y).lamps x.1.val at h
  rw [mul_lamps,add_apply,site,site] at h
  simp [translate_apply,loc,a] at h
  omega

end Box
end LampQueries
