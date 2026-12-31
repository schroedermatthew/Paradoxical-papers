import LampQueries.Box
import LampQueries.FiberCount

/-! # §5. The one-step overlap estimate by counting outgoing faces -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries.Box

variable {N : ℕ}

theorem member {x : Code N} {s : W} (h : ∃ y : Code N, loc x * s = loc y) :
    entry s x ∈ window N 1 := by
  obtain ⟨y,e⟩ := h
  exact mem_image.mpr ⟨y,mem_univ _,by rw [entry,entry,mul_one,e]⟩

theorem stays_t (x : Code N) (h : x.1.val+1 < N) : entry t x ∈ window N 1 := by
  apply member
  refine ⟨(⟨x.1.val+1,h⟩,x.2),?_⟩
  apply Lamp.ext <;> simp [loc,mul_lamps,t]

theorem stays_a (x : Code N) (h : (x.2 x.1).val+1 < N) :
    entry a x ∈ window N 1 := by
  apply member
  let j := x.1
  let u := x.2
  let v := Function.update u j (⟨(u j).val+1,h⟩ : Fin N)
  refine ⟨(j,v),?_⟩
  apply Lamp.ext
  · have e : translate ((1:ℕ)*(loc x).height) a.lamps = Finsupp.single (j.val:ℤ) 1 := by
      ext i
      by_cases k : i = j.val
      · simp [k,loc,a,j]
      simp [a,loc,Finsupp.single_eq_of_ne k,Finsupp.single_eq_of_ne
        (show -(x.1.val:ℤ)+i ≠ 0 by unfold j at k; omega)]
    rw [mul_lamps,e]
    change bulbs u univ + _ = bulbs v univ
    have split (w : Row N) : bulbs w univ = bulbs w (univ.erase j) +
        Finsupp.single (j.val:ℤ) ((w j).val:ℤ) := (sum_erase_add _ _ (mem_univ j)).symm
    have same : bulbs v (univ.erase j) = bulbs u (univ.erase j) := by
      refine sum_congr rfl fun i hi => ?_
      simp [v,(mem_erase.mp hi).1]
    rw [split,split v,same,add_assoc]
    simp [v,Finsupp.single_add]
  simp [loc,j,a]

theorem face (pos : 0 < N) (s : W) (f : Code N → Fin N)
    (carry : ∀ i j, ∃ u : Code N → Code N, Function.Injective u ∧ ∀ x, f x = i → f (u x) = j)
    (inside : ∀ x, (f x).val+1 < N → entry s x ∈ window N 1) :
    N * (window N s \ window N 1).card ≤ (window N 1).card := by
  let last : Fin N := ⟨N-1,by omega⟩
  have b := fiber f last (carry last)
  rw [Fintype.card_fin] at b
  have inc : window N s \ window N 1 ⊆
      (univ.filter fun x => f x = last).image (entry s) := by
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,Fin.ext ?_⟩,rfl⟩
    have q := mt (inside x) v
    unfold last
    simp
    omega
  conv_rhs => rw [window,card_image_of_injective _ (entry_inj _),card_univ]
  exact (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_image_le)).trans b

theorem exit_t (pos : 0 < N) :
    N * (window N t \ window N 1).card ≤ (window N 1).card := by
  apply face pos t (fun x => x.1) _ stays_t
  intro i j
  let p := Equiv.swap i j
  refine ⟨fun x => (p x.1,x.2),?_,fun x e => by simp [p,e]⟩
  exact fun _ _ h => Prod.ext (p.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem exit_a (pos : 0 < N) :
    N * (window N a \ window N 1).card ≤ (window N 1).card := by
  apply face pos a (fun x => x.2 x.1) _ stays_a
  intro i j
  let p := Equiv.swap i j
  refine ⟨fun x => (x.1,fun l => p (x.2 l)),?_,fun x e => by simp [p,e]⟩
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (funext fun l => p.injective (congrFun (Prod.mk.inj h).2 l))

end LampQueries.Box
