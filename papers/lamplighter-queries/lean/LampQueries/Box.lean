import LampQueries.WordBounds

/-! # §5. An explicit box with N choices of height and N choices per lamp -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

abbrev Row (N : ℕ) := Fin N → Fin N
abbrev Code (N : ℕ) := Fin N × Row N
variable {N : ℕ}

def bulbs (u : Row N) (S : Finset (Fin N)) : ArrayZ :=
  ∑ i ∈ S, Finsupp.single (i.val:ℤ) ((u i).val:ℤ)

def loc (x : Code N) : W := ⟨bulbs x.2 univ,x.1.val⟩

theorem bulbs_at (u : Row N) (S : Finset (Fin N)) (j : ℤ) :
    bulbs u S j = ∑ i ∈ S, Finsupp.single (i.val:ℤ) ((u i).val:ℤ) j :=
  map_sum (FunLike.evalAddMonoidHom ArrayZ j) _ S

theorem site (x : Code N) (i : Fin N) : (loc x).lamps i.val = (x.2 i).val := by
  simp only [loc,bulbs_at]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro j _ e
  exact Finsupp.single_eq_of_ne (by exact_mod_cast (show i.val ≠ j.val from
    fun h => e (Fin.ext h.symm)))

theorem injection : Function.Injective (loc (N := N)) := by
  intro x y e
  refine Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Lamp.height e))) (funext fun i => ?_)
  have h : ((x.2 i).val:ℤ) = (y.2 i).val := by rw [← site x i,e,site]
  exact Fin.ext (Int.ofNat_inj.mp h)

def entry (s : W) (x : Code N) := (loc x * s)⁻¹

theorem entry_inj (s : W) : Function.Injective (entry (N := N) s) :=
  fun _ _ h => injection (mul_right_cancel (inv_injective h))

def window (N : ℕ) (s : W) := univ.image (entry (N := N) s)

theorem card (N : ℕ) (s : W) : (window N s).card = N^(N+1) := by
  rw [window,card_image_of_injective _ (entry_inj _),card_univ]
  simp [Code,Row,pow_succ,mul_comm]

theorem nonempty (pos : 0 < N) (s : W) : (window N s).Nonempty :=
  Finset.card_pos.mp (by rw [card]; positivity)

theorem moved {g : W} (s : W) :
    g ∈ window N s ↔ s*g ∈ window N 1 := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x,mem_univ _,by simp [entry]⟩
  intro h
  obtain ⟨x,_,e⟩ := mem_image.mp h
  exact mem_image.mpr ⟨x,mem_univ _,by
    apply mul_left_cancel (a := s)
    rw [← e]; simp [entry]⟩

theorem row_cost (u : Row N) (S : Finset (Fin N)) :
    wordLength (⟨bulbs u S,0⟩ : W) ≤ 3*N*S.card := by
  induction S using Finset.induction_on with
  | empty => simpa [bulbs,show (⟨0,0⟩ : W) = 1 from rfl] using length_one
  | @insert i S hi ih =>
    have e : (⟨bulbs u (insert i S),0⟩ : W) =
        lampMove i.val (u i).val * (⟨bulbs u S,0⟩ : W) := by
      apply Lamp.ext <;> simp [lampMove,bulbs,sum_insert hi,mul_lamps]
    rw [e,card_insert_of_notMem hi,Nat.mul_succ]
    exact (length_prod _ _).trans (by have := length_lamp i.val (u i).val; omega)

theorem cost {g : W} (h : g ∈ window N 1) : wordLength g ≤ 3*N*N+N := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  rw [entry,mul_one]
  have e : loc x = (⟨bulbs x.2 univ,0⟩ : W) * t^(x.1.val) := by
    rw [T_power]
    apply Lamp.ext <;> simp [mul_lamps,T,loc]
  apply (length_inverse _).trans
  rw [e]
  have a := row_cost x.2 univ
  rw [card_univ,Fintype.card_fin] at a
  exact (length_prod _ _).trans (Nat.add_le_add a
    ((length_power _ (.inr (.inr (.inl rfl))) _).trans x.1.isLt.le))

end LampQueries.Box
