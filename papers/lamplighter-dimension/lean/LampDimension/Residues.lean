import LampDimension.DoubleCount

/-! # §6.1. The optimal list on the height line -/

noncomputable section
open Finset
open scoped Classical
namespace LampDimension

variable {s P : ℕ} {ε : ℝ}

def residue (P : ℕ) (u : ℤ) (i : Fin P) : ℤ := (u+i.val) % (P : ℤ)

theorem residue_range (p : 0 < P) (i : Fin P) : InRange P (fun u => residue P u i) :=
  fun u => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem residue_add {u r : ℤ} {i : Fin P} (h : residue P u i ∈ safe s P)
    (lo : -(s : ℤ) ≤ r) (hi : r ≤ s) : residue P (u+r) i = residue P u i + r := by
  rw [safe,mem_Ico] at h
  have e := Int.emod_eq_of_lt (a := residue P u i + r) (b := (P : ℤ))
    (by omega) (by omega)
  unfold residue at *
  rw [Int.emod_add_emod] at e
  rwa [show u + r + (i.val : ℤ) = u + i.val + r by omega]

theorem residue_bij (p : 0 < P) (u : ℤ) : Function.Bijective
    (fun i : Fin P => (⟨(residue P u i).toNat, (Int.toNat_lt (residue_range p i u).1).mpr
      (residue_range p i u).2⟩ : Fin P)) := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  let i := ((y.val : ℤ) - u) % (P : ℤ)
  have a : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have b : i < P := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨i.toNat,(Int.toNat_lt a).mpr b⟩,?_⟩
  apply Fin.ext
  change ((u + (i.toNat : ℤ)) % P).toNat = y.val
  rw [Int.toNat_of_nonneg a]
  unfold i
  rw [Int.add_emod_emod,add_sub_cancel,Int.emod_eq_of_lt (by omega) (by omega)]
  simp

def tested {ι : Type} [Fintype ι] (g : ι → Prop) := univ.filter g

theorem tested_iff {ι : Type} [Fintype ι] {g : ι → Prop} (i : ι) : i ∈ tested g ↔ g i := by
  simp [tested]

/-- Exactly P-2s of the P shifts start far enough from both endpoints. -/
theorem safe_count (p : 0 < P) (s : ℕ) (u : ℤ) :
    number (fun i : Fin P => residue P u i ∈ safe s P) = ((P-2*s : ℕ) : ℝ) := by
  change ((tested (fun i : Fin P => residue P u i ∈ safe s P)).card : ℝ) = _
  rw [← safe_card]
  congr 1
  apply card_bij (fun i _ => residue P u i)
  · intro i hi
    exact (tested_iff (g := fun k => residue P u k ∈ safe s P) i).mp hi
  · intro i _ j _ eq
    exact (residue_bij p u).1 (Fin.ext (congrArg Int.toNat eq))
  intro b hb
  have ht := mem_Ico.mp hb
  obtain ⟨i,hi⟩ := (residue_bij p u).2 ⟨b.toNat,(Int.toNat_lt (by omega)).mpr (by omega)⟩
  have hi' : (residue P u i).toNat = b.toNat := congrArg Fin.val hi
  have nneg : 0 ≤ residue P u i := (residue_range p i u).1
  have eq : residue P u i = b := by omega
  exact ⟨i,(tested_iff _).mpr (by simpa only [eq] using hb),eq⟩

theorem line_sufficient (p : 0 < P) (e : ε < 1) (h : 2*(s : ℝ) ≤ ε*P) :
    LineList s P ε (fun i : Fin P => fun x => residue P x i) := by
  have l : 2*s < P := by
    have : 2*(s : ℝ) < (P : ℝ) := h.trans_lt (by nlinarith [(show 0 < (P : ℝ) by positivity)])
    exact_mod_cast this
  refine ⟨residue_range p, fun x => ?_⟩
  apply le_trans _ (number_mono (g := fun i => residue P x i ∈ safe s P)
    (h := fun i => Good s (fun y => residue P y i) x)
    (fun _ hi _ a b => residue_add hi a b))
  rw [safe_count p,Fintype.card_fin,Nat.cast_sub l.le,Nat.cast_mul,Nat.cast_ofNat]
  linarith

/-- Theorem D on the single line, with equality admitted. -/
theorem theoremD_line (p : 0 < P) (e : ε < 1) :
    (∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → ℤ → ℤ, LineList s P ε f) ↔
      2*(s : ℝ) ≤ ε*P := by
  constructor
  · rintro ⟨m,hm,f,h⟩
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    exact h.necessary e
  exact fun a => ⟨P,p,_,line_sufficient p e a⟩

end LampDimension
