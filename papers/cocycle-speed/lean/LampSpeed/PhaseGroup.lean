import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

/-! §5, Theorem B. Flattening the k independent integer lamps at each
site identifies the lamp group with one copy of finitely supported
integer sequences, with the unit shift translating indices by k. -/

open MeasureTheory Set
noncomputable section
namespace LampSpeed.Phase

abbrev ArrayZ := ℤ →₀ ℤ

def flatten (k : ℕ) [NeZero k] : ℤ × Fin k ≃ ℤ where
  toFun a := k * a.1 + a.2.val
  invFun n := (n / k, ⟨(n % k).toNat, by
    have h : (0 : ℤ) < ↑k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have := Int.emod_lt_of_pos n h
    omega⟩)
  left_inv := by
    rintro ⟨n, i⟩
    have h : (0 : ℤ) < ↑k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have hi : (i.val : ℤ) < k := by exact_mod_cast i.isLt
    apply Prod.ext
    · change ((k : ℤ)*n + i.val) / k = n
      rw [add_comm, Int.add_mul_ediv_left _ _ h.ne', Int.ediv_eq_zero_of_lt (by omega) hi,
        zero_add]
    · apply Fin.ext
      change (((k : ℤ)*n + i.val) % k).toNat = _
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hi]
      simp
  right_inv n := by
    have hp : (0 : ℤ) < ↑k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    change k * (n / k) + ((n % k).toNat : ℤ) = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hp.ne'), add_comm, Int.emod_add_mul_ediv]

def translate (h : ℤ) : ArrayZ ≃+ ArrayZ := Finsupp.domCongr (Equiv.addLeft h)

@[simp] theorem translate_apply (h : ℤ) (f : ArrayZ) (i : ℤ) :
    translate h f i = f (-h + i) := by
  simp only [translate, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.addLeft_symm]
  rfl

@[simp] theorem translate_zero (f : ArrayZ) : translate 0 f = f := by
  ext i
  simp

theorem translate_translate (a b : ℤ) (f : ArrayZ) :
    translate a (translate b f) = translate (a + b) f := by
  ext i
  simp only [translate_apply]
  congr 1
  abel

/-- The index equivalence intertwines the shifts on the two lamp groups. -/
theorem flatten_shift (k : ℕ) [NeZero k] (h : ℤ) (f : ℤ × Fin k →₀ ℤ) :
    Finsupp.domCongr (flatten k)
      (Finsupp.domCongr (Equiv.prodCongr (Equiv.addLeft h) (Equiv.refl _)) f) =
      translate (k * h) (Finsupp.domCongr (flatten k) f) := by
  let e := Equiv.prodCongr (Equiv.addLeft h) (Equiv.refl (Fin k))
  have he : e.trans (flatten k) = (flatten k).trans (Equiv.addLeft (k * h : ℤ)) := by
    ext ⟨n, i⟩
    change (k : ℤ) * (h+n) + i.val = k * h + (k * n + i.val)
    ring
  simp only [translate, Finsupp.domCongr_apply, ← Finsupp.equivMapDomain_trans]
  rw [he]

@[ext] structure Lamp (k : ℕ) where
  lamps : ArrayZ
  height : ℤ

variable {k : ℕ}

instance : Countable (Lamp k) :=
  Function.Injective.countable (f := fun a : Lamp k => (a.lamps, a.height))
    fun _ _ e => Lamp.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

instance : MeasurableSpace (Lamp k) := ⊤
instance : MeasurableSingletonClass (Lamp k) := ⟨fun _ => trivial⟩

instance : One (Lamp k) := ⟨⟨0, 0⟩⟩
instance : Mul (Lamp k) :=
  ⟨fun a b => ⟨a.lamps + translate (k*a.height) b.lamps, a.height + b.height⟩⟩
instance : Inv (Lamp k) :=
  ⟨fun a => ⟨-translate (k*(-a.height)) a.lamps, -a.height⟩⟩

@[simp] lemma one_lamps : (1 : Lamp k).lamps = 0 := rfl
@[simp] lemma one_height : (1 : Lamp k).height = 0 := rfl
@[simp] lemma mul_height (a b : Lamp k) : (a*b).height = a.height + b.height := rfl
lemma mul_lamps (a b : Lamp k) :
    (a*b).lamps = a.lamps + translate (k*a.height) b.lamps := rfl

instance : Group (Lamp k) := Group.ofLeftAxioms
  (by intro a b c; ext <;> simp [mul_lamps, map_add, translate_translate, mul_add, add_assoc])
  (by intro a; ext <;> simp [mul_lamps])
  (by
    intro a
    apply Lamp.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _)

def tau (k : ℕ) : Lamp k := ⟨0, 1⟩

lemma pow_height (a : Lamp k) (n : ℕ) : (a^n).height = n * a.height := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

lemma pow_lamps {a : Lamp k} (ha : a.height = 0) (n : ℕ) : (a^n).lamps = n • a.lamps := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, mul_lamps, pow_height, ha, ih, add_smul]

lemma powers_injective {a : Lamp k} (h : a ≠ 1) :
    Function.Injective (fun n : ℕ => a^n) := by
  intro n m e
  by_cases ha : a.height = 0
  · have hne : a.lamps ≠ 0 := fun he => h (Lamp.ext he ha)
    obtain ⟨i, hi⟩ : ∃ i, a.lamps i ≠ 0 := by
      by_contra! hall
      exact hne (Finsupp.ext hall)
    have he := congrArg (fun z : Lamp k => z.lamps i) e
    simp only [pow_lamps ha, smul_apply, nsmul_eq_mul] at he
    exact_mod_cast mul_right_cancel₀ hi he
  · have he := congrArg Lamp.height e
    simp only [pow_height] at he
    exact_mod_cast mul_right_cancel₀ ha he

end LampSpeed.Phase
