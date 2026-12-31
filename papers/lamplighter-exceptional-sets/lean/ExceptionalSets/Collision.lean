import ExceptionalSets.Words
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # §3. Binary translations and collisions at one precision -/

open Set
noncomputable section
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

def normalized (u β : ℤ_[p]ˣ) (b : ℤ_[p]) : Pair p := fun i =>
  if i then affine β b else affine 1 u.val

/-- One binary digit costs at most one translation. -/
theorem digit (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (i : Bool) :
    Realizes (normalized u β b) 1 (if i then u.val else 0) := by
  cases i
  · exact ⟨Path.nil _,by exact Nat.zero_le _,fun x => by simp [Path.nil]⟩
  · refine ⟨Path.single false (affine_iso 1 u.val),le_rfl,fun x => ?_⟩
    simp [Path.single,normalized,affine]

theorem plus {T : Pair p} {m n} {d e : ℤ_[p]} (a : Realizes T m d) (b : Realizes T n e) :
    Realizes T (m+n) (d+e) := by
  obtain ⟨v,hv,ev⟩ := a
  obtain ⟨w,hw,ew⟩ := b
  exact ⟨v.join w,add_le_add hv hw,fun x => by rw [Path.join_end,ev,ew,add_assoc]⟩

/-- Conjugating the remaining word implements all adjacent power cancellations. -/
theorem scale {u β : ℤ_[p]ˣ} {b d : ℤ_[p]} {m} (v : Realizes (normalized u β b) m d)
    (h : ℕ) : Realizes (normalized u β b) (m+2*h) (β.val^h*d) := by
  induction h with
  | zero => simpa
  | succ h ih =>
    obtain ⟨w,hw,ew⟩ := ih
    let t := Path.single (T := normalized u β b) true (affine_iso β b)
    have endt (x) : t.atTime t.len x = β.val*x+b := rfl
    refine ⟨(t.rev.join w).join t,?_,fun x => ?_⟩
    · change 1+w.len+1 ≤ _
      omega
    rw [Path.join_end,Path.join_end,Path.rev_end,ew,endt,mul_add]
    have e := endt ((t.atTime t.len).symm x)
    rw [Homeomorph.apply_symm_apply] at e
    rw [add_right_comm,← e,pow_succ',mul_assoc]

def binary (β : ℤ_[p]ˣ) (h : ℕ) : ∀ n : ℕ, (Fin n → Bool) → ℤ_[p]
  | 0,_ => 0
  | n+1,v => (if v 0 then 1 else 0) + β.val^h * binary β h n (fun i => v i.succ)

def Independent (β : ℤ_[p]ˣ) (h : ℕ) := ∀ n, Function.Injective (binary β h n)

theorem word (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (h n : ℕ) (v : Fin n → Bool) :
    Realizes (normalized u β b) ((2*h+1)*n) (u.val * binary β h n v) := by
  induction n with
  | zero =>
    refine ⟨Path.nil _,Nat.zero_le _,fun x => ?_⟩
    simp [binary,Path.nil]
  | succ n ih =>
    have a := plus (digit u β b (v 0)) (scale (ih (fun i => v i.succ)) h)
    rw [binary,mul_add u.val,mul_left_comm u.val (β.val^h)]
    rw [show (2*h+1)*(n+1) = 1+((2*h+1)*n+2*h) by rw [Nat.mul_succ]; omega]
    simpa only [mul_ite,mul_one,mul_zero] using a

theorem collision (u β : ℤ_[p]ˣ) (b : ℤ_[p]) {h : ℕ} (free : Independent β h)
    {s n : ℕ} (many : p^s < 2^n) :
    ∃ w : Path (normalized u β b), w.len ≤ 2*((2*h+1)*n) ∧ ∃ δ, w.returns s δ := by
  let f := fun a => u.val * binary β h n a
  obtain ⟨a,c,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => PadicInt.toZModPow s (f a)) (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card]
      exact many)
  obtain ⟨w,hw,ew⟩ := (word u β b h n a).sub (word u β b h n c)
  refine ⟨w,by omega,f a - f c,?_,?_,ew⟩
  · exact sub_ne_zero.mpr (fun e => ne (free n (mul_left_cancel₀ u.ne_zero e)))
  · exact (map_sub _ _ _).trans (sub_eq_zero.mpr eq)

end ExceptionalSets
