import Paper8.RankExampleClass
import Paper8.GrowthDefs

/-! §7.4. Successive commutators of two generators map to the
individual basis translations. Their word lengths have a common
bound for each fixed class. -/

open SemidirectProduct Finset
open scoped commutatorElement Classical
noncomputable section
namespace Paper8.Jordan
variable {c : ℕ}

def unitVec (c i : ℕ) : X c := Multiplicative.ofAdd (fun j => if j.val = i then 1 else 0)

theorem shift (c i : ℕ) :
    ⁅(inr z : Target c),(inl (unitVec c i) : Target c)⁆ = inl (unitVec c (i+1)) := by
  rw [conj_translation]
  apply congrArg inl
  apply Multiplicative.toAdd.injective
  funext j
  change (action c z (unitVec c i)).toAdd j + -(unitVec c i).toAdd j = _
  rw [at_one]
  change ((if j.val = i then (1:ℤ) else 0) +
    (if j.val = 0 then 0 else (if j.val - 1 = i then 1 else 0))) +
    -(if j.val = i then 1 else 0) = if j.val = i+1 then 1 else 0
  split_ifs <;> omega

def gen (c : ℕ) (j : Fin 2) := proj c (FreeGroup.of j)

def onto (hc : 0 < c) : Factor c →* Target c :=
  let f := FreeGroup.lift (fun j : Fin 2 => if j = 0 then (inr z : Target c)
    else inl (unitVec c 0))
  QuotientGroup.lift (relations c) f (descends hc f)

theorem gen_zero (hc : 0 < c) : onto hc (gen c 0) = inr z := by
  unfold onto gen proj
  erw [QuotientGroup.lift_mk',FreeGroup.lift_apply_of]
  rfl

theorem gen_one (hc : 0 < c) : onto hc (gen c 1) = inl (unitVec c 0) := by
  unfold onto gen proj
  erw [QuotientGroup.lift_mk',FreeGroup.lift_apply_of]
  rfl

def basis (c : ℕ) : ℕ → Factor c
  | 0 => gen c 1
  | i+1 => ⁅gen c 0,basis c i⁆

theorem basis_image (hc : 0 < c) (i : ℕ) :
    onto hc (basis c i) = inl (unitVec c i) := by
  induction i with
  | zero => exact gen_one _
  | succ i ih => rw [basis,map_commutatorElement,gen_zero,ih,shift]

def cost : ℕ → ℕ
  | 0 => 1
  | i+1 => 1 + cost i + 1 + cost i

variable {G : Type} [Group G]

def pair (ι : Factor c →* G) : Finset G := {ι (gen c 0),ι (gen c 1)}

theorem word (ι : Factor c →* G) (i : ℕ) : ι (basis c i) ∈ wordBall (pair ι) (cost i) := by
  have h : ι (gen c 0) ∈ wordBall (pair ι) 1 := wordBall.generator (mem_insert_self _ _)
  induction i with
  | zero => exact wordBall.generator (mem_insert_of_mem (mem_singleton_self _))
  | succ i ih =>
    rw [basis,map_commutatorElement,commutatorElement_def,cost]
    exact wordBall.mul (wordBall.mul (wordBall.mul h ih) (wordBall.inv h)) (wordBall.inv ih)

def lengthBound (c : ℕ) := univ.sup (fun i : Fin c => cost i.val) + 1

theorem multiples (ι : Factor c →* G) (n : ℕ) (a : Fin n) (i : Fin c) :
    ι ((basis c i.val)^a.val) ∈ wordBall (pair ι) (n * lengthBound c) := by
  have aux (k : ℕ) : (ι (basis c i.val))^k ∈ wordBall (pair ι) (k * cost i.val) := by
    induction k with
    | zero => rw [pow_zero]; exact wordBall.one _ _
    | succ k ih => rw [pow_succ,Nat.succ_mul]; exact wordBall.mul ih (word ι _)
  rw [map_pow]
  exact wordBall.mono (Nat.mul_le_mul a.isLt.le ((le_sup
    (f := fun i : Fin c => cost i.val) (mem_univ i)).trans (Nat.le_succ _))) (aux _)

end Paper8.Jordan
