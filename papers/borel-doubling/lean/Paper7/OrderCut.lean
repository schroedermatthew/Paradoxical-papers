import Paper7.OrderCycle
import Paper7.OrderDivision

/-! # Paper 7, §8.4. Consecutive cuts and concatenation of rows -/

noncomputable section
open Classical Function
namespace Paper7.Ordering

variable {X : Type*} [MeasurableSpace X] {k m n : ℕ} {R : X → X → Prop}

namespace Rows

theorem ext {L M : Rows X k} (a : ∀ x, L.pos x = M.pos x)
    (b : ∀ x i, L.row x i = M.row x i) : L = M := by
  cases L
  cases M
  rw [Rows.mk.injEq]
  exact ⟨funext a,funext fun x => funext (b x)⟩

def clip (hk : 0 < k) (i : Fin m) : Fin k := ⟨i.val % k,Nat.mod_lt _ hk⟩

def embed (_hk : 0 < k) (hd : k ∣ m) (i : Fin m) (j : Fin k) : Fin m :=
  ⟨k * (i.val / k) + j.val, by
    have l : i.val / k < m / k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hd]; exact i.isLt)
    have h := Nat.mul_le_mul_left k l
    rw [Nat.mul_succ,Nat.mul_div_cancel' hd] at h
    omega⟩

theorem embed_val (hk : 0 < k) (hd : k ∣ m) (i : Fin m) (j : Fin k) :
    (embed hk hd i j).val + i.val % k = i.val + j.val := by
  have := Nat.div_add_mod i.val k
  unfold embed
  simp only
  omega

theorem clip_embed (hk : 0 < k) (hd : k ∣ m) (i : Fin m) (j : Fin k) :
    clip hk (embed hk hd i j) = j := by
  apply Fin.ext
  simp [clip,embed,Nat.mod_eq_of_lt j.isLt]

theorem embed_twice (hk : 0 < k) (hd : k ∣ m) (i : Fin m) (j l : Fin k) :
    embed hk hd (embed hk hd i j) l = embed hk hd i l := by
  apply Fin.ext
  simp [embed,Nat.mul_add_div hk,Nat.div_eq_of_lt j.isLt]

/-- Consecutive k-blocks of a row whose size is divisible by k. -/
def cut (L : Rows X m) (hk : 0 < k) (hd : k ∣ m) : Rows X k where
  pos x := clip hk (L.pos x)
  row x i := L.row x (embed hk hd (L.pos x) i)
  index := L.index.comp (clip hk)
  entry i := L.lookup (fun j => embed hk hd j i)
  self x := by
    have h : embed hk hd (L.pos x) (clip hk (L.pos x)) = L.pos x :=
      Fin.ext (Nat.div_add_mod _ _)
    rw [h,L.self]
  position x i := by rw [L.position,clip_embed]
  same x i := by
    funext j
    rw [L.same,L.position,embed_twice]

theorem cut_diameter (L : Rows X m) (hk : 0 < k) (hd : k ∣ m) {b : ℕ}
    (h : Diameter R b L) : Diameter R b (L.cut hk hd) :=
  fun x _ _ => h x _ _

theorem cut_self (L : Rows X k) (hk : 0 < k) : L.cut hk (dvd_refl _) = L := by
  apply Rows.ext
  · intro x
    exact Fin.ext (Nat.mod_eq_of_lt (L.pos x).isLt)
  · intro x i
    apply congrArg (L.row x)
    apply Fin.ext
    simp [embed,Nat.div_eq_of_lt (L.pos x).isLt]

/-- A smaller cut is independent of an intervening divisible row size. -/
theorem cut_cut (L : Rows X n) (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m) (hmn : m ∣ n) :
    (L.cut hm hmn).cut hk hkm = L.cut hk (hkm.trans hmn) := by
  apply Rows.ext
  · intro x
    exact Fin.ext (Nat.mod_mod_of_dvd (L.pos x).val hkm)
  · intro x j
    let i := L.pos x
    change L.row x (embed hm hmn i (embed hk hkm (clip hm i) j)) =
      L.row x (embed hk _ i j)
    apply congrArg (L.row x)
    apply Fin.ext
    have h₁ := embed_val hm hmn i (embed hk hkm (clip hm i) j)
    have h₂ := embed_val hk hkm (clip hm i) j
    have h₃ := embed_val hk (hkm.trans hmn) i j
    rw [show (clip hm i).val = i.val % m from rfl,Nat.mod_mod_of_dvd _ hkm] at h₂
    omega

variable (L : Rows X k) (M : Rows X m) (z : Fin k)

def center (x : X) := L.row x z

/-- The auxiliary division takes equal positions of the old blocks to equal
positions. Only the copies at z are used when reading the new blocks. -/
def Preserves : Prop := ∀ x i, L.pos (M.row x i) = L.pos x

variable (h : L.Preserves M)

include h in
theorem center_again (x : X) (i : Fin m) (j : Fin k) :
    L.center z (L.row (M.row (L.center z x) i) j) = M.row (L.center z x) i := by
  unfold center
  rw [L.same]
  have hx := h (L.row x z) i
  rw [L.position] at hx
  have eq := L.self (M.row (L.row x z) i)
  rw [hx] at eq
  exact eq

/-- Concatenate the ordered old rows in the order of their representatives. -/
def concat (h : L.Preserves M) : Rows X (m*k) where
  pos x := finProdFinEquiv (M.pos (L.center z x), L.pos x)
  row x i := L.row (M.row (L.center z x) (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2
  index := ((M.index.pre (L.entry z)).prod L.index).comp finProdFinEquiv
  entry i := (L.entry _).comp ((M.entry _).comp (L.entry z))
  self x := by simp [L.self,M.self,center,L.same]
  position x i := by
    rw [center_again L M z h, M.position, L.position]
    exact finProdFinEquiv.apply_symm_apply _
  same x i := by
    funext j
    rw [center_again L M z h,M.same]

theorem embed_pair (hk : 0 < k) (i : Fin m) (j l : Fin k) :
    embed hk (dvd_mul_left k m) (finProdFinEquiv (i,j)) l = finProdFinEquiv (i,l) := by
  apply Fin.ext
  change k * ((j.val + k*i.val) / k) + l.val = l.val + k*i.val
  rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt j.isLt,zero_add,add_comm]

theorem cut_concat (h : L.Preserves M) (hk : 0 < k) :
    (L.concat M z h).cut hk (dvd_mul_left k m) = L := by
  apply Rows.ext
  · intro x
    apply Fin.ext
    change ((L.pos x).val + k*(M.pos (L.center z x)).val) % k = (L.pos x).val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (L.pos x).isLt]
  · intro x i
    simp only [cut,concat,embed_pair,Equiv.symm_apply_apply,M.self,center,L.same]

theorem concat_diameter (h : L.Preserves M) {a b : ℕ}
    (hL : Diameter R a L) (hM : Diameter R b M) :
    Diameter R (a+b+a) (L.concat M z h) := by
  intro x i j
  let y := M.row (L.center z x) (finProdFinEquiv.symm i).1
  let w := M.row (L.center z x) (finProdFinEquiv.symm j).1
  have e₁ := hL y (finProdFinEquiv.symm i).2 (L.pos y)
  have e₂ := hL w (L.pos w) (finProdFinEquiv.symm j).2
  rw [L.self] at e₁ e₂
  exact (e₁.join (hM (L.center z x) _ _) le_rfl).join e₂ le_rfl

end Rows
end Paper7.Ordering
