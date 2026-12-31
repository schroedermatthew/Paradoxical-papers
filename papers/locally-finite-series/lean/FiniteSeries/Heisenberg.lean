import FiniteSeries.Printed
import Mathlib.Tactic.Ring

/-! # §6.4. The integral Heisenberg quotient and the obstruction to virtual abelianness -/

noncomputable section
namespace FiniteSeries

@[ext]
structure Heisenberg where
  x : ℤ
  y : ℤ
  z : ℤ

namespace Heisenberg
open Subgroup
open scoped Classical commutatorElement

def idH : Heisenberg := ⟨0,0,0⟩
def op (a b : Heisenberg) : Heisenberg := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x*b.y⟩
def rev (a : Heisenberg) : Heisenberg := ⟨-a.x,-a.y,-a.z + a.x*a.y⟩

instance : Group Heisenberg where
  one := idH
  mul := op
  inv := rev
  one_mul a := by change op idH a = a;ext <;> simp [op,idH]
  mul_one a := by change op a idH = a;ext <;> simp [op,idH]
  mul_assoc a b c := by change op (op a b) c = op a (op b c);ext <;> simp [op] <;> ring
  inv_mul_cancel a := by change op (rev a) a = idH;ext <;> simp [op,rev,idH]

def u : Heisenberg := ⟨1,0,0⟩
def v : Heisenberg := ⟨0,1,0⟩
def w : Heisenberg := ⟨0,0,1⟩

@[simp] theorem mul_x (a b : Heisenberg) : (a*b).x = a.x + b.x := rfl
@[simp] theorem mul_y (a b : Heisenberg) : (a*b).y = a.y + b.y := rfl
@[simp] theorem mul_z (a b : Heisenberg) : (a*b).z = a.z + b.z + a.x*b.y := rfl

theorem comm (a b : Heisenberg) :
    ⁅a,b⁆ = (⟨0,0,a.x*b.y-b.x*a.y⟩ : Heisenberg) := by
  rw [commutatorElement_def]
  change a*b*(⟨-a.x,-a.y,-a.z+a.x*a.y⟩ : Heisenberg) *
    (⟨-b.x,-b.y,-b.z+b.x*b.y⟩ : Heisenberg) = _
  ext <;> simp; ring

instance : Group.IsNilpotent Heisenberg := by
  refine ⟨2,eq_top_iff.mpr ?_⟩
  intro a _
  apply mem_upperCentralSeries_succ_iff.mpr
  intro b
  rw [upperCentralSeries_one,comm]
  apply Subgroup.mem_center_iff.mpr
  intro c
  ext <;> simp; ring

theorem straight (a : Heisenberg) (p : a.x*a.y = 0) (n : ℕ) :
    a^n = ⟨n*a.x,n*a.y,n*a.z⟩ := by
  induction n with
  | zero => rw [pow_zero]; change (⟨0,0,0⟩ : Heisenberg) = _;simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext <;> simp [add_mul,mul_assoc,p]

theorem line (a : Heisenberg) (p : a.x*a.y = 0) (n : ℤ) :
    a^n = ⟨n*a.x,n*a.y,n*a.z⟩ := by
  cases n with
  | ofNat i => exact straight a p i
  | negSucc i =>
    rw [zpow_negSucc,straight a p]
    let t := (i:ℤ)+1
    change (⟨-(t*a.x),-(t*a.y),-(t*a.z)+(t*a.x)*(t*a.y)⟩ : Heisenberg) = _
    have e : Int.negSucc i = -t := rfl
    rw [e,show (t*a.x)*(t*a.y) = t*t*(a.x*a.y) by ring,p]
    simp

theorem generators : Subgroup.closure ({u,v} : Set Heisenberg) = ⊤ := by
  let H := Subgroup.closure ({u,v} : Set Heisenberg)
  have hu : u ∈ H := Subgroup.subset_closure (by simp)
  have hv : v ∈ H := Subgroup.subset_closure (by simp)
  have hw : w ∈ H := by
    have a := H.mul_mem (H.mul_mem (H.mul_mem hu hv) (H.inv_mem hu)) (H.inv_mem hv)
    rw [← commutatorElement_def,comm] at a
    exact a
  apply eq_top_iff.mpr
  intro a _
  have e : v^a.y * u^a.x * w^a.z = a := by
    rw [line v (by decide),line u (by decide),line w (by decide)]
    ext <;> simp [u,v,w]
  exact e ▸ H.mul_mem (H.mul_mem (H.zpow_mem hv _) (H.zpow_mem hu _)) (H.zpow_mem hw _)

instance : Group.FG Heisenberg := by
  apply Group.isMulFG_iff.mpr
  exact ⟨{u,v},by simpa using generators⟩

theorem torsion_free (a : Heisenberg) (h : IsOfFinOrder a) : a = 1 := by
  obtain ⟨n,l,e⟩ := h.exists_pow_eq_one
  have p : (n:ℤ) ≠ 0 := by omega
  have xy (j : ℕ) : (a^j).x = j*a.x ∧ (a^j).y = j*a.y := by
    induction j with
    | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact ⟨rfl,rfl⟩
    | succ j ih => simp [pow_succ,ih.1,ih.2,add_mul]
  obtain ⟨x,y⟩ := xy n
  rw [e] at x y
  have ax : a.x = 0 := (mul_eq_zero.mp x.symm).resolve_left p
  have ay : a.y = 0 := (mul_eq_zero.mp y.symm).resolve_left p
  rw [straight a (by rw [ax,zero_mul])] at e
  have az : a.z = 0 := (mul_eq_zero.mp (congrArg z e)).resolve_left p
  exact Heisenberg.ext ax ay az

theorem powers (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : u^m*v^n ≠ v^n*u^m := by
  rw [straight u (by decide),straight v (by decide)]
  intro e
  have h := congrArg z e
  simp [u,v] at h
  omega

theorem obstruction {G Q : Type} [Group G] [Group Q] (φ : G →* Heisenberg)
    (onto : Function.Surjective φ) (π : G →* Q) (loc : LocallyFinite π)
    (P : Subgroup Q) [P.FiniteIndex] (ab : ∀ a ∈ P, ∀ b ∈ P, a*b = b*a) : False := by
  obtain ⟨a,ha⟩ := onto u
  obtain ⟨b,hb⟩ := onto v
  obtain ⟨m,hm,_,x⟩ := exists_pow_mem_of_index_ne_zero P.index_ne_zero_of_finite (π a)
  obtain ⟨n,hn,_,y⟩ := exists_pow_mem_of_index_ne_zero P.index_ne_zero_of_finite (π b)
  let g := a^m*b^n*(b^n*a^m)⁻¹
  have hg : g ∈ π.ker := by simp [g,ab _ x _ y]
  let H := Subgroup.closure ({g} : Set G)
  let := (loc {g} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hg)).fintype
  let q : H := ⟨g,Subgroup.subset_closure (Set.mem_singleton _)⟩
  obtain ⟨k,hk,f⟩ := (isOfFinOrder_of_finite q).exists_pow_eq_one
  have ft : g^k = 1 := congrArg Subtype.val f
  have e := torsion_free (φ g) (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [← map_pow,ft,map_one]⟩)
  exact powers m n hm hn (by simpa only [g,map_mul,map_pow,map_inv,ha,hb,mul_inv_eq_one] using e)

#print axioms generators
#print axioms torsion_free
#print axioms obstruction
end Heisenberg
end FiniteSeries
