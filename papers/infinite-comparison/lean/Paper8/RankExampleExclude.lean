import Paper8.RankExampleGrowth
import Paper8.SubgroupMoves
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index

/-! §10.3. Both exclusions hold inside every finite-index subgroup,
simultaneously for all quotient maps and all tower subgroups. -/

open Finset
open scoped Classical
namespace Paper8.Dyadic
variable {G : Type} [Group G]

def FiniteRadical : Prop :=
  ∀ {L : Type} [Group L] (A : Subgroup L) [A.Normal] [Group.IsSolvable A]
    {p : ℕ}, Towers L p → Finite A

/-- The two certificates in the examples: an expanding pair, and a
finite list whose joint centralizer stays in N even after taking powers. -/
structure Certificate (N : Subgroup G) : Prop where
  sol : Group.IsSolvable N
  tor : ∀ x ∈ N, IsOfFinOrder x → x = 1
  pair : ∃ a ∈ N, ∃ v ∈ N, v ≠ 1 ∧ a*v = v^2*a
  test : ∃ T : Finset G, (∀ t ∈ T, t ∈ N) ∧ ∀ x : G,
    (∀ t ∈ T, ∃ k : ℕ, 0 < k ∧ x*t^k = t^k*x) → x ∈ N

def Outside (G : Type) [Group G] : Prop :=
  ∀ Δ : Subgroup G, Δ.FiniteIndex →
    (∀ {Q : Type} [Group Q] (π : Δ →* Q), Function.Surjective π →
      ∀ {p : ℕ}, Towers Q p → ∀ b, ¬ PolyKernel π b) ∧ ¬SubgroupTowers Δ

lemma subsol (N : Subgroup G) [Group.IsSolvable N] (H : Subgroup G) :
    Group.IsSolvable (N.subgroupOf H) :=
  Group.isSolvable_of_isSolvable_injective (H.subtype.subgroupComap_injective N H.subtype_injective)

theorem Certificate.not_growth {N : Subgroup G} [N.Normal]
    (h : Certificate N) (fin : FiniteRadical) (Δ : Subgroup G) [Δ.FiniteIndex]
    {Q : Type} [Group Q] (π : Δ →* Q) (onto : Function.Surjective π) {p : ℕ}
    (ht : Towers Q p) (b : ℕ → ℕ) : ¬ PolyKernel π b := by
  intro hg
  let K := N.subgroupOf Δ
  let : Group.IsSolvable N := h.sol
  let : Group.IsSolvable K := subsol N Δ
  let : Group.IsSolvable (K.map π) := Group.isSolvable_of_surjective (π.subgroupMap_surjective K)
  let : (K.map π).Normal := (inferInstance : K.Normal).map π onto
  let : Finite (K.map π) := fin (K.map π) ht
  have killed (x : G) (hx : x ∈ N) :
      ∃ y : Δ, π y = 1 ∧ ∃ n : ℕ, 0 < n ∧ y.val = x^n := by
    obtain ⟨n,hn,_,hy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero (H := Δ)) x
    let y : Δ := ⟨x^n,hy⟩
    let c := π.subgroupMap K ⟨y,N.pow_mem hx n⟩
    obtain ⟨m,hm,he⟩ := (isOfFinOrder_of_finite c).exists_pow_eq_one
    exact ⟨y^m,by rw [map_pow]; exact congrArg Subtype.val he,n*m,Nat.mul_pos hn hm,
      by rw [pow_mul]; rfl⟩
  obtain ⟨a,ha,v,hv,hv',rel⟩ := h.pair
  obtain ⟨u,hu,n,hn,en⟩ := killed a ha
  obtain ⟨w,hw,m,hm,em⟩ := killed v hv
  have relation : u*w = w^(2^n : ℕ)*u := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul,Subgroup.coe_pow,en,em,scale_power rel]
  have inf : ¬ IsOfFinOrder w := by
    intro hw'
    obtain ⟨i,hi,eq⟩ := hw'.exists_pow_eq_one
    have he : v^(m*i) = 1 := by rw [pow_mul,← em]; exact congrArg Subtype.val eq
    exact hv' (h.tor _ hv (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.mul_pos hm hi,he⟩))
  exact no_polynomial hg (Nat.one_lt_two_pow hn.ne') relation inf hu hw

theorem Certificate.not_subgroup {N : Subgroup G} [N.Normal]
    (h : Certificate N) (fin : FiniteRadical) (Δ : Subgroup G) [Δ.FiniteIndex] :
    ¬SubgroupTowers Δ := by
  intro hyp
  obtain ⟨T,hT,detect⟩ := h.test
  choose k hk _ hmem using fun t : T =>
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero (H := Δ)) t.val
  let v (t : T) : Δ := ⟨t.val^(k t),hmem t⟩
  let S := insert (1:Δ) (univ.image v)
  obtain ⟨H,p,_,ht,hinf⟩ := hyp S (insert_nonempty _ _)
  let K := N.subgroupOf Δ
  let : Group.IsSolvable N := h.sol
  let : Group.IsSolvable K := subsol N Δ
  let : Group.IsSolvable (K.subgroupOf H) := subsol K H
  let : Finite (K.subgroupOf H) := fin (K.subgroupOf H) ht
  have disj (x : Δ) (hx : x ∈ H) (hy : x ∈ K) : x = 1 := by
    let z : K.subgroupOf H := ⟨⟨x,hx⟩,hy⟩
    obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite z).exists_pow_eq_one
    have eq : x.val^n = 1 := congrArg (fun a : K.subgroupOf H => a.val.val.val) he
    exact Subtype.ext (h.tor x.val hy (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,eq⟩))
  apply hinf
  apply (Set.finite_singleton (1 : Δ)).subset
  intro x hx
  have h0 : x ∈ H := by simpa using hx 1 (mem_insert_self _ _)
  apply disj x h0
  apply detect x.val
  intro t ht'
  let r : T := ⟨t,ht'⟩
  have hv : v r ∈ K := N.pow_mem (hT _ ht') _
  have h1 := hx (v r) (mem_insert_of_mem (mem_image_of_mem v (mem_univ r)))
  have he : v r*x*(v r)⁻¹*x⁻¹ = 1 := disj _ (H.mul_mem h1 (H.inv_mem h0)) (by
    rw [mul_assoc,mul_assoc,← mul_assoc x]
    exact K.mul_mem hv ((inferInstance : K.Normal).conj_mem _ (K.inv_mem hv) x))
  have eq : v r*x = x*v r := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
  exact ⟨k r,hk r,congrArg Subtype.val eq.symm⟩

theorem Certificate.outside {N : Subgroup G} [N.Normal] (h : Certificate N)
    (fin : FiniteRadical) : Outside G := by
  intro Δ hΔ
  exact ⟨fun π onto _ ht => h.not_growth fin Δ π onto ht,h.not_subgroup fin Δ⟩

end Paper8.Dyadic
