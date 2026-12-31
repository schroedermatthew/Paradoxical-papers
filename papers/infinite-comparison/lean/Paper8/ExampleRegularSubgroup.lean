import Paper8.ExampleQuotient
import Paper8.SubgroupMoves
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! §10.2. Every nonzero lamp separates a subgroup with towers from
its conjugate. In particular even the local subgroup test fails. -/

open Paper8.Rotate SemidirectProduct
open scoped Classical
noncomputable section
namespace Paper8.Plane

abbrev lampIn : lamps Z Q →* Regular := inl

private theorem no_period {q : Q} {n m : ℕ} (hne : n ≠ m) (h : q^n = q^m) : q = 1 := by
  wlog lt : n < m generalizing n m
  · exact this hne.symm h.symm (by omega)
  have e : q^(m-n) = 1 := by
    apply mul_right_cancel (b := q^n)
    rw [← pow_add,Nat.sub_add_cancel lt.le,one_mul,h]
  apply freeEquiv.symm.injective
  rw [map_one]
  exact (pow_eq_one_iff_left (show m-n ≠ 0 by omega)).mp
    (by rw [← map_pow,e,map_one])

private theorem shift_stabilizer (u : lamps Z Q) (hne : u ≠ 1)
    (g : Regular) (h : g * lampIn u = lampIn u * g) : πReg g = 1 := by
  have preserved (i : Q) : u.val (g.right * i) = u.val i := by
    have e := congrArg (fun x : Regular => x.left.val (g.right * i)) h
    change g.left.val (g.right * i) * u.val (g.right⁻¹ • (g.right * i)) =
      u.val (g.right * i) * g.left.val ((1:Q)⁻¹ • (g.right * i)) at e
    rw [smul_eq_mul,inv_mul_cancel_left,inv_one,one_smul,mul_comm (u.val _)] at e
    exact (mul_left_cancel e).symm
  have ex : ∃ i, u.val i ≠ 1 := by
    by_contra! bad
    exact hne (Subtype.ext (funext bad))
  obtain ⟨i,hi⟩ := ex
  have same (n : ℕ) : u.val (g.right ^ n * i) = u.val i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,preserved,ih]
  let S := Function.mulSupport u.val
  let : Finite S := (show S.Finite from u.property).to_subtype
  let f (n : ℕ) : S := ⟨g.right ^ n * i,by
    change u.val (g.right ^ n * i) ≠ 1
    rwa [same]⟩
  obtain ⟨n,m,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact no_period ne (mul_right_cancel (congrArg Subtype.val eq))

theorem trivial_intersection (L : Subgroup Regular) {p : ℕ} (ht : Towers L p)
    (g : Regular) (hg : g ∈ L) (hk : πReg g = 1) : g = 1 := by
  let K := πReg.ker.subgroupOf L
  let : Group.IsSolvable πReg.ker := by
    change Group.IsSolvable (Wreath.projection Z Q Q).ker
    rw [Wreath.kernel]
    exact Group.isSolvable_of_surjective lampIn.rangeRestrict_surjective
  let : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
    (L.subtype.subgroupComap_injective πReg.ker L.subtype_injective)
  let : Finite K := finite_solvable_normal K ht
  let z : K := ⟨⟨g,hg⟩,hk⟩
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite z).exists_pow_eq_one
  have e : g^n = 1 := congrArg (fun w : K => w.val.val) he
  obtain ⟨u,rfl⟩ : g ∈ lampIn.range := by
    rw [show lampIn.range = πReg.ker from (Wreath.kernel Z Q Q).symm]
    exact hk
  rw [← map_pow] at e
  have e' : u^n = 1 := inl_injective (e.trans (map_one lampIn).symm)
  have hu : u = 1 := by
    apply Subtype.ext
    funext i
    have eq : (n:ℤ) * (u.val i).toAdd = 0 := by
      rw [← nsmul_eq_mul]
      exact congrArg (fun w : lamps Z Q => (w.val i).toAdd) e'
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp eq).resolve_left (by positivity))
  rw [hu,map_one]

theorem disjoint_conjugate (L : Subgroup Regular) {p : ℕ} (ht : Towers L p)
    (u : lamps Z Q) (hne : u ≠ 1) (g : Regular)
    (hg : g ∈ L) (hc : lampIn u * g * (lampIn u)⁻¹ ∈ L) : g = 1 := by
  have h : πReg (lampIn u) = 1 := rfl
  have e := trivial_intersection L ht _ (L.mul_mem hc (L.inv_mem hg))
    (by simp [h])
  have comm := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
  exact trivial_intersection L ht g hg (shift_stabilizer u hne g comm.symm)

theorem regular_not_subgroup : ¬ SubgroupTowers Regular := by
  intro hyp
  obtain ⟨u,hu⟩ := finite_lamps (fun _ : Fin 1 => (1:Q))
    (Function.injective_of_subsingleton _) (fun _ => 1)
  have ne : u ≠ 1 := by
    intro h
    have eq := hu 0
    rw [h] at eq
    exact zero_ne_one (α := ℤ) eq
  obtain ⟨L,p,_,ht,h⟩ := hyp {1,lampIn u} (by simp)
  apply h
  apply (Set.finite_singleton (1 : Regular)).subset
  intro g hg
  exact disjoint_conjugate L ht u ne g (by simpa using hg 1 (by simp)) (hg _ (by simp))

end Paper8.Plane
