import Paper8.ExampleSolvable
import Paper8.TowerMass

/-! §10.2. A group with towers has no infinite normal subgroup
admitting approximately invariant probabilities. -/

open Finset Paper8.Tower
open scoped Classical
namespace Paper8

theorem finite_amenable_normal {G : Type} [Group G] (H : Subgroup G) [hn : H.Normal]
    [MulAction H Unit] (ha : TopologicallyAmenable H Unit)
    {p : ℕ} (ht : Towers G p) : Finite H := by
  by_contra! inf
  let e (i : Fin (p+1)) : H := Infinite.natEmbedding H i.val
  have inj : Function.Injective e := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding H).injective h)
  let E := univ.image (fun i => (e i).val)
  obtain ⟨B,q,sep,cover⟩ := ht E
  obtain ⟨i,_⟩ := cover 1
  have hp : 0 < p := Nat.zero_le i.val |>.trans_lt i.isLt
  let c (i : Fin p) (j : Fin (p+1)) : H :=
    ⟨q i * (e j).val * (q i)⁻¹,hn.conj_mem _ (e j).property _⟩
  let D := univ.image (fun ij : Fin p × Fin (p+1) => c ij.1 ij.2)
  let ε := 1 / (p : ℝ) - 1 / ((p+1:ℕ) : ℝ)
  have hε : 0 < ε := by
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.lt_succ_self p
  obtain ⟨μ,_,hu,hm,test⟩ := ha D ε hε
  let A (i : Fin p) := {z : H | ∃ x ∈ B i, q i * x = z.val}
  obtain ⟨a,h⟩ := large_member hp (μ ()) (hu ()) (hm ()) A (fun z => cover z.val)
  let T (j : Fin (p+1)) := (fun z : H => c a j * z) '' A a
  have disj (j k : Fin (p+1)) (z : H) (hj : z ∈ T j) (hk : z ∈ T k) : j = k := by
    obtain ⟨x,⟨u,hu',hu''⟩,rfl⟩ := hj
    obtain ⟨y,⟨v,hv',hv''⟩,eq⟩ := hk
    have m (l) : (e l).val ∈ E := mem_image.mpr ⟨l,mem_univ _,rfl⟩
    have he := congrArg Subtype.val eq.symm
    change q a * (e j).val * (q a)⁻¹ * x.val = q a * (e k).val * (q a)⁻¹ * y.val at he
    rw [← hu'',← hv''] at he
    simp only [mul_assoc,inv_mul_cancel_left,mul_right_inj] at he
    exact inj (Subtype.ext (sep _ (m j) _ (m k) _ _ _ hu' _ hv' he).1)
  have gt (j : Fin (p+1)) : 1 / ((p+1:ℕ) : ℝ) < mass (T j) (μ ()) := by
    have mem : c a j ∈ D := mem_image.mpr ⟨(a,j),mem_univ _,rfl⟩
    have mt (z) : z ∈ A a ↔ c a j * z ∈ T j := by
      constructor
      · intro h; exact ⟨z,h,rfl⟩
      · rintro ⟨x,hx,h⟩; rwa [← mul_left_cancel h]
    have htest := test _ mem ()
    rw [show c a j • () = () from rfl] at htest
    have h₁ := (move_estimate (A a) (T j) (c a j) (μ ()) (μ ()) mt).trans_lt htest
    unfold ε at h₁
    linarith [(abs_lt.mp h₁).1]
  have heavy := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => gt j)
  have bad := heavy.trans_le (sum_mass_le_one _ (hu ()) (hm ()) T disj)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,
    div_self (by positivity)] at bad
  exact (lt_irrefl _ bad)

theorem finite_solvable_normal {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    [Group.IsSolvable H] {p : ℕ} (ht : Towers G p) : Finite H := by
  let : MulAction H Unit := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  exact finite_amenable_normal H (Sample.approx_unit.mp (Sample.Approx.solvable H)).amenable ht

end Paper8
