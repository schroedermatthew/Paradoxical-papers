import Paper8.TowerDefs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! §§10–11. Finite couplings for topological amenability.
An empirical distribution is continuous if each sample is locally
constant. An unmatched fraction ε costs at most 2ε in ℓ¹. -/

noncomputable section
open Finset
open scoped Classical
namespace Paper8.Sample

def err {G : Type} (a b : G) : ℝ := if a = b then 0 else 1

def Good (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ L : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → X → G),
      (∀ i, IsLocallyConstant (p i)) ∧
      ∀ g ∈ L, ∀ x : X, ∃ e : Equiv.Perm I,
        ∑ i, err (g * p i x) (p (e i) (g • x)) < ε * Fintype.card I

variable {G X I : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [Fintype I] [Nonempty I]

private def atom (c : ℝ) (a h : G) : ℝ := if h = a then c else 0

omit [Group G] [Nonempty I] in
private lemma estimate (c : ℝ) (hc : 0 ≤ c) (a b : I → G) :
    (∑' h, |(∑ i, atom c (b i) h) - ∑ i, atom c (a i) h|) ≤
      2 * c * ∑ i, err (a i) (b i) := by
  let f (i : I) (h : G) := |atom c (b i) h - atom c (a i) h|
  have hs (i) : Summable (f i) :=
    ((hasSum_ite_eq (b i) c).summable.sub (hasSum_ite_eq (a i) c).summable).abs
  have bound (i) : ∑' h, f i h ≤ 2 * c * err (a i) (b i) := by
    by_cases he : a i = b i
    · simp [f,he,err]
    rw [err,ite_eq_right he,mul_one,two_mul]
    have ha : HasSum (atom c (a i)) c := hasSum_ite_eq _ _
    have hb : HasSum (atom c (b i)) c := hasSum_ite_eq _ _
    refine hasSum_le ?_ (hs i).hasSum (hb.add ha)
    intro h
    simp only [f,atom]
    split_ifs <;> simp [abs_of_nonneg hc,hc]
  have sum := (hasSum_sum (s := univ) fun i _ => (hs i).hasSum)
  have le (h) : |(∑ i, atom c (b i) h) - ∑ i, atom c (a i) h| ≤ ∑ i, f i h := by
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [mul_sum]
  exact (hasSum_le le (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) le
    sum.summable).hasSum sum).trans (sum_le_sum fun i _ => bound i)

theorem Good.amenable (good : Good G X) : TopologicallyAmenable G X := by
  intro L δ hδ
  obtain ⟨I,fi,ne,p,hp,test⟩ := good L (δ/2) (by positivity)
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let μ (x : X) : lp (fun _ : G => ℝ) 1 := ∑ i, lp.single 1 (p i x) n⁻¹
  have eq (x : X) (h : G) : μ x h = ∑ i, atom n⁻¹ (p i x) h := by
    unfold μ
    rw [FunLike.coe_sum,Finset.sum_apply]
    exact sum_congr rfl fun i _ => by simp [lp.single_apply,Pi.single_apply,atom]
  refine ⟨μ,continuous_finsetSum _ (fun i _ =>
    ((hp i).comp (fun a => (lp.single 1 a n⁻¹ : lp (fun _ : G => ℝ) 1))).continuous),?_,?_,?_⟩
  · intro x h
    rw [eq]
    exact sum_nonneg (fun _ _ => by unfold atom; split <;> positivity)
  · intro x
    simp_rw [eq]
    have hs (i : I) : HasSum (atom n⁻¹ (p i x)) n⁻¹ := hasSum_ite_eq _ _
    rw [(hasSum_sum (s := univ) (fun i _ => hs i)).tsum_eq,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  · intro g hg x
    obtain ⟨e,he⟩ := test g hg x
    let b (i : I) := g⁻¹ * p (e i) (g • x)
    have hb (h : G) : μ (g • x) (g*h) = ∑ i, atom n⁻¹ (b i) h := by
      rw [eq,← Equiv.sum_comp e]
      exact sum_congr rfl fun i _ => by simp [b,atom,eq_inv_mul_iff_mul_eq]
    simp_rw [hb,eq]
    refine lt_of_le_of_lt (estimate n⁻¹ (by positivity) (fun i => p i x) b) ?_
    simp only [err,b,eq_inv_mul_iff_mul_eq] at he ⊢
    refine (mul_lt_mul_of_pos_left he (by positivity : 0 < 2 * n⁻¹)).trans_eq ?_
    change 2 * n⁻¹ * (δ / 2 * n) = δ
    field_simp

end Paper8.Sample
