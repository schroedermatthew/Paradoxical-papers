import Paper8.ExampleAbelian
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Ring

/-! §§10–11. Lift a finite sample over a compact factor across an
extension. Only finitely many section corrections need to be tested. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Sample

variable {G Q N X Y : Type} [Group G] [Group Q] [Group N]
    [TopologicalSpace X] [CompactSpace X] [MulAction Q X]
    [TopologicalSpace Y] [MulAction G Y]

theorem Good.lift (base : Good Q X) (kernel : Approx N)
    (π : G →* Q) (s : Q → G) (κ : N →* G) (c : G → Q → N)
    (hc : ∀ g q, g * s q = s (π g * q) * κ (c g q))
    (f : Y → X) (hf : Continuous f) (eq : ∀ g y, f (g • y) = π g • f y) : Good G Y := by
  intro L ε hε
  obtain ⟨I,fi,ni,p,hp,t⟩ := base (L.image π) (ε/2) (by positivity)
  let S := univ.biUnion (fun i : I => (hp i).range_finite.toFinset)
  let D := (L ×ˢ S).image (fun z => c z.1 z.2)
  obtain ⟨J,fj,nj,z,tz⟩ := kernel D (ε/2) (by positivity)
  let w (u : I × J) (y : Y) := s (p u.1 (f y)) * κ (z u.2)
  refine ⟨I × J,inferInstance,inferInstance,w,fun u =>
    ((hp u.1).comp_continuous hf).comp (fun a => s a * κ (z u.2)),?_⟩
  intro g hg y
  obtain ⟨e,he⟩ := t _ (mem_image_of_mem π hg) (f y)
  have mem (i : I) : c g (p i (f y)) ∈ D := by
    refine mem_image.mpr ⟨(g,p i (f y)),mem_product.mpr ⟨hg,mem_biUnion.mpr ⟨i,mem_univ _,?_⟩⟩,rfl⟩
    exact ((hp i).range_finite.mem_toFinset).mpr ⟨_,rfl⟩
  choose a ha using fun i => tz _ (mem i)
  let k := Equiv.prodShear e a
  let B (i : I) := err (π g * p i (f y)) (p (e i) (π g • f y))
  let C (i : I) (j : J) := err (c g (p i (f y)) * z j) (z (a i j))
  have step (i : I) (j : J) :
      err (g * w (i,j) y) (w (k (i,j)) (g • y)) ≤ B i + C i j := by
    change err (g * (s (p i (f y)) * κ (z j)))
      (s (p (e i) (f (g • y))) * κ (z (a i j))) ≤ _
    rw [← mul_assoc,hc,mul_assoc,← map_mul,eq]
    unfold B C err
    split_ifs <;> norm_num
    grind
  have hj : (0:ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  refine ⟨k,?_⟩
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  calc
    _ ≤ ∑ i, ∑ j, (B i + C i j) := sum_le_sum fun i _ => sum_le_sum fun j _ => step i j
    _ ≤ ∑ i, ((Fintype.card J:ℝ) * B i + ε / 2 * Fintype.card J) := by
      apply sum_le_sum
      intro i _
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      exact add_le_add_right (ha i).le _
    _ < _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      have hB : (∑ i, B i) < ε/2 * Fintype.card I := he
      exact (add_lt_add_left (mul_lt_mul_of_pos_left hB hj) _).trans_eq (by ring)

open SemidirectProduct

theorem Good.semidirect (base : Good Q X) (kernel : Approx N)
    (φ : Q →* MulAut N) [MulAction (SemidirectProduct N Q φ) Y]
    (f : Y → X) (hf : Continuous f)
    (eq : ∀ (g : SemidirectProduct N Q φ) y, f (g • y) = g.right • f y) :
    Good (SemidirectProduct N Q φ) Y := by
  refine base.lift kernel rightHom inr inl
    (fun g q => φ (g.right * q)⁻¹ g.left) ?_ f hf eq
  intro g q
  apply SemidirectProduct.ext
  · change g.left * φ g.right 1 = 1 * φ (g.right * q) (φ (g.right * q)⁻¹ g.left)
    rw [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply,map_one,mul_one,one_mul]
  · exact (mul_one _).symm

end Paper8.Sample
