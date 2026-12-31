import LampQueries.Rule
import Mathlib.Data.Nat.Log

/-! # §5. Tie and boundary errors on the union of two windows -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

def depth (N : ℕ) := Nat.clog 2 (16*N*(N^(N+1))^2)

variable {N : ℕ} {s : W}

def outer (N : ℕ) (s : W) :=
  (univ : Finset (Pool N s)).filter fun g => g.val ∈ edge (window N 1) (window N s)

theorem edge_count (pos : 0 < N) (hs : Moves s) :
    N * (outer N s).card ≤ 4 * Fintype.card (Pool N s) := by
  have sub : (outer N s).image Subtype.val ⊆ edge (window N 1) (window N s) := by
    intro x hx
    obtain ⟨z,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2
  have b := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at b
  rw [Fintype.card_coe]
  exact ((Nat.mul_le_mul_left _ b).trans (boundary pos hs)).trans
    (Nat.mul_le_mul_left _ (card_le_card subset_union_left))

theorem edge_risk (pos : 0 < N) (hs : Moves s) (d : ℕ) :
    ν.real (⋃ i ∈ outer N s, Fair.wins (alloc N d s) i) ≤ 4/(N:ℝ) := by
  obtain ⟨x,hx⟩ := nonempty pos 1
  have e : Nonempty (Pool N s) := ⟨⟨x,mem_union_left _ hx⟩⟩
  have p : 0 < (Fintype.card (Pool N s):ℝ) := by positivity
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  apply (sum_le_sum (s := outer N s) (fun i _ =>
    Fair.win_bound (addr := alloc N d s) (distinct hs) i)).trans
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ p (by positivity),mul_comm]
  exact_mod_cast edge_count pos hs

theorem tie_risk (pos : 0 < N) (hs : Moves s) :
    ν.real (Fair.tied (alloc N (depth N) s)) ≤ 1/(2*(N:ℝ)) := by
  apply (Fair.tie_bound (addr := alloc N (depth N) s) (distinct hs)).trans
  rw [Fintype.card_coe,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have u := union_size N s
  have le : (window N 1 ∪ window N s).card^2 * (2*N) ≤ 2^depth N := by
    refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) _)
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u 2)).trans ?_
    have a : 8*N*(N^(N+1))^2 ≤ 16*N*(N^(N+1))^2 := by gcongr; omega
    linarith
  exact_mod_cast le

theorem defect (pos : 0 < N) (hs : Moves s) :
    let u := rule pos (depth N)
    ν.real {x | u (act s x) ≠ u x + s.height} ≤ 9/(2*(N:ℝ)) := by
  let f := alloc N (depth N) s
  have inc : {x | rule pos (depth N) (act s x) ≠ rule pos (depth N) x + s.height} ⊆
      Fair.tied f ∪ ⋃ i ∈ outer N s, Fair.wins f i := by
    intro x hx
    by_cases a : x ∈ Fair.tied f
    · exact Or.inl a
    obtain ⟨y,hy⟩ := nonempty pos 1
    have t : (univ : Finset (Pool N s)).Nonempty := ⟨⟨y,mem_union_left _ hy⟩,mem_univ _⟩
    obtain ⟨i,hi,m⟩ := univ.exists_min_image (Fair.key f x) t
    have win : x ∈ Fair.wins f i := fun j ne =>
      lt_of_le_of_ne (m j (mem_univ _)) (fun eq => a ⟨i,j,ne,eq⟩)
    have b : i ∈ outer N s :=
      mem_filter.mpr ⟨hi,by_contra fun c => hx (agree pos win c)⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,b,win⟩)
  refine ((measureReal_mono inc).trans (measureReal_union_le _ _)).trans ?_
  refine (add_le_add (tie_risk pos hs) (edge_risk pos hs (depth N))).trans ?_
  field_simp
  norm_num

end LampQueries.Box
