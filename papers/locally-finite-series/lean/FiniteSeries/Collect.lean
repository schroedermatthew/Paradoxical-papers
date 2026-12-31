import FiniteSeries.Lower

/-! # §3.1. Collection and counting in the upper central series -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Growth
open Subgroup

def Poly (V : Finset G) := ∃ c d : ℕ, ∀ n : ℕ, (V^n).card ≤ c*(n+1)^d

theorem split (a : G) (V B : Finset G) (b : 1 ∈ B) (d : ℕ)
    (h : ∀ n k : ℕ, k ≤ n → ∀ x ∈ V, (a^k)⁻¹*x*a^k ∈ B^((n+1)^d))
    (n : ℕ) : (insert a V)^n ⊆ (Finset.range (n+1)).image (a^·) * B^((n+1)^(d+1)) := by
  let m := (n+1)^d
  have aux (j) (l : j ≤ n) (g) (hg : g ∈ (insert a V)^j) :
      ∃ k ≤ j, ∃ u ∈ B^(m*j), a^k*u = g := by
    induction j generalizing g with
    | zero =>
      rw [pow_zero,Finset.mem_one] at hg
      exact ⟨0,le_rfl,_,Finset.one_mem_pow b,by simp [hg]⟩
    | succ j ih =>
      rw [pow_succ'] at hg
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨k,hk,u,hu,rfl⟩ := ih (by omega) y hy
      rcases Finset.mem_insert.mp hx with rfl|e
      · exact ⟨k+1,Nat.succ_le_succ hk,u,Finset.pow_subset_pow_right b
          (Nat.mul_le_mul_left _ (Nat.le_succ _)) hu,by rw [pow_succ',mul_assoc]⟩
      refine ⟨k,by omega,(a^k)⁻¹*x*a^k*u,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_comm,pow_add]
        exact Finset.mem_mul.mpr ⟨_,h n k (by omega) x e,u,hu,rfl⟩
      · group
  intro g hg
  obtain ⟨k,hk,u,hu,rfl⟩ := aux n le_rfl g hg
  rw [pow_succ (n+1)]
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hk)),_,Finset.pow_subset_pow_right b
      (Nat.mul_le_mul_left _ (Nat.le_succ n)) hu,rfl⟩

theorem increase (a : G) (V B : Finset G) (b : 1 ∈ B) (d : ℕ)
    (h : ∀ n k : ℕ, k ≤ n → ∀ x ∈ V, (a^k)⁻¹*x*a^k ∈ B^((n+1)^d))
    (p : Poly B) : Poly (insert a V) := by
  obtain ⟨c,e,q⟩ := p
  refine ⟨c*2^e,(d+1)*e+1,fun n => ?_⟩
  apply (Finset.card_le_card (split a V B b d h n)).trans
  apply Finset.card_mul_le.trans
  apply (Nat.mul_le_mul Finset.card_image_le (q _)).trans
  rw [Finset.card_range,pow_succ (n+1) ((d+1)*e),pow_mul,mul_comm (n+1) _,← mul_assoc (c*2^e)]
  apply Nat.mul_le_mul_right
  rw [mul_assoc c,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have : 0 < (n+1)^(d+1) := pow_pos (Nat.succ_pos _) _;omega) _)

theorem layer (d : ℕ) (U : Finset G)
    (h : ∀ x ∈ U, x ∈ upperCentralSeries G d) : Poly U := by
  induction d generalizing U with
  | zero =>
    have s : U ⊆ (1 : Finset G) := fun x hx => Finset.mem_one.mpr
      (Subgroup.mem_bot.mp (h _ hx))
    refine ⟨1,0,fun n => (Finset.card_le_card (Finset.pow_subset_pow_left s
      (n := n))).trans ?_⟩
    simp
  | succ d ih =>
    have aux (V : Finset G) (v : ∀ x ∈ V, x ∈ upperCentralSeries G (d+1))
        (E : Finset G) (e : ∀ x ∈ E, x ∈ upperCentralSeries G d) : Poly (V ∪ E) := by
      induction V using Finset.induction_on generalizing E with
      | empty => simpa using ih E e
      | @insert a V _ t =>
        have u : ∀ x ∈ V ∪ E, x ∈ upperCentralSeries G (d+1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with z|z
          · exact v x (Finset.mem_insert_of_mem z)
          exact upperCentralSeries_mono G (Nat.le_succ _) (e _ z)
        obtain ⟨D,b,r,w⟩ := expand a u
        have p := t (fun x hx => v x (Finset.mem_insert_of_mem hx)) (E ∪ D)
          (fun x hx => (Finset.mem_union.mp hx).elim (e x) (r x))
        rw [Finset.insert_union]
        rw [← Finset.union_assoc] at p
        exact increase a _ _ (Finset.mem_union_right _ b) _ w p
    simpa using aux U h ∅ (by simp)

theorem nilpotent [Group.IsNilpotent G] (U : Finset G) : Poly U := by
  obtain ⟨d,e⟩ := Group.IsNilpotent.nilpotent G
  exact layer d U (by simp [e])

end Growth
end FiniteSeries
