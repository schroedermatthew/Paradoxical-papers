import Paper8.NilCollect

/-! §4.2. Move the collected letter to the right. Every remaining
letter is conjugated by a power at most the original word length. -/

open Finset Subgroup
open scoped Classical Pointwise commutatorElement
noncomputable section
namespace Paper8.Collect
variable {G : Type} [Group G] {d : ℕ} {Y B : Finset G}

lemma collect (a : G) (one : (1:G) ∈ B) {L : ℕ}
    (bound : ∀ y ∈ Y, ∀ j : ℕ, a^j * y * (a^j)⁻¹ ∈ B^((j+1)^L))
    (n : ℕ) :
    (insert a Y)^n ⊆ B^((n+1)^(L+1)) * ((range (n+1)).image (fun j => a^j)) := by
  intro x hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at hx
    subst x
    exact mem_mul.mpr ⟨1,one_mem_pow one,_,mem_image_of_mem _ (mem_range.mpr
      (Nat.zero_lt_succ 0)),by simp⟩
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_mul.mp hx
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp (ih hu)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases mem_insert.mp hy with eq|h
    · subst y
      refine mem_mul.mpr ⟨b,pow_subset_pow_right one (Nat.pow_le_pow_left
        (Nat.le_succ _) _) hb,_,mem_image_of_mem _ (mem_range.mpr (Nat.succ_lt_succ
        (mem_range.mp hj))),?_⟩
      rw [pow_succ,mul_assoc]
    refine mem_mul.mpr ⟨_,append one hb (bound _ h j) ?_,_,
      mem_image_of_mem _ (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _))),?_⟩
    · apply (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ le) L) _).trans
      rw [pow_succ,pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    · simp only [mul_assoc,inv_mul_cancel,mul_one]

lemma reduce (a : G) (h : Level (d+1) Y) :
    ∃ B : Finset G, Level d B ∧ B.card ≤ 1+d*Y.card ∧
      ∀ n : ℕ, ((insert a Y)^n).card ≤ ((Y ∪ B)^((n+1)^(d+2))).card * (n+1) := by
  obtain ⟨B,one,low,sz,repr⟩ := alphabet a d _ (tails a h)
  refine ⟨B,low,sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _),fun n => ?_⟩
  have bound := expand (Y := Y) (d := d) a one (fun y hy => repr _ (mem_image_of_mem _ hy))
  refine (card_le_card (collect a (mem_union_right _ one) bound n)).trans (card_mul_le.trans ?_)
  exact Nat.mul_le_mul_left _ (card_image_le.trans_eq (card_range _))

lemma increase (n c b : ℕ) (hn : 0 < n) :
    ((n+1)^c+1)^b * (n+1) ≤ (n+1)^((c+1)*b+1) := by
  rw [pow_succ,pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  rw [pow_succ,Nat.mul_succ,add_comm]
  have h : 0 < (n+1)^c*n := by positivity
  omega

end Paper8.Collect
