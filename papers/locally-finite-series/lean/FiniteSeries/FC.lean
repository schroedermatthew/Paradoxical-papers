import FiniteSeries.Blocks

/-! # §1. FC factors satisfy the slow-growth condition -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

variable {P Q : Type} [Group P] [Group Q] {π : G →* Q}
    {ρ : G →* P} {M N : Subgroup G} {A : Finset P}

theorem products [M.Normal] (a : Block M ρ A) (st : Stable M ρ A) (W : Finset G) :
    ∃ B : Finset P, Block M ρ B ∧ B.card ≤ A.card^W.card ∧
      ∀ w ∈ W, ∀ x ∈ A, ρ w*x*(ρ w)⁻¹ ∈ B := by
  induction W using Finset.induction_on with
  | empty =>
    have b : Block M ρ {1} := by
      constructor
      · simp
      · simp +contextual
      · simp +contextual
      · simp only [Finset.mem_singleton]
        rintro _ rfl
        exact ⟨1,M.one_mem,map_one _⟩
    exact ⟨_,b,by simp,by simp⟩
  | @insert w W h ih =>
    obtain ⟨B,b,k,l⟩ := ih
    obtain ⟨c,d⟩ := conj_block a st w
    refine ⟨_,product c d b,?_,?_⟩
    · rw [Finset.card_insert_of_notMem h,pow_succ']
      exact Finset.card_mul_le.trans (Nat.mul_le_mul Finset.card_image_le k)
    intro g hg x hx
    rcases Finset.mem_insert.mp hg with rfl|e
    · exact Finset.mem_mul.mpr ⟨_,Finset.mem_image.mpr ⟨_,hx,rfl⟩,_,b.one,mul_one _⟩
    exact Finset.mem_mul.mpr ⟨_,c.one,_,l g e x hx,one_mul _⟩

theorem represent (E : Subgroup G) (B : Finset P)
    (h : ∀ x ∈ E, ρ x ∈ B) : ∃ Y : Finset G, Reps E ρ.ker Y ∧ Y.card ≤ B.card := by
  have e (q : P) : ∃ x ∈ E, (∃ y ∈ E, ρ y = q) → ρ x = q := by
    by_cases b : ∃ y ∈ E, ρ y = q
    · obtain ⟨y,hy,rfl⟩ := b
      exact ⟨y,hy,fun _ => rfl⟩
    exact ⟨1,E.one_mem,fun u => (b u).elim⟩
  choose f hf eq using e
  refine ⟨B.image f,⟨?_,?_⟩,Finset.card_image_le⟩
  · intro x hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
    exact hf _
  intro g hg
  exact ⟨_,Finset.mem_image_of_mem f (h _ hg),by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq _ ⟨g,hg,rfl⟩,mul_inv_cancel]⟩

theorem order_bound [M.Normal] (a : Block M ρ A) (st : Stable M ρ A)
    (U : Finset G) (u : ∀ g ∈ U, ρ g ∈ A) (S : Alphabet G) (i : ℕ) :
    ∃ Y : Finset G, Reps (Gen U S i) ρ.ker Y ∧ Y.card ≤ A.card^(S.T.card^i) := by
  obtain ⟨B,b,k,h⟩ := products a st (S.T^i)
  have f (x) (hx : x ∈ Gen U S i) : ρ x ∈ B := by
    induction hx using Subgroup.closure_induction with
    | mem g e =>
      obtain ⟨w,hw,v,hv,rfl⟩ := e
      rw [map_mul,map_mul,map_inv]
      exact h _ hw _ (u _ hv)
    | one => rw [map_one];exact b.one
    | mul x y _ _ r s => rw [map_mul];exact b.mul r s
    | inv x _ r => rw [map_inv];exact b.inv r
  obtain ⟨Y,v,l⟩ := represent _ B f
  exact ⟨_,v,l.trans (k.trans (Nat.pow_le_pow_right
    (Finset.card_pos.mpr ⟨_,a.one⟩) Finset.card_pow_le))⟩

theorem small (a s p m : ℕ) : ∃ n ≥ m, a^(s^(p*n)) ≤ tower 1 n := by
  let t := a+s+p+m+100
  let z := tower 1 (t+1)
  let n := t+5
  have g : 100 ≤ t := by unfold t;omega
  have l : n ≤ z := by
    have h := base_le 1 t
    have u := quadratic (v := tower 1 t) (by omega)
    unfold n z
    rw [tower]
    nlinarith
  have s' : s ≤ z := by unfold n t at l;omega
  have p' : p ≤ z := by unfold n t at l;omega
  have a' : a ≤ z := by unfold n t at l;omega
  have big : 100 ≤ z := by unfold n at l;omega
  have w := absorb big (t := z) le_rfl (y := z) le_rfl (k := z) le_rfl
    (z*(z+1)*z+1) le_rfl
  have q : a+s*(p*n) ≤ 2^(2^z) := by
    apply le_trans _ w
    have big2 := Nat.mul_le_mul (Nat.mul_le_mul s' p') l
    rw [mul_assoc] at big2
    have z' : z ≤ z*z := Nat.le_mul_of_pos_right _ (by omega)
    have e : a+s*(p*n) ≤ z*(z+1)*z+1 := by nlinarith
    exact e.trans (by nlinarith)
  refine ⟨n,by unfold n t;omega,?_⟩
  have b : a*(s^(p*n)) ≤ 2^(a+s*(p*n)) := by
    rw [pow_add,pow_mul 2]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  apply (Nat.pow_le_pow_left (show a ≤ 2^a from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul]
  change 2^(a*s^(p*n)) ≤ 2^2^2^2^z
  exact Nat.pow_le_pow_right (by decide) (b.trans (Nat.pow_le_pow_right (by decide) q))

theorem fc_slow [N.Normal] [M.Normal] (loc : LocallyFinite π)
    (sub : M ≤ π.ker) (fc : FC N M) : Slow N M := by
  intro U u S p m
  obtain ⟨A,a,st,v⟩ := closure_block loc sub fc U u
  obtain ⟨n,h,k⟩ := small A.card S.T.card p m
  obtain ⟨Y,y,b⟩ := order_bound a st U v S (p*n)
  rw [QuotientGroup.ker_mk'] at y
  exact ⟨n,h,Y,y,b.trans k⟩

end Paint
end FiniteSeries
