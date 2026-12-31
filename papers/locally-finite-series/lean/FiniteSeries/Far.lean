import FiniteSeries.Model

/-! # §6.1. The far rows generate a finite elementary abelian group -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement

theorem finite_two {P : Type} [Group P] {S : Set P}
    (f : S.Finite) (self : ∀ a ∈ S, a*a = 1)
    (comm : ∀ a ∈ S, ∀ b ∈ S, a*b = b*a) :
    (↑(Subgroup.closure S) : Set P).Finite := by
  induction S,f using Set.Finite.induction_on with
  | empty => simp
  | @insert a S _ _ ih =>
    have h := self _ (Set.mem_insert a S)
    let H := Subgroup.closure S
    have c (x) (hx : x ∈ H) : a*x = x*a := by
      induction hx using Subgroup.closure_induction with
      | mem x e => exact comm a (Set.mem_insert ..) x (Set.mem_insert_of_mem _ e)
      | one => simp
      | mul x y _ _ b d => rw [← mul_assoc,b,mul_assoc,d,mul_assoc]
      | inv x _ b => exact (show Commute a x from b).inv_right
    have b : (↑H : Set P).Finite :=
      ih (fun x hx => self _ (Set.mem_insert_of_mem _ hx)) (fun x hx y hy =>
        comm _ (Set.mem_insert_of_mem _ hx) _ (Set.mem_insert_of_mem _ hy))
    have l (x) (hx : x ∈ Subgroup.closure (insert a S)) : x ∈ H ∨ a*x ∈ H := by
      induction hx using Subgroup.closure_induction with
      | mem x e =>
        rcases e with rfl|e
        · exact .inr (by rw [h];exact H.one_mem)
        exact .inl (Subgroup.subset_closure e)
      | one => exact .inl H.one_mem
      | mul x y _ _ i j =>
        rcases i with i|i <;> rcases j with j|j
        · exact .inl (H.mul_mem i j)
        · exact .inr (by rw [← mul_assoc,c x i,mul_assoc];exact H.mul_mem i j)
        · exact .inr (by rw [← mul_assoc];exact H.mul_mem i j)
        · have s := H.mul_mem i j
          rw [← mul_assoc,← c _ i,← mul_assoc,h,one_mul] at s
          exact .inl s
      | inv x _ i =>
        rcases i with i|i
        · exact .inl (H.inv_mem i)
        have s := H.inv_mem i
        have e : a⁻¹ = a := (inv_eq_of_mul_eq_one_right h)
        have t := c _ s
        rw [mul_inv_rev,e] at t s
        rw [mul_assoc,h,mul_one,← mul_assoc] at t
        have z := congrArg (· * a) t
        simp only [mul_assoc,h,mul_one] at z
        exact .inr (z.symm ▸ s)
    apply (b.union (b.image (a*·))).subset
    intro x hx
    exact (l x hx).imp_right fun t => ⟨_,t,by change a*(a*x) = x;rw [← mul_assoc,h,one_mul]⟩

abbrev Tail (n : ℕ) := ∀ d : {d : ℕ // 2*n < d}, ℤ → Row d.val

def tail (n : ℕ) : Base →* Tail n where
  toFun x := fun d => x.1 d.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem far (n : ℕ) : (↑((window n).map (tail n)) : Set (Tail n)).Finite := by
  rw [window,MonoidHom.map_closure]
  apply finite_two ((gen_finite n).image _)
  · rintro _ ⟨x,hx,rfl⟩
    rw [gen_mem] at hx
    funext d j
    rcases hx with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,g,rfl⟩ <;>
      simp [tail,A,B,light] <;> split <;> simp
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [gen_mem] at hx hy
  funext d j
  have e := d.property
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,g,rfl⟩ <;>
    rcases hy with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩|⟨k,hk,q,rfl⟩ <;>
    simp only [rangeI,Finset.mem_Icc] at hi hk <;>
    simp [tail,A,B,light] <;> split <;> split <;> simp <;> omega

end FiniteSeries.Model
