import Paper8.GrowthDefs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! §10.3. A doubling relation obstructs every polynomial kernel bound.
Positive powers of the two elements still suffice. This avoids a
separate finite-index rewriting theorem. -/

open Finset
open scoped Classical Pointwise
namespace Paper8.Dyadic
variable {G Q : Type} [Group G] [Group Q]

theorem exponential (C b : ℕ) : ∃ n : ℕ, 0 < n ∧ C * n^b < 2^n := by
  let k := C + b + 1
  have bound : C + 2*k*b < 2^(2*k) := by
    have a := Nat.two_mul_sq_add_one_le_two_pow_two_mul k
    unfold k at *
    nlinarith
  refine ⟨2^(2*k),by positivity,?_⟩
  calc
    C * (2^(2*k))^b ≤ 2^C * (2^(2*k))^b :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le
    _ = (2:ℕ)^(C + 2*k*b) := by rw [pow_add,← pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) bound

theorem commute_pows {a v : G} {d : ℕ} (h : a*v = v^d*a) (m : ℕ) :
    a * v^m = v^(d*m) * a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,h,← mul_assoc,← pow_add,Nat.mul_succ]

theorem scale_power {a v : G} (h : a*v = v^2*a) (n m : ℕ) :
    a^n * v^m = (v^m)^(2^n : ℕ) * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,← pow_mul (a := v),commute_pows h,
      pow_succ',← pow_mul (a := v),mul_assoc,mul_left_comm 2 m]

theorem binary_words (a v : G) {d : ℕ} (hd : 2 ≤ d) (h : a*v = v^d*a)
    (hv : ¬IsOfFinOrder v) (n : ℕ) : 2^n ≤ (wordBall {a,v*a} n).card := by
  let S : Finset G := {a,v*a}
  have aux (k : ℕ) : ∃ F : Finset G, F ⊆ wordBall S k ∧ F.card = 2^k ∧
      ∀ x ∈ F, ∃ i : ℕ, x = v^i * a^k := by
    induction k with
    | zero =>
      refine ⟨{1},singleton_subset_iff.mpr (wordBall.one _ _),by simp,?_⟩
      intro x hx
      exact ⟨0,by simp [mem_singleton.mp hx]⟩
    | succ k ih =>
      obtain ⟨F,sub,card,repr⟩ := ih
      let U := F.image (a * ·)
      let W := F.image (v*a * ·)
      have sep : Disjoint U W := by
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        obtain ⟨c,hc,e⟩ := mem_image.mp hy
        obtain ⟨i,rfl⟩ := repr b hb
        obtain ⟨j,rfl⟩ := repr c hc
        have he : v^(1+d*j) * (a * a^k) = v^(d*i) * (a * a^k) := by
          rw [pow_add,pow_one,← mul_assoc (v^(d*i)),← commute_pows h,mul_assoc v,
            ← mul_assoc (v^(d*j)),← commute_pows h]
          simpa only [mul_assoc] using e
        have eq := injective_pow_iff_not_isOfFinOrder.mpr hv (mul_right_cancel he)
        rcases le_or_gt i j with lo|hi
        · have := Nat.mul_le_mul_left d lo
          omega
        · have := Nat.mul_le_mul_left d hi
          rw [Nat.mul_succ] at this
          omega
      refine ⟨U ∪ W,?_,?_,?_⟩
      · rw [Nat.add_comm]
        intro x hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact wordBall.mul (wordBall.generator (mem_insert_self _ _)) (sub hb)
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact wordBall.mul (wordBall.generator (by simp [S])) (sub hb)
      · rw [card_union_of_disjoint sep,show U.card = F.card from
            card_image_of_injective _ (mul_right_injective _),
          show W.card = F.card from card_image_of_injective _ (mul_right_injective _),card,
          pow_succ,Nat.mul_two]
      · intro x hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          obtain ⟨i,rfl⟩ := repr b hb
          exact ⟨d*i,by rw [← mul_assoc,commute_pows h,mul_assoc,pow_succ' a]⟩
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          obtain ⟨i,rfl⟩ := repr b hb
          exact ⟨1+d*i,by rw [mul_assoc v,← mul_assoc a,commute_pows h,mul_assoc,
            pow_add,pow_one,pow_succ' a,mul_assoc]⟩
  obtain ⟨F,hs,hc,_⟩ := aux n
  exact hc ▸ card_le_card hs

theorem no_polynomial {π : G →* Q} {b : ℕ → ℕ} (h : PolyKernel π b)
    {a v : G} {d : ℕ} (hd : 2 ≤ d) (rel : a*v = v^d*a) (hv : ¬IsOfFinOrder v)
    (ha : π a = 1) (he : π v = 1) : False := by
  let S : Finset G := {a,v*a}
  obtain ⟨C,hC⟩ := h S.card S le_rfl (by simp [S,ha,he])
  obtain ⟨n,hn,lt⟩ := exponential C (b S.card)
  exact lt.not_ge ((binary_words a v hd rel hv n).trans (hC n hn))

end Paper8.Dyadic
