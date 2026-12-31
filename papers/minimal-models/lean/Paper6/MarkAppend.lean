import Paper6.MarkGreedy
import Paper6.MarkPattern
import Paper5.ShapeAppend

/-! # Appending the new shape and clopen base set, §§5.3 and 6.2 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n Δ : ℕ}

private theorem extend_all {P : ℕ → Prop} (old : ∀ i < n, P i) (add : P n) :
    ∀ i < n+1, P i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact old _ lt
  exact add

/-- The exact diameter and the new budgets. The argument allows an
additional lower bound on R after L has been fixed, as in §9.4. -/
theorem append_shape (hr : Geometry D J n) (hb : Budgets J Δ n)
    {A : Finset Γ} {L : Finset (Mark Γ)} (one : 1 ∈ A) (ok : ListOK J n A L)
    (lower : ℕ → ℕ) :
    ∃ K : ℕ → Shape Γ, (∀ i < n, K i = J i) ∧ Geometry D K (n+1) ∧
      Budgets K Δ (n+1) ∧ (K n).B = A ∧ (K n).inner = L ∧
      (K n).δ = (1/2 : ℝ)^(n+3) ∧ lower (K n).L ≤ (K n).R ∧
      ∃ x ∈ A, ∃ y ∈ A, D.d x y = (K n).diam := by
  let δ := (1/2 : ℝ)^(n+3)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha⟩ := exists_nat_ge ((Δ : ℝ) * A.card / δ)
  obtain ⟨⟨x,y⟩,mem,hm⟩ := (A ×ˢ A).exists_max_image (fun p => D.d p.1 p.2)
    ⟨(1,1),mem_product.mpr ⟨one,one⟩⟩
  let d := D.d x y
  let l := max (max 3 (2*a)) ((range n).sup fun i => (J i).L)
  let r := max (lower l) (l + d + Q J n + a + d)
  let s : Shape Γ := ⟨A,L,d,a,0,l,r,r + (l+d) + Q J n + d + a,δ⟩
  let K := Function.update J n s
  have e (i) (hi : i < n) : K i = J i := Function.update_of_ne hi.ne _ _
  have en : K n = s := Function.update_self _ _ _
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  refine ⟨K,e,?_,?_,by rw [en],by rw [en],by rw [en],by rw [en]; exact le_max_left _ _,
    x,hx,y,hy,by rw [en]⟩
  · constructor
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hr.one i hi
      rw [en]
      exact one
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact (hr.inner i hi).transfer e hi.le
      rw [en]
      exact ok.transfer e le_rfl
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hr.gap i hi
      rw [en]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hr.diam i hi
      rw [en]
      exact fun u hu v hv => hm (u,v) (mem_product.mpr ⟨hu,hv⟩)
    · intro i j hij hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [e i (hij.trans_lt lt),e j lt]
        exact hr.mono i j hij lt
      rcases hij.eq_or_lt with rfl|lt
      · exact le_rfl
      rw [e i lt,en]
      exact (le_sup (f := fun t => (J t).L) (mem_range.mpr lt)).trans (le_max_right _ _)
    · apply extend_all
      · intro i hi
        rw [e i hi,Q_eq e hi.le]
        exact hr.radius i hi
      rw [en,Q_eq e le_rfl]
      exact le_max_right _ _
  · constructor
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hb.pos i hi
      rw [en]
      exact pos
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hb.bound i hi
      rw [en]
      exact (div_le_iff₀' pos).mp ha
    · apply extend_all
      · intro i hi
        rw [e i hi]
        exact hb.spread i hi
      rw [en]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · apply extend_all
      · intro i hi
        rw [width,e i hi,Q_eq e hi.le]
        exact hb.size i hi
      rw [width,en,Q_eq e le_rfl]
      rfl

theorem Separated.transfer {M : ℕ → Set Γ} (e : ∀ i < n, K i = J i) {m : ℕ}
    (le : m ≤ n) (h : Separated D J M m) : Separated D K M m := by
  intro i j hij hj g hg u hu ne
  have lt := hj.trans_le le
  simp only [hole,e i (hij.trans_lt lt),e j lt]
  exact h _ _ hij hj _ hg _ hu ne

variable [MulAction Γ B]

theorem ListCovers.transfer (e : ∀ i < n, K i = J i) (f : ∀ i < n, F i = E i)
    {m : ℕ} (le : m ≤ n) {A : Finset Γ} {L : Finset (Mark Γ)} {b : B}
    (h : ListCovers D J (sites Γ E b) m A L) :
    ListCovers D K (sites Γ F b) m A L := by
  intro i hi v
  have lt := hi.trans_le le
  simp only [sites,e i lt,f i lt]
  exact h i hi v

/-- Earlier lists are unchanged. Both the coverage test and its
admissibility constraints use strictly earlier scales. -/
theorem ListData.extend (h : ListData D J E n) (hr : Geometry D J n)
    (e : ∀ i < n, K i = J i) (f : ∀ i < n, F i = E i)
    (ok : ListOK J n (K n).B (K n).inner)
    (cov : ∀ b ∈ F n, ListCovers D J (sites Γ E b) n (K n).B (K n).inner)
    (child : ∀ b ∈ F n, ∀ v i, (v,i) ∈ (K n).inner → v ∈ sites Γ E b i)
    {M : ℕ → Set Γ} (sep : Separated D J M n)
    (wit : ∀ v i, (v,i) ∈ (K n).inner → v ∈ M i) :
    ListData D K F (n+1) := by
  constructor
  · apply extend_all
    · intro j hj b
      rw [f j hj,e j hj]
      exact fun hb => (h.cov j hj b hb).transfer e f hj.le
    exact fun b hb => (cov b hb).transfer e f le_rfl
  · apply extend_all
    · intro j hj b
      rw [f j hj,e j hj]
      intro hb v i hi
      unfold sites
      rw [f i (((hr.inner j hj v i hi).1).trans hj)]
      exact h.child j hj b hb v i hi
    intro b hb v i hi
    unfold sites
    rw [f i (ok _ _ hi).1]
    exact child b hb v i hi
  · apply extend_all
    · intro j hj
      obtain ⟨M',hs,hw⟩ := h.witness j hj
      rw [e j hj]
      exact ⟨_,hs.transfer e hj.le,hw⟩
    exact ⟨_,sep.transfer e le_rfl,wit⟩

end Paper6
