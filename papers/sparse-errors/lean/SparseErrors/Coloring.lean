import SparseErrors.Rank

/-! # §2. Greedy Borel coloring with the degree bound -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Priority
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem coloring (S : Finset G) (one : 1 ∈ S) (sym : ∀ g ∈ S, g⁻¹ ∈ S) :
    ∃ u : X → ℕ, Measurable u ∧ (∀ x, u x < S.card) ∧
      ∀ x, ∀ g ∈ S, g • x ≠ x → u (g • x) ≠ u x := by
  obtain ⟨r,mr,indep⟩ := independent (X := X) S
  let T := S.erase 1
  let Y := {f : X → ℕ // Measurable f}
  have step (n : ℕ) (f : Y) : ∃ w : Y,
      (∀ x, r x ≠ n → w.val x = f.val x) ∧
      ∀ x, r x = n → w.val x < S.card ∧ ∀ g ∈ T, w.val x ≠ f.val (g • x) := by
    let ok (i : ℕ) (x : X) := i < S.card ∧ ∀ g : ↥T, i ≠ f.val (g.val • x)
    have b (i) : Measurable (ok i) :=
      (show Measurable (fun _ : X => i < S.card) from measurable_const).and
        (Measurable.forall fun g : ↥T => (measurable_const.eq
          (f.prop.comp (measurable_const_smul g.val))).not)
    have ex (x) : ∃ i, ok i x := by
      let L := T.image fun g => f.val (g • x)
      have size : L.card < S.card := Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem one)
      obtain ⟨i,hi,no⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show L.card < (Finset.range S.card).card by simpa using size)
      exact ⟨i,Finset.mem_range.mp hi,fun g e =>
        no (Finset.mem_image.mpr ⟨_,g.prop,e.symm⟩)⟩
    obtain ⟨w,m,h⟩ := first (fun i _ => i) (fun _ => measurable_const) ok b ex
    refine ⟨⟨fun x => if r x = n then w x else f.val x,
      Measurable.ite (mr.eq measurable_const).setOf m f.prop⟩,
      fun _ ne => ite_eq_right ne,fun x e => ?_⟩
    obtain ⟨i,hi,eq⟩ := h x
    change (if r x = n then w x else f.val x) < _ ∧ _
    simp only [e,ite_true,eq]
    exact ⟨hi.1,fun g hg => hi.2 ⟨g,hg⟩⟩
  choose next hn using step
  let f : ℕ → Y := Nat.rec ⟨fun _ => 0,measurable_const⟩ next
  let u (x : X) := (f (r x+1)).val x
  have stay (x : X) (n : ℕ) (e : r x < n) : (f n).val x = u x := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases en : r x = n
      · unfold u
        rw [en]
      exact ((hn n (f n)).1 x en).trans (ih (by omega))
  have avoid (x) (g : G) (hg : g ∈ S) (lt : r (g • x) < r x) : u x ≠ u (g • x) := by
    have ne : g ≠ 1 := by
      intro e
      simp [e] at lt
    rw [← stay _ _ lt]
    exact ((hn (r x) (f (r x))).2 x rfl).2 g (Finset.mem_erase.mpr ⟨ne,hg⟩)
  have mu : Measurable u := by
    obtain ⟨v,mv,hv⟩ := first (fun n x => (f (n+1)).val x) (fun n => (f (n+1)).prop)
      (fun n x => n = r x) (fun _ => measurable_const.eq mr) (fun x => ⟨r x,rfl⟩)
    have e : v = u := by
      funext x
      obtain ⟨n,rfl,h⟩ := hv x
      exact h
    exact e ▸ mv
  refine ⟨u,mu,fun x => ((hn (r x) (f (r x))).2 x rfl).1,?_⟩
  intro x g hg ne
  rcases (indep x g hg ne).lt_or_gt with lt|lt
  · exact (avoid x _ hg lt).symm
  have h := avoid (g • x) _ (sym _ hg)
  simpa using h (by simpa)

end Priority
end SparseErrors
