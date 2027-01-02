import Weiss.Vary.PatchCost
import FOne.Patch

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (SymmMoves Adj Vec trigger levy Skew Cell)

namespace Weiss.Vary
open FOne (FinObs border)
open FOne.Patch (obs_pi obs_map obs_pair obs_bin obs_app obs_pre obs_const obs_ite obs_prop
  obs_choose obs_hood_sum measurable_border mem_hood adj_rev cut_of_adj interior)
open FOne.Patch (point Labels Update exists_labels)
open FOne.Patch.Labels (coeff obs_coeff coeff_skew)
universe u v

/-! # Borel patching with chart-dependent exterior data

The same labels and update fields as in `FOne.Patch` suffice. The modified
validity test depends on the entire finite chart observed at each point.
-/

section Fiber
variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {m L : ℕ} (t : Labels F z)

theorem patch_cell (hs : SymmMoves S) {P : ℝ} (hd : (S.card : ℝ) ≤ Real.exp P) (A : X → Chart m L)
    (U : X → Vec L) (a : X → X → Vec L) (w : X) :
    Cell P (t.neighbors S w) (fun i => exterior S z P A U a (point w i))
      (fun i => border S z (point w i)) := by
  refine ⟨t.neighbor_refl S w, fun _ _ => t.neighbor_symm hs, ?_,
    fun i => exterior_nonneg S z P A U a (point w i), fun _ h => exterior_inside P A U a h⟩
  intro i
  apply le_trans _ hd
  apply Nat.cast_le.mpr
  rw [← card_image_of_injOn (t.neighbor_inj S w i)]
  exact (card_le_card (t.image_subset hs w i)).trans
    ((card_le_card (filter_subset _ _)).trans card_image_le)

/-- For the inputs the relabeled cost is exact on selected indices and a
lower bound on isolated spare indices. -/
theorem old_cost (hs : SymmMoves S) (n : ℕ) (P : ℝ) (A : X → Chart m L)
    (U R : X → Vec L) (a : X → X → Vec L) (w : X) (i : ↥F) :
    let C := cost n P (t.neighbors S w) (fun j => exterior S z P A U a (point w j))
      (fun j => A (point w j)) (fun j => U (point w j)) (fun j => R (point w j)) (coeff S a w) i
    C ≤ total n P S A U R a (point w i) ∧
      (t.active w i → C = total n P S A U R a (point w i)) := by
  dsimp only
  have h := cost_image n P (t.neighbors S w) (point w) (exterior S z P A U a) A U R a
    (fun j => U (point w j)) (fun j => R (point w j)) (coeff S a w) i
    (t.neighbor_inj S w i) rfl rfl (fun _ _ => rfl)
    (fun _ hj => cut_of_adj a (t.neighbor_adj hs hj))
  rw [h, total_split n P S z]
  exact ⟨cost_mono n P _ _ _ _ _ _ (t.image_subset hs w i),
    fun hi => cost_congr n P _ _ _ _ _ _ (t.image_eq hs hi)⟩

end Fiber

section Local
variable {I : Type u} {W : Type v} [MeasurableSpace W] {m L : ℕ}

/-- All conditions on an update depend on finite local data. -/
structure Works (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ)
    (N : I → Finset I) (E : I → Vec L) (bd : I → Prop) (A : I → Chart m L)
    (U R : I → Vec L) (a : I → I → Vec L) (o : Update I L) : Prop where
  skew : Skew o.a
  box : ∀ i k, 0 ≤ o.u i k ∧ o.u i k ≤ Real.pi
  fixed : ∀ i, bd i → o.u i = U i
  bound : ∀ i, cost n P N E A o.u o.r o.a i ≤
    max (cost n P N E A U R a i) (trigger P m) - s * levy b (bd i) + s / 4

theorem obs_works (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ)
    {N : W → I → Finset I} {E : W → I → Vec L} {bd : W → I → Prop} {A : W → I → Chart m L}
    {U R : W → I → Vec L} {a : W → I → I → Vec L}
    (hN : FinObs N) (hE : FinObs E) (hbd : FinObs bd) (hA : FinObs A)
    (hU : FinObs U) (hR : FinObs R) (ha : FinObs a) :
    FinObs (fun w => Works n P b s (N w) (E w) (bd w) (A w) (U w) (R w) (a w)) := by
  have h₁ := obs_map (Works (m := m) (L := L) n P b s) hN
  have h₂ := obs_app (obs_app (obs_app h₁ hE) hbd) hA
  exact obs_app (obs_app (obs_app h₂ hU) hR) ha

end Local

section Centers
variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {n m L b : ℕ} {P s : ℝ}
    (t : Labels F z)

/-- Specialize the finite problem to the indices at center `w`. -/
abbrev valid (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ) (S : Finset G)
    (A : X → Chart m L) (U R : X → Vec L) (a : X → X → Vec L) (w : X) :
    Update ↥F L → Prop :=
  Works n P b s (t.neighbors S w) (fun i => exterior S z P A U a (point w i))
    (fun i => border S z (point w i)) (fun i => A (point w i))
    (fun i => U (point w i)) (fun i => R (point w i)) (coeff S a w)

/-- Solve every observed finite problem, using one common choice of update
for any centers with identical data. The index type is in the universe of `G`. -/
theorem local_updates [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P) (hc : CellStep.{u} n m L P b)
    {A : X → Chart m L} (hA : FinObs A) (hz : Measurable z)
    {U R : X → Vec L} {a : X → X → Vec L} (hfield : FOne.Field S U R a)
    (hcost : ∀ x, total n P S A U R a x ≤ P * m) (hpos : 0 < s)
    (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P)) :
    ∃ o : X → Update ↥F L, FinObs o ∧ ∀ w, valid t n P b s S A U R a w (o w) := by
  apply obs_choose
  · apply obs_works
    · exact t.obs_neighbors hm S
    · exact obs_pi fun i => obs_pre (obs_exterior hm hz P hA hfield) (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre (obs_prop (measurable_border hm S hz)) (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre hA (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre hfield.mu (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre hfield.mr (hm i.val⁻¹)
    · exact obs_coeff hm hfield.ma
  · intro w
    obtain ⟨u', r', a', hsk, hbox, hfix, hbound⟩ :=
      hc (t.neighbors S w) (fun i => exterior S z P A U a (point w i))
        (fun i => border S z (point w i)) (fun i => A (point w i))
        (fun i => U (point w i)) (fun i => R (point w i)) (coeff S a w)
        s (patch_cell t hs hd A U a w) (coeff_skew hs hfield.skew w)
        (fun i => hfield.box (point w i))
        (fun i => (old_cost t hs n P A U R a w i).1.trans (hcost _)) hpos hsize
    exact ⟨⟨u', r', a'⟩, hsk, hbox, hfix, hbound⟩

end Centers

section Fields
variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {n m L b : ℕ} {P s : ℝ}
    {A : X → Chart m L} {U R : X → Vec L} {a : X → X → Vec L}
    (t : Labels F z) {o : X → Update ↥F L}

theorem new_field [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hz : Measurable z)
    (hfield : FOne.Field S U R a) (ho : FinObs o)
    (hv : ∀ w, valid t n P b s S A U R a w (o w)) :
    FOne.Field S (t.newU o) (t.newR o) (t.newA a o) := by
  have hc := obs_pre ho hz
  constructor
  · intro x y k
    by_cases he : z x = z y
    · rw [Labels.newA, Labels.newA, if_pos he, if_pos he.symm, he]
      exact (hv (z y)).skew _ _ _
    · rw [Labels.newA, Labels.newA, if_neg he, if_neg (Ne.symm he)]
      exact hfield.skew _ _ _
  · intro x
    exact (hv (z x)).box (t.tag x)
  · unfold Labels.newU
    exact obs_app (obs_map Update.u hc) t.obs
  · unfold Labels.newR
    exact obs_app (obs_map Update.r hc) t.obs
  · intro g hg
    exact obs_ite (measurableSet_eq_fun hz (hz.comp (hm g)))
      (obs_app (obs_app (obs_map Update.a hc) t.obs) (obs_pre t.obs (hm g)))
      (hfield.ma g hg)

theorem fixed_border (hv : ∀ w, valid t n P b s S A U R a w (o w)) :
    ∀ x, border S z x → t.newU o x = U x := by
  intro x hx
  have h := (hv (z x)).fixed (t.tag x)
  rw [t.at_tag] at h
  exact h hx

/-- At an active index the new global cost is exactly the local output cost.
The exterior part here is still expressed in terms of the input field. -/
theorem new_cost (hs : SymmMoves S) (hv : ∀ w, valid t n P b s S A U R a w (o w))
    {w : X} {i : ↥F} (hi : t.active w i) :
    total n P S A (t.newU o) (t.newR o) (t.newA a o) (point w i) =
      cost n P (t.neighbors S w) (fun j => exterior S z P A U a (point w j))
        (fun j => A (point w j)) (o w).u (o w).r (o w).a i := by
  have hext : exterior S z P A (t.newU o) (t.newA a o) = exterior S z P A U a :=
    exterior_eq hs P A (fixed_border t hv) (fun _ _ h => if_neg h)
  rw [total_split n P S z, hext]
  symm
  have h := cost_image n P (t.neighbors S w) (point w) (exterior S z P A U a) A
    (t.newU o) (t.newR o) (t.newA a o) (o w).u (o w).r (o w).a i (t.neighbor_inj S w i)
    (t.newU_at o hi).symm (t.newR_at o hi).symm
    (fun _ hj => (t.newU_at o (t.neighbor_active hi hj)).symm)
    (fun _ hj => (t.newA_at a o hi (t.neighbor_active hi hj)).symm)
  exact h.trans (cost_congr n P _ _ _ _ _ _ (t.image_eq hs hi))

theorem estimate (hs : SymmMoves S) (hv : ∀ w, valid t n P b s S A U R a w (o w)) (x : X) :
    total n P S A (t.newU o) (t.newR o) (t.newA a o) x ≤
      max (total n P S A U R a x) (trigger P m) - s * levy b (border S z x) + s / 4 := by
  have hi := t.tag_active x
  have h := (hv (z x)).bound (t.tag x)
  rw [← new_cost t hs hv hi, (old_cost t hs n P A U R a (z x) (t.tag x)).2 hi,
    t.at_tag] at h
  exact h

end Fields

/-- Simultaneous cell updates for any measurable center map with finite displacements. -/
theorem patch {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {n m L b : ℕ} {P : ℝ}
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G) (hs : SymmMoves S)
    (hd : (S.card : ℝ) ≤ Real.exp P)
    (hc : CellStep.{u} n m L P b)
    (A : X → Chart m L) (hA : FinObs A)
    (z : X → X) (hz : Measurable z) (F : Finset G) (hf : ∀ x, Adj F x (z x))
    (U R : X → Vec L) (a : X → X → Vec L) (hfield : FOne.Field S U R a)
    (hcost : ∀ x, total n P S A U R a x ≤ P * m) (s : ℝ) (hpos : 0 < s)
    (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P)) :
    ∃ (U' R' : X → Vec L) (a' : X → X → Vec L), FOne.Field S U' R' a' ∧
      ∀ x, total n P S A U' R' a' x ≤
        max (total n P S A U R a x) (trigger P m) - s * levy b (border S z x) + s / 4 := by
  obtain ⟨t⟩ := exists_labels hm hz hf
  obtain ⟨o, ho, hv⟩ := local_updates t hm hs hd hc hA hz hfield hcost hpos hsize
  exact ⟨t.newU o, t.newR o, t.newA a o, new_field t hm hz hfield ho hv, estimate t hs hv⟩

end Weiss.Vary
