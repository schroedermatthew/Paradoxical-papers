import Paper9.OrbitGCapture

/-! Separate bad classes and reserve a prescribed fraction of
every good class. One clopen set works for every measure. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
open Absorb Tower Embed
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
  [TotallyDisconnectedSpace X] [Nonempty X] {R : X → X → Prop} {A B C : Set X}

variable [MulAction G X]

structure Pool (R : X → X → Prop) (C A B : Set X) (n : ℕ) : Prop where
  ca : IsClopen A
  cb : IsClopen B
  dis : Disjoint A B
  sat : ∀ {x y}, R x y → (x ∈ A ↔ y ∈ A)
  bad : ∀ x, (fiber R x ∩ A).ncard ≤ 2*n*(fiber R x ∩ C).ncard
  rich : ∀ x, (fiber R x ∩ Aᶜ).ncard ≤ 2*(2*n)*(fiber R x ∩ B).ncard
  quota : ∀ x, 2*n*(fiber R x ∩ B).ncard ≤ (fiber R x).ncard
  good : ∀ x ∉ A, 2*n*(fiber R x ∩ C).ncard ≤ (fiber R x).ncard

theorem pool (t : AFTower R) (hc : IsClopen C) {n : ℕ} (hn : 0 < n)
    {I : Finset G} (h : ∀ x ∉ C, Clear R I (2*n) x) :
    ∃ A B, Pool R C A B n := by
  let r := 2*n
  have pos : 1 < r := by unfold r; omega
  let A := {x | (fiber R x).ncard < r*(fiber R x ∩ C).ncard}
  have ca : IsClopen A := by
    apply clopen_of_lc
    have sz : LC fun x => (fiber R x).ncard := by
      simpa only [inter_univ] using mass_lc t isClopen_univ
    intro x
    filter_upwards [sz x,mass_lc t hc x] with y hy e
    simp only [A,mem_ofPred_eq,hy,e]
  have sa {x y : X} (e : R x y) : x ∈ A ↔ y ∈ A := by
    simp only [A,mem_ofPred_eq,fiber_same t e]
  have good (x) (hx : x ∉ A) : r*(fiber R x ∩ C).ncard ≤ (fiber R x).ncard :=
    le_of_not_gt hx
  obtain ⟨V,v,q⟩ := quota t r
  let B := V \ A
  have room (x) (hx : x ∉ A) : r ≤ (fiber R x).ncard := by
    by_cases sub : fiber R x ⊆ C
    · have le := good x hx
      rw [inter_eq_left.mpr sub] at le
      exact ((lt_mul_of_one_lt_left (positive t x) pos).not_ge le).elim
    obtain ⟨z,hz,no⟩ := Set.not_subset.mp sub
    rw [fiber_same t (show R x z from hz)]
    exact (h z no).2
  refine ⟨A,B,ca,v.diff ca,disjoint_left.mpr (fun _ a b => b.2 a),
    fun e => sa e,?_,?_,?_,good⟩
  · intro x
    by_cases hx : x ∈ A
    · exact (ncard_le_ncard inter_subset_left (fin t x)).trans
        (show (fiber R x).ncard < r*(fiber R x ∩ C).ncard from hx).le
    · have e : fiber R x ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ a => hx ((sa a.1).mpr a.2)
      rw [e,ncard_empty]; exact Nat.zero_le _
  · intro x
    by_cases hx : x ∈ A
    · have e : fiber R x ∩ Aᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun _ a => a.2 ((sa a.1).mp hx)
      rw [e,ncard_empty]; exact Nat.zero_le _
    · have e : fiber R x ∩ B = fiber R x ∩ V := Set.ext fun _ =>
        ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun k => hx ((sa a.1).mpr k)⟩⟩
      rw [e,q]
      apply (ncard_le_ncard inter_subset_left (fin t x)).trans
      let m := (fiber R x).ncard
      change m ≤ 2*r*(m/r)
      have one : 1 ≤ m/r := (Nat.le_div_iff_mul_le (show 0 < r by omega)).mpr
        (by rw [one_mul]; exact room x hx)
      have l := Nat.mul_le_mul_left r one
      have a := Nat.mod_add_div m r
      have b := Nat.mod_lt m (show 0 < r by omega)
      rw [Nat.mul_one] at l
      rw [Nat.mul_assoc,two_mul]
      omega
  · intro x
    have sub : fiber R x ∩ B ⊆ fiber R x ∩ V := fun _ a => ⟨a.1,a.2.1⟩
    have le := ncard_le_ncard sub ((fin t x).inter_of_left _)
    rw [q] at le
    exact (Nat.mul_le_mul_left r le).trans (Nat.mul_div_le _ _)

end Paper9.OrbitG
