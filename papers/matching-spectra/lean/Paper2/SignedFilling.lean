import Mathlib.Topology.Perfect
import Paper2.Filling

/-!
# Rational filling charges of prescribed total

At every step correct a requested value by a multiple of the difference
of two point masses. The points agree on all previously fixed clopens, so
the correction leaves their charges undisturbed. Each clopen eventually
has a fixed value.
-/

noncomputable section

open Classical TopologicalSpace Filter
namespace Paper2.Filling

variable {X J : Type*} [TopologicalSpace X]

/-- Find a proper subclopen and two points separated by that subclopen
but indistinguishable on the current finite list of tests. -/
private theorem fresh_pair [PerfectSpace X] [TotallySeparatedSpace X]
    (S : Finset (Clopens X)) {U : Set X} (hu : IsClopen U) (hne : U.Nonempty) :
    ∃ D : Clopens X, (D : Set X) ⊂ U ∧
      ∃ x y : X, x ∈ D ∧ y ∉ D ∧ ∀ V ∈ S, (x ∈ V ↔ y ∈ V) := by
  obtain ⟨y, hy⟩ := hne
  let T (V : S) := if y ∈ V.val then (V.val : Set X) else (V.val : Set X)ᶜ
  have ht (V : S) : IsOpen (T V) := by
    unfold T
    split
    · exact V.val.isClopen.2
    · exact V.val.isClopen.compl.2
  have hmem (z : X) (V : S) : z ∈ T V ↔ (z ∈ V.val ↔ y ∈ V.val) := by
    by_cases h : y ∈ V.val <;> simp [T, h]
  have hm : y ∈ ⋂ V, T V := Set.mem_iInter.mpr fun V => (hmem y V).mpr Iff.rfl
  obtain ⟨x, ⟨hx, hxU⟩, hxy⟩ := accPt_iff_nhds.mp (hu.2.preperfect y hy) _
    ((isOpen_iInter_of_finite ht).mem_nhds hm)
  obtain ⟨B, hb, hxb, hyb⟩ := exists_isClopen_of_totally_separated hxy
  refine ⟨⟨U ∩ B, hu.inter hb⟩, ⟨Set.inter_subset_left, fun h => hyb (h hy).2⟩,
    x, y, ⟨hxU, hxb⟩, fun h => hyb h.2, ?_⟩
  intro V hV
  exact (hmem x ⟨V, hV⟩).mp (Set.mem_iInter.mp hx _)

private def atom (x : X) (U : Set X) : ℚ := if x ∈ U then 1 else 0

private theorem atom_charge (x : X) : ClopenCharge (atom x) := by
  intro U A _ _
  by_cases hu : x ∈ U <;> by_cases ha : x ∈ A <;> simp [atom, hu, ha]

/-- Each stage fixes the value of the test sets and of the clopens used
to realize earlier requests. -/
private structure Trial (X J : Type*) [TopologicalSpace X] where
  μ : J → Set X → ℚ
  charge : ∀ i, ClopenCharge (μ i)
  fixed : Finset (Clopens X)

private def firstTrial (x : X) (total : J → ℚ) : Trial X J where
  μ i U := total i * atom x U
  charge i U A hu ha := by rw [← mul_add, atom_charge x U A hu ha]
  fixed := {⊤}

/-- Satisfy one request and add the witnessing subclopen and the next
test to the set of fixed clopens. -/
private theorem advance [PerfectSpace X] [TotallySeparatedSpace X]
    (s : Trial X J) (C : Clopens X) {U : Set X} (hu : IsClopen U)
    (hne : U.Nonempty) (w : J → ℚ) :
    ∃ t : Trial X J, s.fixed ⊆ t.fixed ∧ C ∈ t.fixed ∧
      (∀ V ∈ s.fixed, ∀ i, t.μ i V = s.μ i V) ∧
      ∃ D ∈ t.fixed, (D : Set X).Nonempty ∧ (D : Set X) ⊂ U ∧ ∀ i, t.μ i D = w i := by
  obtain ⟨D, hsub, x, y, hx, hy, hxy⟩ := fresh_pair s.fixed hu hne
  let ν (i : J) (V : Set X) := s.μ i V + (w i - s.μ i D) * (atom x V - atom y V)
  have hc (i) : ClopenCharge (ν i) := by
    intro A B ha hb
    unfold ν
    rw [add_add_add_comm, s.charge i A B ha hb, ← mul_add, sub_add_sub_comm,
      atom_charge x A B ha hb, atom_charge y A B ha hb]
  refine ⟨⟨ν, hc, insert C (insert D s.fixed)⟩, ?_, Finset.mem_insert_self _ _, ?_,
    D, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ⟨x, hx⟩, hsub, ?_⟩
  · intro V hV
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hV)
  · intro V hV i
    change ν i V = _
    have h : atom x V = atom y V := by simp [atom, hxy V hV]
    simp [ν, h]
  · intro i
    change ν i D = _
    simp [ν, atom, hx, hy]

/-- Filling with prescribed total on any Cantor space. No sign condition
is imposed on the total or on the requested vectors. -/
theorem exists_filling (X : Type*) [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] [PerfectSpace X]
    {J : Type*} [Finite J] (total : J → ℚ) :
    ∃ μ : J → Set X → ℚ, (∀ i, ClopenCharge (μ i)) ∧
      (∀ i, μ i Set.univ = total i) ∧ Fills μ := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let H := {U : Clopens X // (U : Set X).Nonempty}
  have : Nonempty H := ⟨⟨⊤, Set.univ_nonempty⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Clopens X)
  obtain ⟨r, hr⟩ := exists_surjective_nat (H × (J → ℚ))
  choose next hsub htest hsame hreq using fun (s : Trial X J) n =>
    advance s (e n) (r n).1.val.isClopen (r n).1.property (r n).2
  let x : X := Classical.choice inferInstance
  let s : ℕ → Trial X J := Nat.rec (firstTrial x total) fun n t => next t n
  have stay {V : Clopens X} {n : ℕ} (hV : V ∈ (s n).fixed) (m : ℕ) (hm : n ≤ m) :
      V ∈ (s m).fixed ∧ ∀ i, (s m).μ i V = (s n).μ i V := by
    induction hm with
    | refl => exact ⟨hV, fun _ => rfl⟩
    | @step m _ ih =>
      exact ⟨hsub (s m) m ih.1, fun i => (hsame (s m) m _ ih.1 i).trans (ih.2 i)⟩
  have fixed (V : Clopens X) : ∃ n, V ∈ (s n).fixed := by
    obtain ⟨n, rfl⟩ := he V
    exact ⟨n + 1, htest (s n) n⟩
  let μ (i : J) (U : Set X) := if hu : IsClopen U then
    (s (fixed ⟨U, hu⟩).choose).μ i U else 0
  have eq {V : Clopens X} {n : ℕ} (hV : V ∈ (s n).fixed) (i : J) :
      μ i V = (s n).μ i V := by
    rw [show μ i V = (s (fixed V).choose).μ i V from dite_eq_left V.isClopen]
    exact ((stay (fixed V).choose_spec _ (le_max_left _ n)).2 i).symm.trans
      ((stay hV _ (le_max_right _ n)).2 i)
  have lim (U : Set X) (hu : IsClopen U) :
      ∀ᶠ n in atTop, ∀ i, μ i U = (s n).μ i U := by
    obtain ⟨n, hn⟩ := fixed ⟨U, hu⟩
    exact eventually_atTop.mpr ⟨n, fun m hm => eq (stay hn m hm).1⟩
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro i U A hu ha
    obtain ⟨n, h₁, h₂, h₃⟩ :=
      ((lim U hu).and ((lim _ (hu.inter ha)).and (lim _ (hu.diff ha)))).exists
    rw [h₁ i, h₂ i, h₃ i]
    exact (s n).charge i U A hu ha
  · intro i
    have ht : (⊤ : Clopens X) ∈ (s 0).fixed := Finset.mem_singleton_self _
    exact (eq (n := 0) (V := ⊤) ht i).trans (by change total i * atom x Set.univ = _; simp [atom])
  · intro U hu hne w
    obtain ⟨n, hn⟩ := hr (⟨⟨U, hu⟩, hne⟩, w)
    have h := hreq (s n) n
    rw [hn] at h
    obtain ⟨D, hd, hne', hsub', hw⟩ := h
    have hd' : D ∈ (s (n+1)).fixed := hd
    exact ⟨D, D.isClopen, hne', hsub', fun i => (eq (n := n+1) (V := D) hd' i).trans (hw i)⟩

end Paper2.Filling

