import OccasionalBounds.Reiter

/-! # §5. The strict mass cutoff and the finite-fiber pullback -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds
variable {G X : Type} [Group G] [MulAction G X]

/-- Distinct classes receive disjoint shares of a probability, also for a nonfree action. -/
theorem Sample.heavy (u : Sample G) (K : Setoid X) (x : X) (q : ℕ) (z : Fin (q+1) → X)
    (h : ∀ i, 1 / ((q : ℝ) + 1) < u.cell K x (z i)) :
    ∃ i j, i ≠ j ∧ K.r (z i) (z j) := by
  by_contra! sep
  have one (k : Fin (u.n+1)) :
      (∑ i, if K.r (z i) (u.move k • x) then u.w k else 0) ≤ u.w k := by
    by_cases e : ∃ i, K.r (z i) (u.move k • x)
    · obtain ⟨i,hi⟩ := e
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ ne
        exact ite_eq_right fun hj => sep j i ne (K.trans hj (K.symm hi))
      · simp
    · push Not at e
      simpa [e] using u.pos k
  have tot : (∑ i, u.cell K x (z i)) ≤ 1 := by
    unfold Sample.cell Sample.mass
    rw [Finset.sum_comm,← u.total]
    exact Finset.sum_le_sum fun k _ => one k
  have more : (∑ _i : Fin (q+1), 1 / ((q : ℝ)+1)) < 1 :=
    lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)) tot
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,one_div,mul_inv_cancel₀ (by positivity)] at more
  exact (lt_irrefl _) more

variable [MeasurableSpace X] [StandardBorelSpace X] {K : Setoid X}

/-- Pull back each finite level separately. The point map need not be injective. -/
theorem pullback_hyperfinite (hf : Hyperfinite K) (f : X → X) (mf : Measurable f)
    (finite : ∀ A : Set X, A.Finite → (f ⁻¹' A).Finite)
    (Y : X → Prop) (m : Measurable Y) :
    Hyperfinite (restrict (K.comap f) Y) := by
  obtain ⟨H,hH⟩ := hf
  let P (n : ℕ) : Part X := {
    toSetoid := restrict ((H.stage n).toSetoid.comap f) Y
    test := ((H.stage n).test.comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))).and
      ((measurable_fst.eq measurable_snd).or ((m.comp measurable_fst).and (m.comp measurable_snd)))
    fin := fun x => (finite _ ((H.stage n).fin (f x))).subset fun _ h => h.1 }
  refine ⟨⟨P,fun n x y e => ⟨H.step n _ _ e.1,e.2⟩⟩,fun x y => ?_⟩
  exact ⟨fun e => by
    obtain ⟨n,hn⟩ := (hH _ _).mp e.1
    exact ⟨n,hn,e.2⟩,fun ⟨n,e⟩ => ⟨(hH _ _).mpr ⟨n,e.1⟩,e.2⟩⟩

end OccasionalBounds
