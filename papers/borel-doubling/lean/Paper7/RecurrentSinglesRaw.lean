import Paper7.RecurrentSinglesSum

/-! # Paper 7, §7.3. Singleton tests with one reserved incidence -/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

theorem raw_singles_of_cost (hn : 2 ≤ n) (bound : G.SingleCost) (t : ℤ)
    (_ht : -((P.R+1 : ℕ) : ℤ) ≤ t) : (G.levels hn).RawSingles k (P.R+1) t := by
  let L := G.levels hn
  constructor
  · intro I O hi ho dis _ _ g
    obtain ⟨m,_,h⟩ := G.raw_sum hn bound t I O hi ho dis g 0
    exact ⟨m,by simpa using h⟩
  · intro i I O hi ho dis di do' g
    have ni : i ∉ I := Finset.disjoint_singleton_left.mp di
    have size : (insert i I).card = n := by rw [Finset.card_insert_of_notMem ni]; omega
    have sep : Disjoint (insert i I) O :=
      Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_singleton_left.mp do',dis⟩
    obtain ⟨m,_,h⟩ := G.raw_sum hn bound t (insert i I) O size ho sep g 0
    refine ⟨m,?_⟩
    rw [Finset.sum_insert ni] at h
    simp only [reduceCtorEq,ite_false,Threshold.Levels.V] at h ⊢
    omega
  · intro i I O hi ho dis di do' g
    have no : i ∉ O := Finset.disjoint_singleton_left.mp do'
    have size : (insert i O).card = n+1 := by rw [Finset.card_insert_of_notMem no,ho]
    have sep : Disjoint I (insert i O) :=
      Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_singleton_left.mp di,dis⟩
    obtain ⟨m,_,h⟩ := G.raw_sum hn bound t I (insert i O) hi size sep g 0
    refine ⟨m,?_⟩
    rw [Finset.sum_insert no] at h
    simp only [reduceCtorEq,ite_false]
    omega
  · intro j i I O hi ho dis _ _ g
    let u := Function.update g j i
    obtain ⟨m,hm,h⟩ := G.raw_sum hn bound t I O hi ho dis u (j+1)
    have hj : j ∈ Finset.range m := Finset.mem_range.mpr hm
    have e (l) : (L.upper l t (u l)).w =
        (if some j = some l then 0 else (L.upper l t (g l)).w) +
        (if l = j then (L.upper j t i).w else 0) := by
      by_cases eq : l = j
      · subst l; simp [u]
      · simp [u,eq,Ne.symm eq]
    have total : (∑ l ∈ Finset.range m, (L.upper l t (u l)).w) =
        (∑ l ∈ Finset.range m, if some j = some l then 0 else (L.upper l t (g l)).w) +
        (L.upper j t i).w := by
      simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',hj,ite_true]
    refine ⟨m,?_⟩
    rw [total] at h
    change (∑ a ∈ I, L.V t a) - (∑ b ∈ O, (L.base (t-1) b).w) + (-(L.upper j t i).w) -
        (∑ l ∈ Finset.range m, if some j = some l then 0 else (L.upper l t (g l)).w) ≤ _
    dsimp only [L] at h ⊢
    omega

end Paper7.Recurrent.Game.Values
