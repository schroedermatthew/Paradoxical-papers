import Paper6.Projections
import Paper5.ColorLimit

/-! # Detecting equations on finitely many rows (§§2.1, 8)
Compactness of the space of pairs gives a uniform finite set of rows.
Induction on the subgroup of differences takes unions of these finite sets. -/

namespace Paper6.Diagram
open Set Function Paper5
variable {Y : Type} [TopologicalSpace Y] {X : Rows → Type}
  [∀ I, TopologicalSpace (X I)] (P : Diagram Y X) {J : Rows}
  [CompactSpace Y] [∀ I, T2Space (X I)]

/-- §2.1 on the projected arrays. Each continuous integer function factors through
some finite set of rows. All the common coordinates are retained. -/
theorem finite_function (f : C(X J, ℤ)) :
    ∃ F : Finset ℕ+, ↑F ⊆ J ∧ ∃ t : C(X F, ℤ), ∀ y, t (P.q F y) = f (P.q J y) := by
  classical
  let S := {F : Finset ℕ+ // (F : Rows) ⊆ J}
  let _ : Nonempty S := ⟨⟨∅, by simp⟩⟩
  let u := f.comp (P.q J)
  let U (F : S) : Set (Y × Y) :=
    {p | P.q F.val p.1 ≠ P.q F.val p.2} ∪ {p | u p.1 = u p.2}
  have op : ∀ F, IsOpen (U F) := by
    intro F
    apply IsOpen.union
    · exact (isClosed_eq ((P.q F.val).continuous.comp continuous_fst)
        ((P.q F.val).continuous.comp continuous_snd)).isOpen_compl
    · exact (isOpen_discrete {p : ℤ × ℤ | p.1 = p.2}).preimage
        ((u.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd))
  have cov : univ ⊆ ⋃ F, U F := by
    rintro ⟨y,z⟩ -
    by_contra hn
    have h : ∀ F : S, P.q F.val y = P.q F.val z ∧ u y ≠ u z := by
      intro F
      exact ⟨Classical.byContradiction fun e => hn (mem_iUnion.mpr ⟨F, Or.inl e⟩),
        fun e => hn (mem_iUnion.mpr ⟨F, Or.inr e⟩)⟩
    obtain ⟨e,d⟩ := h ⟨∅,by simp⟩
    apply d
    apply congrArg f
    apply (P.ker _ _ _).mpr
    refine ⟨P.smaller (empty_subset _) e, fun k hk => ?_⟩
    exact P.smaller (I := (↑({k} : Finset ℕ+) : Rows)) (by simp) (h ⟨{k}, by simpa⟩).1
  have dir : Directed (· ⊆ ·) U := by
    intro F G
    refine ⟨⟨F.val ∪ G.val, by rw [Finset.coe_union]; exact union_subset F.property G.property⟩,
      ?_, ?_⟩
    · exact fun _ h => h.imp_left (mt (P.smaller (by simp)))
    · exact fun _ h => h.imp_left (mt (P.smaller (by simp)))
  obtain ⟨F,hF⟩ := isCompact_univ.elim_directed_cover U op cov dir
  have fac : FactorsThrough u (P.q F.val) := by
    intro y z e
    exact (hF (mem_univ (y,z))).resolve_left (not_not.mpr e)
  refine ⟨F.val,F.property,(P.quotient F.val).lift u fac,fun y => ?_⟩
  exact DFunLike.congr_fun ((P.quotient F.val).lift_comp u fac) y

variable {Γ : Type} [Group Γ] [MulAction Γ Y] [∀ I, MulAction Γ (X I)]
  [∀ I, ContinuousConstSMul Γ (X I)]
  (he : ∀ K (g : Γ) y, P.q K (g • y) = g • P.q K y)

include he in
theorem finite_difference {f : C(X J, ℤ)} (hf : f ∈ differences Γ (X J)) :
    ∃ F : Finset ℕ+, ↑F ⊆ J ∧ ∃ t ∈ differences Γ (X F), ∀ y, t (P.q F y) = f (P.q J y) := by
  classical
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨g, u, rfl⟩ := hf
    obtain ⟨F,hF,t,ht⟩ := P.finite_function u
    refine ⟨F,hF,_,sub_pull_mem g t,fun y => ?_⟩
    simp only [sub_apply, pull_apply, ← he, ht]
  | zero => exact ⟨∅, by simp, 0, (differences _ _).zero_mem, fun _ => rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨F,hF,t,ht,et⟩ := ha
    obtain ⟨G,hG,u,hu,eu⟩ := hb
    have l : (F : Rows) ⊆ ↑(F ∪ G : Finset ℕ+) := by simp
    have r : (G : Rows) ⊆ ↑(F ∪ G : Finset ℕ+) := by simp
    refine ⟨F ∪ G, by rw [Finset.coe_union]; exact union_subset hF hG, _,
      (differences Γ (X (F ∪ G : Finset ℕ+))).add_mem
        (differences_pullback _ (P.drop_equivariant he l) ht)
        (differences_pullback _ (P.drop_equivariant he r) hu), fun y => ?_⟩
    simp only [add_apply, ContinuousMap.comp_apply, drop_q, et, eu]
  | neg _ _ ha =>
    obtain ⟨F,hF,t,ht,et⟩ := ha
    exact ⟨F,hF,-t,(differences _ _).neg_mem ht, fun y => by simp only
      [neg_apply, et]⟩

include he in
/-- §8. Every constant equation descends to a finite set of retained rows. -/
theorem finite_equation (J : Rows) {z : ℤ} (hz : (period Γ (X J) : ℤ) ∣ z) :
    ∃ F : Finset ℕ+, ↑F ⊆ J ∧ (period Γ (X F) : ℤ) ∣ z := by
  obtain ⟨F,hF,t,ht,e⟩ := P.finite_difference he ((period_dvd_iff _ _ _).mp hz)
  refine ⟨F,hF,(period_dvd_iff _ _ _).mpr ?_⟩
  have eq : t = z • (1 : C(X F, ℤ)) := by
    ext x
    obtain ⟨y,rfl⟩ := P.onto _ x
    rw [e]
    simp
  exact eq ▸ ht

include he in
/-- §8. Finite tests and one equation per retained row determine every period. -/
theorem period_of_finite_tests
    (row : ∀ J : Rows, ∀ k ∈ J, period Γ (X J) ∣ k.val)
    (test : ∀ F : Finset ℕ+, rowGcd F ∣ period Γ (X F)) (J : Rows) :
    period Γ (X J) = rowGcd J := by
  refine Nat.dvd_antisymm (dvd_rowGcd.mpr (row J)) ?_
  obtain ⟨F,sub,e⟩ := P.finite_equation he J dvd_rfl
  exact (rowGcd_mono sub).trans ((test F).trans (Int.natCast_dvd_natCast.mp e))

end Paper6.Diagram
