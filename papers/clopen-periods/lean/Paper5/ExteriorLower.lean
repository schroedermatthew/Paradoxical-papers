import Paper5.ExteriorShared
import Paper5.ForestRelations

/-! # The period of a retained exterior stage -/

noncomputable section
namespace Paper5.Exterior.Family
open Classical Finset
open scoped Grove

variable {G : Type} [Group G] {k : ℕ} {d : Basis G k}
  (F : Family d (ColorSpace G))

/-- Lemma 7 for §13.4. The sole layer contributes the coefficient
at the identity times the remaining divergence there. -/
theorem descent : F.Descent := by
  intro m hm
  let c : C(ColorSpace G,ℤ) := m • 1
  have hc : (c.comp F.grove.stopProj).comp F.grove.includeWhole ∈
      differences G F.grove.Whole := by
    simpa only [c,ContinuousMap.smul_comp,ContinuousMap.one_comp] using hm
  obtain ⟨a,shift,_,linked,rel⟩ :=
    lemma7 F.grove (fun g x _ => ColorSpace.free g x) c hc
  refine ⟨a (site 1),fun x i hi => ?_,?_⟩
  · have edge : F.grove.edge x (site 1) (site (d.pos i)) := ⟨i,hi,(one_mul _).symm⟩
    have e := shift (d.pos i)⁻¹ x (site (d.pos i))
    change a (site ((d.pos i)⁻¹*d.pos i)) _ = _ at e
    rw [inv_mul_cancel] at e
    exact e.trans (linked x _ _ (.edge .self (.inl edge)))
  · have hr : F.grove.rank (site 1) = F.residual :=
      ContinuousMap.ext fun x => F.rank_eq x 1
    simpa only [Fintype.sum_unique,show (Grove.V.mk (1 : G) (default : Unit)) =
      site 1 from rfl,hr] using rel

theorem residual_class :
    F.residual - (k : ℤ) • 1 ∈ differences G (ColorSpace G) := by
  let f : G → C(ColorSpace G,ℤ) := fun s =>
    ⟨fun x => (F.data x).h 1 s,(continuous_apply s).comp ((continuous_apply 1).comp F.cont)⟩
  have diff : (k : ℤ) • 1 - F.residual ∈ differences G (ColorSpace G) := by
    let p : G → C(ColorSpace G,ℤ) := fun s =>
      ⟨fun x => max (f s x) 0,(f s).continuous.max continuous_const⟩
    have t : (k : ℤ) • 1 - F.residual = ∑ s ∈ d.S, (p s - pull s (p s)) := by
      ext x
      have skew (s) (hs : s ∈ d.S) : f s (s • x) = -f s⁻¹ x := by
        change (F.data (s • x)).h 1 s = -(F.data x).h 1 s⁻¹
        rw [F.flow]
        simpa using ((F.data x).valid 1 s⁻¹ (d.symm _ hs)).2
      have eq : ∑ s ∈ d.S, p s (s • x) = ∑ s ∈ d.S, max (-f s x) 0 := by
        refine sum_nbij' Inv.inv Inv.inv d.symm d.symm
          (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
        intro s hs
        exact congrArg (fun t : ℤ => max t 0) (skew s hs)
      simp only [zsmul_eq_mul,mul_one,sum_apply,sub_apply,pull_apply,sum_sub_distrib,eq]
      change (k : ℤ) - ((k : ℤ) - ∑ s ∈ d.S, f s x) = _
      rw [sub_sub_cancel,← sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      change f s x = max (f s x) 0 - max (-f s x) 0
      omega
    rw [t]
    exact AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _
  simpa using (differences G (ColorSpace G)).neg_mem diff

variable [Countable G] [Infinite G]

theorem lower :
    k ∣ period G F.Omega := by
  have m := ((period_dvd_iff G F.Omega _).mp dvd_rfl)
  obtain ⟨a,edge,eq⟩ := F.descent _ m
  apply Int.natCast_dvd_natCast.mp
  exact Shared.divisible d.first_inj (F.common_choices a edge)
    (F.cl 1).isClosed.isOpen_compl F.residual F.off F.residual_class _ eq

theorem stage {A : Reduction.Stage d.S k 1} (h : F.accepted A) :
    (A : Set (Reduction.Space d.S k 1)).Nonempty ∧ k ∣ period G (A × ColorSpace G) := by
  have : Nonempty (ColorSpace G) := (ColorSpace.universal G).1
  exact ⟨⟨_,F.member h (Classical.arbitrary F.Omega)⟩,
    F.lower.trans (period_dvd_of_map (F.toStage h) (F.toStage_eqv h))⟩

end Paper5.Exterior.Family
