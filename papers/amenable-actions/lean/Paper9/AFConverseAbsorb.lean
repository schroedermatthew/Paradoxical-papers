import Paper9.AbsorbSplit

/-! The converse in §4 uses the AF conclusion of absorption, before
the final application of the single-homeomorphism realization. -/

namespace Paper9
section Pullback
variable {X : Type} [TopologicalSpace X] {E R : X → X → Prop}

/-- Pulling a tower relation back transports its local transversals
and conjugates the homeomorphisms giving the moves. -/
lemma AFTower.pull (t : AFTower R) (H : X ≃ₜ X) :
    AFTower fun x y => R (H x) (H y) := by
  refine ⟨⟨fun _ => t.equiv.refl _,fun h => t.equiv.symm h,
    fun h k => t.equiv.trans h k⟩,?_,?_,?_⟩
  · exact t.closed.preimage ((H.continuous.comp continuous_fst).prodMk
      (H.continuous.comp continuous_snd))
  · intro x y h
    obtain ⟨f,e,m⟩ := t.moves _ _ h
    refine ⟨H.trans (f.trans H.symm),?_,?_⟩
    · rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,H.symm_apply_apply]
    · intro z
      change R (H z) (H (H.symm (f (H z))))
      rw [H.apply_symm_apply]
      exact m _
  · intro x
    obtain ⟨U,u,xu,s⟩ := t.separated (H x)
    exact ⟨H ⁻¹' U,u.preimage H.continuous,xu,fun a ha b hb h =>
      H.injective (s _ ha _ hb h)⟩

lemma IsAF.pull (h : IsAF R) (H : X ≃ₜ X) (e : ∀ x y, E x y ↔ R (H x) (H y)) :
    IsAF E := by
  obtain ⟨A,t,i,u⟩ := h
  exact ⟨fun n x y => A n (H x) (H y),fun n => (t n).pull H,
    fun n x y => i n _ _,fun x y => (e x y).trans (u _ _)⟩
end Pullback

namespace Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]
    {R E : X → X → Prop} {K : Set X}

/-- Proposition 14 with the intermediate AF conclusion retained.
The sparse extension gives a conjugacy onto the first split relation. -/
theorem absorption_af
    (hr : MinimalAF R) (he : Equivalence E) (sub : ∀ ⦃x y⦄, R x y → E x y)
    (hc : IsClosed K) (ht : Thin R K) (supp : Supported E R K)
    (emb : EmbedsE0 (fun u v : K => E u v)) : IsAF E := by
  obtain ⟨T,hT⟩ := lemma12 hr hc ht
  have st : Supported E T K := by
    intro x y h n
    by_cases e : R x y
    · exact hT.supported e n
    · rw [← hT.sat_eq]
      exact supp h e
  have tk : Thin T K := fun μ hp hi => ht μ hp ((hT.measures μ hp).mp hi)
  obtain ⟨q,cq,iq,rq,mq,tq⟩ := lemma13 hT.af hc tk
  obtain ⟨d,td⟩ := make_copies emb cq iq rq mq tq
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨S,hS⟩ := lemma12 hT.af (isCompact_range d.cont).isClosed td
  have te : ∀ ⦃x y⦄, T x y → E x y := fun _ _ h => sub (hT.sub h)
  obtain ⟨H,ss,map,onK⟩ := d.extend theorem15 hT.af hc hT.sparse te st hS
  have e := transfer he hT.af.eqv (fun _ _ h => te (hS.sub h)) hS.sub
    (join_support st hS.supported) hS.supported ss map onK
  exact hT.af.af.pull H e

end Absorb
end Paper9
