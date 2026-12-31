import Paper9.AbsorbCode

/-! §6.3. Continuous parametrizations on a compact space with the
same fibers induce a homeomorphism of their images. This deals in
particular with continuity at the point where all rows accumulate. -/

open Set Topology OnePoint Filter
namespace Paper9.Absorb
variable {X W : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace W] [CompactSpace W]

lemma range_homeo {a b : W → X} (ca : Continuous a) (cb : Continuous b)
    (ker : ∀ x y, a x = a y ↔ b x = b y) :
    ∃ h : range a ≃ₜ range b, ∀ w, h ⟨a w,mem_range_self w⟩ = ⟨b w,mem_range_self w⟩ := by
  let f := rangeFactorization a
  let g := rangeFactorization b
  have cf : Continuous f := ca.subtype_mk _
  have cg : Continuous g := cb.subtype_mk _
  have sf : Function.Surjective f := rangeFactorization_surjective
  have sg : Function.Surjective g := rangeFactorization_surjective
  choose s hs using (show Function.Surjective f from sf)
  let h : range a → range b := g ∘ s
  have he (w) : h (f w) = g w :=
    Subtype.ext ((ker _ _).mp (congrArg Subtype.val (hs (f w))))
  have cont : Continuous h := by
    apply (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr
    rwa [show h ∘ f = g from funext he]
  have inj : Function.Injective h := by
    intro x y e
    have ee : f (s x) = f (s y) := Subtype.ext ((ker _ _).mpr (congrArg Subtype.val e))
    rwa [hs,hs] at ee
  have sur : Function.Surjective h := by
    intro y
    obtain ⟨w,rfl⟩ := sg y
    exact ⟨f w,he w⟩
  let : CompactSpace (range a) := isCompact_iff_compactSpace.mp (isCompact_range ca)
  let e := Equiv.ofBijective h ⟨inj,sur⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) cont,he⟩

lemma continuous_next : Continuous (OnePoint.map Nat.succ) := by
  apply (OnePoint.continuous_iff_from_nat _).mpr
  have ht := (OnePoint.continuous_iff_from_nat (id : Row → Row)).mp continuous_id
  exact ht.comp (tendsto_add_atTop_nat 1)

lemma next_inj : Function.Injective (OnePoint.map Nat.succ) := by
  intro a b h
  cases a using OnePoint.rec <;> cases b using OnePoint.rec <;> simp_all

lemma next_ne_zero (a : Row) : a.map Nat.succ ≠ OnePoint.some 0 := by
  cases a using OnePoint.rec <;> simp

end Paper9.Absorb
