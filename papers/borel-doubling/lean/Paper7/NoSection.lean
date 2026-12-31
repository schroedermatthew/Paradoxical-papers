import Paper7.ShortRadius
import Paper7.UnitRay
import Paper7.OrderLimits

/-!
# Paper 7, §§10.3, 13.3. Two consequences of the radius obstruction

Use the original outgoing arrows to build the parent forest on rooted types.
The four-step traversal of this forest admits finite-list approximations,
but no Borel set can hit every original orbit and hit each traversal orbit
at most once. Likewise no invariant Borel family of physical unit rays exists.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.Auto Paper7.Pairing Paper7.Ranks
namespace Paper7.TreeGame
variable {n : ℕ}

namespace UnitRay

theorem no_family (hn : 2 ≤ n) : ¬ Nonempty (Family n) := by
  let : NeZero n := ⟨by omega⟩
  intro h
  obtain ⟨_,hf⟩ := iff_radius_one.mp h
  exact no_short_compression hn (by decide) (.inl (by decide)) hf

theorem no_physical_rays (hn : 2 ≤ n) :
    ¬ ∃ r : Family n, ∀ x : X n, ∃ t : (D n).Tree, forget t = x ∧ Realizes r t := by
  intro h
  exact no_family hn (iff_radius_one.mpr (physical_iff.mpr h))

end UnitRay

/-- Rank the original arrows by the last visits to their input slots. -/
theorem out_forest (n : ℕ) :
    ∃ (a : X n → Palette n) (r : X n → ℕ), Regular a ∧ BorelChoice r ∧
      (∀ x, a x ∈ (star x).out) ∧ ∀ x, r x < r (parent (moves (generator (n := n))) a x) := by
  have link : ∀ (x : X n) c, c ∈ range (outList x) ↔ c ∈ range (incList (generator c • x)) := by
    intro x c
    unfold outList incList
    rw [range_sorted,range_sorted,generator_turn]
    exact linked x c
  let l := rule generator outList incList link
  have hl : IsLocallyConstant l := local_rule _ _ _ _
    (locally_sorted _ _ (local_star.comp Star.out))
    (locally_sorted _ _ (local_star.comp Star.inc))
  let d := fun (x : X n) (j : Fin (n+1)) => ((l (x,j)).1,(l (x,j)).2.succ)
  have hd : IsLocallyConstant d := local_table _ fun j =>
    (hl.comp_continuous (continuous_id.prodMk (continuous_const (y := j)))).comp
      fun p => (p.1,p.2.succ)
  let L : Launch (moves (generator (n := n)) (X := X n)) (Fin (n+1)) :=
    { d := d, start := 0, fresh := fun _ _ => Fin.succ_ne_zero _
      inj := by
        intro p q e
        apply (rank_bijection generator outList incList link).1
        exact Prod.ext (congrArg (Prod.fst (β := Fin (n+1))) e)
          (Fin.succ_injective n (congrArg Prod.snd e)) }
  have hg : ∀ i, Continuous (moves (generator (n := n)) i (X := X n)).symm :=
    fun i => continuous_const_smul (generator i)⁻¹
  refine ⟨L.arrow,L.rank,Stable.regular ⟨L.guess,L.guess_local hg hd,L.stabilizes⟩,
    L.rank_borel (fun i => (hg i).measurable)
      (fun y => ((hd.isClopen_fiber y).1.measurableSet)),?_,L.strictly_increases⟩
  intro x
  have he : range (outList x) = ↑(star x).out := range_sorted _ _ _
  exact show L.arrow x ∈ (↑(star x).out : Set (Palette n)) from
    he ▸ (show L.arrow x ∈ range (outList x) from ⟨L.best x,rfl⟩)

/-- A section of traversal orbits that hits every original orbit yields
a compression by the empty word or a single original generator. -/
theorem no_section_of_link (hn : 2 ≤ n) (F : X n ≃ᵐ X n)
    (f : X n → X n) (hf : Measurable f) (one : ∀ x, ∃ c, turn c x = f x)
    (r : X n → ℕ) (hr : ∀ x, r x < r (f x)) (link : ∀ x, Meet F x (f x)) :
    ¬ ∃ D : Set (X n), MeasurableSet D ∧ (∀ x, ∃ g : Γ n, g • x ∈ D) ∧
      ∀ x ∈ D, ∀ y ∈ D, Meet F x y → x = y := by
  let : NeZero n := ⟨by omega⟩
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  rintro ⟨D,hd,hit,uniq⟩
  obtain ⟨u,mu,iu,stay,_,om⟩ := Ordering.Markers.from_section F f hf r hr link D hd uniq hit
  apply no_short_compression (r := 1) hn (by decide) (.inl (by decide)) (f := u)
  refine ⟨mu,iu,om,fun x => ?_⟩
  rcases stay x with e | e
  · exact ⟨[],by simp,by simp [e]⟩
  obtain ⟨c,eq⟩ := one x
  exact ⟨[c],by simp,by simp [e,eq]⟩

/-- §10.3, including the same automorphism in the approximation and
the nonexistence assertion. Its orbits are the actual forest components. -/
theorem no_section (hn : 2 ≤ n) :
    ∃ (a : X n → Palette n) (F : X n ≃ᵐ X n),
      (∀ x, a x ∈ (star x).out) ∧ Regular a ∧
      (∀ x y, Meet F x y ↔ (Meet.graph (parent (moves (generator (n := n))) a)).Reachable x y) ∧
      FourStep (generator (n := n)) F ∧ Ordering.Markers.Approximated F ∧
      ¬ ∃ D : Set (X n), MeasurableSet D ∧ (∀ x, ∃ g : Γ n, g • x ∈ D) ∧
        ∀ x ∈ D, ∀ y ∈ D, Meet F x y → x = y := by
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨a,r,ha,_,out,hr⟩ := out_forest n
  let D : Ranked (Palette n) (X n) := ⟨moves (generator (n := n)),a,r,hr⟩
  have hg : ∀ i, Continuous (D.g i) := fun i => continuous_const_smul (generator i)
  have hb : ∀ i, Continuous (D.g i).symm := fun i => continuous_const_smul (generator i)⁻¹
  let F : X n ≃ᵐ X n :=
    { toEquiv := D.tree.automorphism
      measurable_toFun := D.measurable_next hg hb ha
      measurable_invFun := D.measurable_previous hg hb ha }
  have hF : Traversal (moves (generator (n := n))) F :=
    ⟨⟨D.tree.word,D.regular_word hg hb ha,D.tree.word_length,D.tree.read_word⟩,
      ⟨D.tree.rev.word,D.regular_inverse_word hg hb ha,
        D.tree.rev.word_length,D.tree.rev.read_word⟩,D.tree.infinite_orbit⟩
  have four := hF.toFourStep
  refine ⟨a,F,out,ha,D.tree.one_orbit,four,
    Ordering.Markers.approximated F (fun x _ h => four.no_period x h),
    no_section_of_link hn F D.f ?_ (fun x => ⟨a x,(generator_turn _ _).symm⟩) r hr
      D.tree.parent_meet⟩
  intro U hU
  have e : D.f ⁻¹' U = ⋃ i : Palette n, {x | a x = i} ∩ (D.g i ⁻¹' U) := by
    ext x
    simp [D,Ranked.f,parent]
  rw [e]
  exact MeasurableSet.iUnion fun i => (ha.1 i).inter ((hg i).measurable hU)

end Paper7.TreeGame

