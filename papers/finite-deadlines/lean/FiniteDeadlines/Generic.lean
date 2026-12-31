import FiniteDeadlines.Place
import FiniteDeadlines.Attainment

/-! §3.2. The case of the asymptotic separation and dimension results
needed in Theorem B. Coarsen twice, choosing the second scale after the
first group diameter bound and before the two-color construction. -/
open Set Filter Topology MulAction
open scoped Classical
noncomputable section
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [Countable G] [PolishSpace X]
  [ContinuousConstSMul G X] [Nonempty X] {B : Balls G}

theorem generic_scale (free : Free G X) {d : ℕ} (dim : AsdimGroup B d) (r : ℕ) :
    ∃ S : Bounded B X, ∀ᶠ x in residual X,
      (cell S.H '' B.around r x).encard ≤ ↑(d+1) := by
  let L (w : ℕ) := r+w+1
  let k (w : ℕ) := L w + L w
  have pos (w) : 0 < k w := by unfold k L; omega
  obtain ⟨P,m,hP,cP⟩ := dim (k 0) (pos 0)
  let w := 0 + (L 0 + m + L 0) + 0
  obtain ⟨Q,t,hQ,cQ⟩ := dim (k w) (pos w)
  obtain ⟨s⟩ := Region.sequence B (max (k 0) (k w)) free
  obtain ⟨f,mf,hf,ff⟩ := s.origin 0
  obtain ⟨g,mg,hg,gg⟩ := s.origin 1
  have a0 := place (s.piece_test 0) free P hP cP (le_max_left _ _) f mf hf ff
  have a1 := place (s.piece_test 1) free Q hQ cQ (le_max_right _ _) g mg hg gg
  let A : Bounded B X := initial B
  obtain ⟨R,mR,_,diam,over⟩ := coarsen_at B A.H A.test 0 A.diam (B.K r) r
    (Finset.Subset.refl _) m a0
  obtain ⟨S,mS,sub,cost,good⟩ := coarsen_at B R mR w diam (B.K r) r
    (Finset.Subset.refl _) t a1
  refine ⟨⟨S,_,mS,cost⟩,?_⟩
  filter_upwards [s.cover] with x hx
  have eq : B.around r x = (fun g : G => g • x) '' (B.K r : Set G) := rfl
  rw [eq]
  rcases hx with h|h
  · refine le_trans (overlap_of_labels S _ (cell R) _ ?_ ?_) (over x h)
    · exact fun y hy => ⟨y,hy,rfl⟩
    exact fun _ _ z _ e => sub (e.symm.subset (R.refl z))
  exact good x h

/-- An invariant comeager Borel subspace with the ordinary dimension bound. -/
theorem generic_dimension (free : Free G X) {d : ℕ} (dim : AsdimGroup B d) :
    ∃ S : Set X, AsdimB B S d ∧ S ∈ residual X ∧ StableSet G S := by
  choose P hP using generic_scale free dim
  obtain ⟨S,m,come,inv,ok⟩ := invariant_core G (eventually_countable_forall.mpr hP)
  refine ⟨S,⟨m,fun r _ => ?_⟩,come,inv⟩
  let R := (P r).H
  refine ⟨R.comap Subtype.val,(P r).r,(P r).test.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)),fun _ _ e => (P r).diam e,fun x => ?_⟩
  refine le_trans (overlap_of_labels _ _ (fun y : S => cell R y.val) _ ?_ ?_)
    (ok x.val x.prop r)
  · exact fun y hy => ⟨y.val,hy,rfl⟩
  exact fun _ _ z _ e => e.symm.subset (R.refl z.val)

end FiniteDeadlines
