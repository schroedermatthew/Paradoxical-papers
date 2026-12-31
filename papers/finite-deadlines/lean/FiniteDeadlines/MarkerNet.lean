import FiniteDeadlines.Region

/-! # §3.3. A maximal separated Borel set from a countable base -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
   [MeasurableSpace X] [BorelSpace X] [Countable G] [PolishSpace X]
   [ContinuousConstSMul G X] [Nonempty X]

theorem markers (free : Free G X) (S : Finset G) (one : (1:G) ∈ S)
    (inv : ∀ g ∈ S, g⁻¹ ∈ S) :
    ∃ D : Set X, MeasurableSet D ∧ D.Nonempty ∧
      (∀ x, ∃ g ∈ S, g • x ∈ D) ∧
      ∀ x ∈ D, ∀ g ∈ S, g • x ∈ D → g • x = x := by
  classical
  obtain ⟨b,c,_,basis⟩ := exists_countable_basis X
  have : Countable b := c.to_subtype
  have : Nonempty b := by
    obtain ⟨s,hs,_⟩ := basis.mem_nhds_iff.mp (univ_mem (f := 𝓝 (Classical.arbitrary X)))
    exact ⟨⟨s,hs⟩⟩
  obtain ⟨u,onto⟩ := exists_surjective_nat b
  let sep (A : Set X) := ∀ x ∈ A, ∀ g ∈ S, g • x ∈ A → g • x = x
  let V (n : ℕ) := if sep (u n).val then (u n).val else ∅
  have mv (n) : MeasurableSet (V n) := by
    unfold V
    split
    · exact (basis.isOpen (u n).prop).measurableSet
    exact MeasurableSet.empty
  have sv (n) : sep (V n) := by
    unfold V
    split
    · assumption
    exact fun _ h => False.elim h
  have cover (z : X) : ∃ n, z ∈ V n := by
    have ev : ∀ᶠ p : X × X in 𝓝 (z,z), ∀ g ∈ (S : Set G), g ≠ 1 → g • p.1 ≠ p.2 := by
      refine (eventually_all_finite S.finite_toSet).mpr fun g _ => ?_
      by_cases e : g = 1
      · exact Eventually.of_forall (fun _ k => (k e).elim)
      have no : g • z ≠ z := fun h => e (free z (h.trans (one_smul G z).symm))
      have e0 : ∀ᶠ p : X × X in 𝓝 (z,z), g • p.1 ≠ p.2 :=
        (isClosed_eq ((continuous_const_smul g).comp continuous_fst)
          continuous_snd).isOpen_compl.mem_nhds no
      exact e0.mono fun _ h _ => h
    obtain ⟨A,hA,W,hW,sub⟩ := mem_nhds_prod_iff.mp ev
    obtain ⟨U,hu,hz,incl⟩ := basis.mem_nhds_iff.mp (inter_mem hA hW)
    obtain ⟨n,hn⟩ := onto ⟨U,hu⟩
    have ok : sep U := by
      intro x hx g hg hy
      by_cases e : g = 1
      · rw [e,one_smul]
      exact (sub (a := (x,g • x)) ⟨(incl hx).1,(incl hy).2⟩ g hg e rfl).elim
    exact ⟨n,by simpa [V,hn,ok] using hz⟩
  let far (A : Set X) (x : X) := ∀ g ∈ S, g • x ∉ A
  let D : ℕ → Set X := Nat.rec (motive := fun _ => Set X) ∅
    (fun n A => A ∪ {x | x ∈ V n ∧ far A x})
  have step (n) : D (n+1) = D n ∪ {x | x ∈ V n ∧ far (D n) x} := rfl
  have mono : Monotone D := monotone_nat_of_le_succ fun n => by rw [step];exact subset_union_left
  have ms (n) : MeasurableSet (D n) ∧ sep (D n) := by
    induction n with
    | zero => exact ⟨MeasurableSet.empty,fun _ h => False.elim h⟩
    | succ n ih =>
      rw [step]
      refine ⟨ih.1.union ((mv n).mem.and (Measurable.forall fun g : G =>
        measurable_const.imp (ih.1.mem.comp (measurable_const_smul g)).not)).setOf,?_⟩
      rintro x (hx|hx) g hg (hy|hy)
      · exact ih.2 x hx g hg hy
      · exact (hy.2 _ (inv g hg) (by rwa [inv_smul_smul])).elim
      · exact (hx.2 _ hg hy).elim
      exact sv n x hx.1 g hg hy.1
  have near (x : X) : ∃ g ∈ S, g • x ∈ ⋃ n, D n := by
    obtain ⟨n,hx⟩ := cover x
    rcases em (far (D n) x) with e|e
    · exact ⟨1,one,by rw [one_smul];exact mem_iUnion.mpr ⟨n+1,Or.inr ⟨hx,e⟩⟩⟩
    unfold far at e
    push Not at e
    obtain ⟨g,hg,m⟩ := e
    exact ⟨g,hg,mem_iUnion.mpr ⟨n,m⟩⟩
  obtain ⟨g,_,m⟩ := near (Classical.arbitrary X)
  refine ⟨_,MeasurableSet.iUnion fun n => (ms n).1,⟨_,m⟩,near,?_⟩
  intro x hx h hh hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact (ms (max i j)).2 x (mono (le_max_left _ _) hi) h hh (mono (le_max_right _ _) hj)

end FiniteDeadlines
