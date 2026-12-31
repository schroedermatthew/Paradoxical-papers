import Paper9.SweepJoin

/-! Saturate one translated shape on a clopen patch. After a successful
step at a center, every level there is occupied. At all other centers
of the patch the list of free levels is unchanged. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable [ContinuousConstSMul G X] [BorelSpace X] {W : Set X}

omit [BorelSpace X] in
lemma live_lc (p : State T η X) (S : Finset G) : IsLocallyConstant (live S p.P) := by
  have c : IsLocallyConstant (fun x : X => fun g : ↥S => g.val • x ∈ p.P) :=
    Cut.vector _ fun _ => (Cut.test p.cl).comp_continuous (continuous_const_smul _)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [c.eventually_eq x] with y e
  ext g
  simp only [live,Finset.mem_filter]
  exact and_congr_right fun h => not_congr (iff_of_eq (congrFun e ⟨g,h⟩))

lemma all_levels (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    (w : IsClopen W) (a : Apart S W) (r : ∀ x ∈ W, Shape T S D x)
    (L : Finset (Finset G)) (s : ∀ B ∈ L, B ⊆ S) (p : State T η X) :
    ∃ q : State T η X, p.P ⊆ q.P ∧ ∀ x ∈ W,
      live S q.P x ∈ L → Thin η S D q.P x := by
  induction L using Finset.induction_on with
  | empty => exact ⟨p,Subset.rfl,by simp⟩
  | @insert B L _ ih =>
    obtain ⟨v,ev,ok⟩ := ih (fun u hu => s _ (Finset.mem_insert_of_mem hu))
    have b := s _ (Finset.mem_insert_self B L)
    by_cases small : η * B.card ≤ (D.card : ℝ)
    · refine ⟨v,ev,fun x hx h => ?_⟩
      rcases Finset.mem_insert.mp h with h|h
      · unfold Thin
        rw [h]
        exact small
      exact ok x hx h
    let U := W ∩ {x | live S v.P x = B}
    have u : IsClopen U := w.inter ((live_lc v S).isClopen_fiber B)
    have liveB (x) (hx : x ∈ U) : live S v.P x = B := hx.2
    have free : Disjoint v.P (pile B U) := by
      apply disjoint_left.mpr
      intro y hy h
      obtain ⟨g,hg,x,hx,rfl⟩ := in_pile.mp h
      rw [← liveB _ hx] at hg
      exact (Finset.mem_filter.mp hg).2 hy
    have move (g) (hg : g ∈ B) (d : g ∉ D) (t) (ht : t ∈ T) (x) (hx : x ∈ U)
        (n : t • (g • x) ∉ v.P) : ∃ k ∈ B, t • (g • x) = k • x := by
      obtain ⟨k,hk,e⟩ := (r x hx.1).2 g (b hg) d t ht
      rw [mul_smul] at e
      rw [e] at n
      exact ⟨k,(liveB x hx) ▸ (show k ∈ live S v.P x from Finset.mem_filter.mpr ⟨hk,n⟩),e⟩
    obtain ⟨q,hq⟩ := adjoin v symm u
      (fun g hg k hk _ hx _ hy => a g (b hg) k (b hk) _ hx.1 _ hy.1)
      (le_of_not_ge small) free move
    refine ⟨q,ev.trans (hq.symm ▸ subset_union_left),fun x hx e => ?_⟩
    by_cases k : x ∈ U
    · have z : live S q.P x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro g hg
        obtain ⟨l,n⟩ := Finset.mem_filter.mp hg
        rw [hq] at n
        have gb : g ∈ B := by
          rw [← liveB _ k]
          exact Finset.mem_filter.mpr ⟨l,fun t => n (Or.inl t)⟩
        exact n (Or.inr (in_pile.mpr ⟨g,gb,x,k,rfl⟩))
      simp [Thin,z]
    have z : live S q.P x = live S v.P x := by
      ext g
      simp only [live,Finset.mem_filter,hq,mem_union]
      refine and_congr_right fun h => ⟨fun n l => n (Or.inl l),fun n l => ?_⟩
      obtain ⟨j,hj,y,hy,f⟩ := in_pile.mp (l.resolve_left n)
      have eq := a j (b hj) g h _ hy.1 _ hx f
      subst j
      exact k ((MulAction.injective _ f) ▸ hy)
    rw [z] at e
    unfold Thin
    rw [z]
    exact ok x hx ((Finset.mem_insert.mp e).resolve_left fun l => k ⟨hx,l⟩)

end Paper9.Tower.Sweep
