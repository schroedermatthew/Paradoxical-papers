import Paper9.AbsorbRun

/-! §6.3. Match points by all protected clopen observations.
Each finite match is induced by a homeomorphism. Compactness
gives existence and clopen separation gives uniqueness. -/

open Set Filter Topology TopologicalSpace
namespace Paper9.Absorb.Middle.Path
variable {X : Type} [MetricSpace X] [CompactSpace X] {R : X → X → Prop}
    {A : Exhaustion R} {J : Type} {x y : J → X} (r : Path A x y)

def Link (z w : X) : Prop :=
  ∀ i, ∀ V ∈ (r.s i).P, (r.s i).a z ∈ V ↔ (r.s i).b w ∈ V

def approx (z : X) (i : ℕ) := (r.s i).b.symm ((r.s i).a z)

lemma approx_eq (z) (i) (V) (v : V ∈ (r.s i).P) (j) (le : i ≤ j) :
    (r.s i).a z ∈ V ↔ (r.s i).b (r.approx z j) ∈ V := by
  have h := r.later i j le
  rw [← h.left V v,← h.right V v,approx,Homeomorph.apply_symm_apply]

lemma total (z) : ∃ w, r.Link z w := by
  obtain ⟨w,u,hu,lim⟩ := CompactSpace.tendsto_subseq (r.approx z)
  refine ⟨w,?_⟩
  intro i V v
  have e := ((r.s i).b.continuous.continuousAt.tendsto.comp lim)
  have a : ∀ᶠ j in atTop, i ≤ u j := hu.tendsto_atTop.eventually (eventually_ge_atTop i)
  by_cases b : (r.s i).b w ∈ V
  · obtain ⟨j,l,m⟩ := (a.and (e.eventually (V.isClopen.isOpen.mem_nhds b))).exists
    exact iff_of_true ((r.approx_eq z i V v _ l).mpr m) b
  · obtain ⟨j,l,m⟩ := (a.and (e.eventually (V.isClopen.isClosed.isOpen_compl.mem_nhds b))).exists
    exact iff_of_false (fun c => m ((r.approx_eq z i V v _ l).mp c)) b

variable {r} {z w : X}

lemma Link.flip (h : r.Link z w) : r.flip.Link w z := fun i V v => (h i V v).symm

lemma Link.original (r : Path A x y) (j : J) : r.Link (x j) (y j) := by
  intro i V v
  exact ((r.s i).align j).1 _ (profile A (r.s i).k (r.s i).P).id V v

variable [TotallyDisconnectedSpace X]

lemma Link.limit (h : r.Link z w) : Tendsto (r.approx z) atTop (𝓝 w) := by
  apply tendsto_def.mpr
  intro U hu
  obtain ⟨V,⟨c,v⟩,sub⟩ := (nhds_basis_isClopen w).mem_iff.mp hu
  obtain ⟨i,_,⟨W,hm,e⟩,_⟩ := r.test 0 ⟨V,c⟩
  filter_upwards [eventually_ge_atTop i] with j le
  exact sub ((e _).mp ((r.approx_eq z i W hm _ le).mp ((h i W hm).mpr ((e w).mpr v))))

lemma Link.unique {u : X} (h : r.Link z w) (g : r.Link z u) : w = u :=
  tendsto_nhds_unique h.limit g.limit

lemma link_cont {f : X → X} (h : ∀ z, r.Link z (f z)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_def.mpr
  intro U hu
  obtain ⟨V,⟨c,v⟩,sub⟩ := (nhds_basis_isClopen (f z)).mem_iff.mp hu
  obtain ⟨i,_,⟨W,hm,e⟩,_⟩ := r.test 0 ⟨V,c⟩
  have m := (h z i W hm).mpr ((e _).mpr v)
  filter_upwards [(r.s i).a.continuous.continuousAt (W.isClopen.isOpen.mem_nhds m)] with w a
  exact sub ((e _).mp ((h w i W hm).mp a))

lemma homeo (r : Path A x y) : ∃ H : X ≃ₜ X, ∀ z, r.Link z (H z) := by
  choose f hf using r.total
  choose g hg using r.flip.total
  have left (z) : g (f z) = z := (hg (f z)).unique (hf z).flip
  have right (w) : f (g w) = w := (hf (g w)).unique (hg w).flip
  exact ⟨⟨⟨f,g,left,right⟩,link_cont hf,link_cont hg⟩,hf⟩

lemma Link.maps {z' w'} (h : r.Link z w) (g : r.Link z' w') (rel : R z z') : R w w' := by
  obtain ⟨n,rn⟩ := (A.union _ _).mp rel
  obtain ⟨i,a,_⟩ := r.test n ⊥
  obtain ⟨l,m⟩ := (r.s i).hb
  let k := max l (r.s i).k
  apply A.sub k
  apply (A.tower k).closed.mem_of_tendsto (h.limit.prodMk_nhds g.limit)
  filter_upwards [eventually_ge_atTop i] with j le
  have q := r.later i j le
  have e := (q.first _ le_rfl _ _).mpr (a.2 _ _ rn)
  have b : A.T (r.s i).k ((r.s i).b (r.approx z j)) ((r.s i).b (r.approx z' j)) := by
    apply (q.second _ le_rfl _ _).mp
    rwa [approx,approx,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  have t := (A.tower k).equiv
  exact t.trans (A.mono (le_max_left _ _) (m _))
    (t.trans (A.mono (le_max_right _ _) b) (t.symm (A.mono (le_max_left _ _) (m _))))

end Paper9.Absorb.Middle.Path
