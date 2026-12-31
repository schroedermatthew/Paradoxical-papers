import Paper9.AbsorbProfile

/-! §6.3. Move a sparse set into prescribed open profile classes.
The move is continuous on a clopen extension. A sufficiently late
tower separates that extension, including its moved images. -/

open Set Filter Topology TopologicalSpace
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R : X → X → Prop} {C : Set X}

lemma sparse_neighborhood (t : AFTower R) (hc : IsClosed C) (sp : Sparse R C)
    {U : Set X} (o : IsOpen U) (sub : C ⊆ U) :
    ∃ D, IsClopen D ∧ C ⊆ D ∧ D ⊆ U ∧ Sparse R D := by
  let V := {p : X × X | R p.1 p.2 → p.1 = p.2}
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,y⟩ e
    by_cases h : R x y
    · obtain rfl : x = y := e h
      obtain ⟨W,ow,hw,s⟩ := t.separated x
      exact mem_of_superset ((ow.prod ow).mem_nhds (show (x,x) ∈ W ×ˢ W from ⟨hw,hw⟩))
        (fun _ hz => s _ hz.1 _ hz.2)
    · exact mem_of_superset (t.closed.isOpen_compl.mem_nhds h) (fun _ n r => (n r).elim)
  obtain ⟨A,B,a,b,ca,cb,d⟩ := generalized_tube_lemma hc.isCompact hc.isCompact ov
    (fun _ hz => sp hz.1 hz.2)
  obtain ⟨D,c,m,u⟩ := exists_clopen_of_closed_subset_open hc (o.inter (a.inter b))
    (fun _ h => ⟨sub h,ca h,cb h⟩)
  exact ⟨D,c,m,fun _ h => (u h).1,fun x hx y hy =>
    d (show (x,y) ∈ A ×ˢ B from ⟨(u hx).2.1,(u hy).2.2⟩)⟩

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma Pattern.both {J : Type} [TopologicalSpace J] (p : Pattern X)
    {a b : J → X} (ca : Continuous a) (cb : Continuous b) :
    IsOpen {j | p.r (a j) (b j)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro j h
  filter_upwards [ca.continuousAt.eventually (p.near (a j)),
    cb.continuousAt.eventually (p.near (b j))] with z ha hb
  exact p.e.trans (p.e.symm ha) (p.e.trans h hb)

variable [Nonempty X] (A : Exhaustion R)

lemma choose_moves {P : X → X → Prop}
    (loc : ∀ x, ∃ h : X ≃ₜ X, A.Bounded h ∧ ∀ᶠ z in 𝓝 x, P z (h z)) :
    ∃ f : X → X, Continuous f ∧ (∃ l, ∀ x, A.T l x (f x)) ∧ ∀ z, P z (f z) := by
  choose h mh e using loc
  choose n m using mh
  choose U c sub using fun x => (nhds_basis_isClopen x).mem_iff.mp (e x)
  obtain ⟨k,hk,_,ev⟩ := choose_cover (T := Eq) U (fun x => (c x).1)
    (by rintro i x _ rfl; rfl) (fun x => ⟨x,(c x).2⟩)
  have o (i) : IsOpen {z | k z = i} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (ev x).mono fun _ hz => hz.trans hx
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover _ o
    (fun x _ => mem_iUnion.mpr ⟨k x,rfl⟩)
  refine ⟨fun x => h (k x) x,continuous_iff_continuousAt.mpr ?_,⟨F.sup n,?_⟩,
    fun z => sub _ (hk z)⟩
  · intro x
    apply (h (k x)).continuous.continuousAt.congr
    filter_upwards [ev x] with z hz
    simp [hz]
  · intro x
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    have hk' : k x ∈ F := (show k x = i from he).symm ▸ hi
    exact A.mono (Finset.le_sup hk') (m _ _)

variable [PerfectSpace X] {J : Type} [TopologicalSpace J] [CompactSpace J]

/-- The source and the target already agree on p. The new
destinations agree with the given targets on q as well. -/
lemma match_open (hr : MinimalAF R) (k : ℕ) (p q : Pattern X)
    {a b : J → X} (ca : Continuous a) (cb : Continuous b)
    (ia : Function.Injective a) (sp : Sparse R (range a)) (align : ∀ i, p.r (a i) (b i)) :
    ∃ (f : X → X) (l : ℕ) (D : Set X), Continuous f ∧ k ≤ l ∧
      (∀ x, A.T l x (f x)) ∧ IsClopen D ∧ range a ⊆ D ∧ Sparse (A.T l) D ∧
      (∀ x ∈ D, p.r x (f x) ∧ ¬ A.T k x (f x)) ∧ ∀ i, q.r (f (a i)) (b i) := by
  let P (x y : X) := ∀ j, a j = x → p.r x y ∧ ¬ A.T k x y ∧ q.r y (b j)
  have local_m (x) : ∃ h : X ≃ₜ X, A.Bounded h ∧ ∀ᶠ z in 𝓝 x, P z (h z) := by
    by_cases hx : x ∈ range a
    · obtain ⟨i,rfl⟩ := hx
      let V := {z | p.r (a i) z} ∩ {z | q.r (b i) z}
      have o : IsOpen V := (p.open_class _).inter (q.open_class _)
      obtain ⟨y,hy,miss⟩ := outside A hr sp k o ⟨b i,align i,q.e.refl _⟩
      obtain ⟨z,rz,hz,nz⟩ := (hr.dense (a i)).exists_mem_open
        (o.inter (closed_sat (A.tower k) (isCompact_range ca).isClosed).isOpen_compl)
        ⟨y,hy,miss⟩
      obtain ⟨l,rl⟩ := (A.union _ _).mp rz
      obtain ⟨h,rfl,m⟩ := (A.tower l).moves _ _ rl
      let B := {j | p.r (a j) (h (a j)) ∧ ¬ A.T k (a j) (h (a j)) ∧ q.r (h (a j)) (b j)}
      have ob : IsOpen B := (p.both ca (h.continuous.comp ca)).inter
        (((A.tower k).closed.preimage (ca.prodMk (h.continuous.comp ca))).isOpen_compl.inter
          (q.both (h.continuous.comp ca) cb))
      have bi : i ∈ B := ⟨hz.1,fun t => nz ⟨a i,mem_range_self _,(A.tower k).equiv.symm t⟩,
        q.e.symm hz.2⟩
      have n : a i ∉ a '' Bᶜ := by
        rintro ⟨j,hj,e⟩
        exact hj (ia e ▸ bi)
      refine ⟨h,⟨l,m⟩,?_⟩
      filter_upwards [(ca.isClosedMap _ ob.isClosed_compl).isOpen_compl.mem_nhds n] with z hz
      intro j eq
      subst z
      exact (show j ∈ B by by_contra miss; exact hz ⟨j,miss,rfl⟩)
    · refine ⟨Homeomorph.refl _,⟨0,(A.tower 0).equiv.refl⟩,?_⟩
      filter_upwards [(isCompact_range ca).isClosed.isOpen_compl.mem_nhds hx] with z h
      exact fun j e => (h ⟨j,e⟩).elim
  obtain ⟨f,cf,⟨l,m⟩,ok⟩ := choose_moves A local_m
  have o := (p.both continuous_id cf).inter
    ((A.tower k).closed.preimage (continuous_id.prodMk cf)).isOpen_compl
  have sub : range a ⊆ {z | p.r z (f z)} ∩ {z | A.T k z (f z)}ᶜ := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(ok _ i rfl).1,(ok _ i rfl).2.1⟩
  obtain ⟨D,c,ad,u,s⟩ := sparse_neighborhood (A.tower (max k l)) (isCompact_range ca).isClosed
    (fun _ h _ g r => sp h g (A.sub _ r)) o sub
  exact ⟨f,max k l,D,cf,le_max_left _ _,fun x => A.mono (le_max_right _ _) (m x),c,ad,s,
    fun _ h => u h,fun i => (ok _ i rfl).2.2⟩

end Paper9.Absorb
