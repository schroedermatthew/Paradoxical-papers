import Paper9.TowerFrame

/-! §7.2. Select prescribed numbers of slots clopenly in finite
classes, and force a lower height on every capturing class. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

lemma near_size (t : AFTower T) (x : X) :
    ∀ᶠ z in 𝓝 x, (fiber T z).ncard = (fiber T x).ncard := by
  simpa only [qty,inter_univ] using near_qty t x isClopen_univ

lemma select_qty [Nonempty X] (t : AFTower T) (m : ℕ → ℕ) (le : ∀ n, m n ≤ n) :
    ∃ P : Set X, IsClopen P ∧ ∀ x, qty T x P = m (fiber T x).ncard := by
  have choose (x) : ∃ H : Set X, IsClopen H ∧ qty T x H = m (fiber T x).ncard := by
    obtain ⟨E,h,f,e⟩ := exists_subset_ncard_eq (s := fiber T x) (le _)
    let : Finite E := f.to_subtype
    have loc (y : E) : ∃ U : Set X, IsClopen U ∧ y.val ∈ U ∧ U ⊆ (fiber T x \ E)ᶜ :=
      exists_isClopen_mem_of_isOpen (fin t x).sdiff.isClosed.isOpen_compl
        (show y.val ∈ (fiber T x \ E)ᶜ from fun a => a.2 y.property)
    choose U c u s using loc
    have eq : fiber T x ∩ ⋃ i, U i = E := by
      ext z
      constructor
      · rintro ⟨a,b⟩
        obtain ⟨i,r⟩ := mem_iUnion.mp b
        by_contra n
        exact s i r ⟨a,n⟩
      exact fun q => ⟨h q,mem_iUnion.mpr ⟨⟨z,q⟩,u _⟩⟩
    exact ⟨_,isClopen_iUnion_of_finite c,by unfold qty; rw [eq,e]⟩
  choose H c q using choose
  let U (i : X) := {z | qty T z (H i) = m (fiber T z).ncard}
  have cl (i) : IsClopen (U i) := by
    apply clopen_of_near
    intro x
    filter_upwards [near_qty t x (c i),near_size t x] with z a b
    simp only [U,mem_ofPred_eq,a,b]
  have st (i x y) (h : T x y) : x ∈ U i ↔ y ∈ U i := by
    simp only [U,mem_ofPred_eq,qty,fiber_eq t.equiv h]
  obtain ⟨k,hk,s,ev⟩ := choose_cover U cl st (fun x => ⟨x,q x⟩)
  refine ⟨{z | z ∈ H (k z)},clopen_of_near ?_,fun x => ?_⟩
  · intro x
    filter_upwards [ev x,near_mem (c (k x)) x] with z a b
    simpa only [mem_ofPred_eq,a] using b
  · have eq : fiber T x ∩ {z | z ∈ H (k z)} = fiber T x ∩ H (k x) := by
      ext y
      exact and_congr_right fun h => by simp only [mem_ofPred_eq,s x y h]
    unfold qty
    rw [eq]
    exact hk x

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X] [PerfectSpace X]

omit [TotallyDisconnectedSpace X] in
lemma large (hm : MulAction.IsMinimal G X) (n : ℕ) : ∃ F : Finset G,
    ∀ (T : X → X → Prop), AFTower T → ∀ x, Captures T F x → n ≤ (fiber T x).ncard := by
  classical
  have loc (x : X) : ∃ (g : Fin n → G) (U : Set X), IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, Function.Injective fun i => g i • z := by
    have inf : (MulAction.orbit G x).Infinite := by
      intro fin
      exact infinite_of_mem_nhds x univ_mem
        (fin.subset (fun y _ => fin.isClosed.closure_subset ((hm.dense_orbit x) y)))
    let e := inf.natEmbedding
    choose g hg using fun i : Fin n => (e i.val).property
    have inj : Function.Injective fun i => g i • x :=
      fun i j q => Fin.ext (e.injective (Subtype.ext ((hg i).symm.trans (q.trans (hg j)))))
    have near : ∀ᶠ z in 𝓝 x, ∀ i j, g i • z = g j • z → i = j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases ne : i = j
      · exact Eventually.of_forall (fun _ _ => ne)
      filter_upwards [(isClosed_eq (continuous_const_smul (g i))
        (continuous_const_smul (g j))).isOpen_compl.mem_nhds
        (show g i • x ≠ g j • x from fun h => ne (inj h))] with z hz using fun h => (hz h).elim
    obtain ⟨U,s,o,u⟩ := mem_nhds_iff.mp near
    exact ⟨g,U,o,u,fun _ a _ _ => s a _ _⟩
  choose g U o u inj using loc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U o
    (fun x _ => mem_iUnion.mpr ⟨x,u x⟩)
  refine ⟨s.biUnion (fun i => Finset.univ.image (g i)),?_⟩
  intro T t x h
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  let : Finite (fiber T x) := (fin t x).to_subtype
  let f (i : Fin n) : fiber T x :=
    ⟨_,h (g z i) (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  have fi : Function.Injective f := fun _ _ a => inj _ _ hx (congrArg Subtype.val a)
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f fi

end Paper9.Tower
