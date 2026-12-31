import Paper1.Cantor
import Paper1.Systems
import Mathlib.Dynamics.Minimal
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# Paper 1: the space of actions (Section 9.1)

`Act Γ X` is the space of actions of `Γ` on `X` by homeomorphisms, with uniform convergence for each
group element. `minimalActions Γ X` is the subspace of minimal actions. For a compact metrizable space
`X` and a countable group both are Polish.
-/

namespace Paper1

open Topology TopologicalSpace

/-- **The space of actions** of `Γ` on `X` by homeomorphisms (Section 9.1). An action is a family of
continuous maps `f g` with `f 1 = id` and `f (g h) = f g ∘ f h`. The topology is that of uniform
convergence for each group element. The inverse of `f g` is `f g⁻¹`, so the inverses converge too. -/
def Act (Γ X : Type*) [Group Γ] [TopologicalSpace X] : Type _ :=
  {f : Γ → C(X, X) // f 1 = ContinuousMap.id X ∧ ∀ g h, f (g * h) = (f g).comp (f h)}

namespace Act

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X]

instance : TopologicalSpace (Act Γ X) := instTopologicalSpaceSubtype

/-- The map of a group element. -/
def map (α : Act Γ X) (g : Γ) : C(X, X) := α.1 g

theorem map_one (α : Act Γ X) (x : X) : α.map 1 x = x := congrArg (fun f : C(X, X) => f x) α.2.1

theorem map_mul (α : Act Γ X) (g h : Γ) (x : X) : α.map (g * h) x = α.map g (α.map h x) :=
  congrArg (fun f : C(X, X) => f x) (α.2.2 g h)

theorem map_inv_map (α : Act Γ X) (g : Γ) (x : X) : α.map g⁻¹ (α.map g x) = x := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem map_map_inv (α : Act Γ X) (g : Γ) (x : X) : α.map g (α.map g⁻¹ x) = x := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The points of `Act Γ X` are the homomorphisms from `Γ` to the group of homeomorphisms. -/
def equivHom : Act Γ X ≃ (Γ →* (X ≃ₜ X)) where
  toFun α :=
    { toFun := fun g =>
        { toFun := α.map g
          invFun := α.map g⁻¹
          left_inv := α.map_inv_map g
          right_inv := α.map_map_inv g
          continuous_toFun := (α.map g).continuous
          continuous_invFun := (α.map g⁻¹).continuous }
      map_one' := Homeomorph.ext α.map_one
      map_mul' := fun g h => Homeomorph.ext (α.map_mul g h) }
  invFun φ := ⟨fun g => ⟨φ g, (φ g).continuous⟩, by
    refine ContinuousMap.ext fun x => ?_
    change φ 1 x = x
    rw [_root_.map_one]
    rfl, fun g h => by
    refine ContinuousMap.ext fun x => ?_
    change φ (g * h) x = φ g (φ h x)
    rw [_root_.map_mul]
    rfl⟩
  left_inv _ := rfl
  right_inv _ := MonoidHom.ext fun _ => Homeomorph.ext fun _ => rfl

/-! ### The space with an action -/

/-- The space `X` with the action `α`. -/
def Space (_α : Act Γ X) : Type _ := X

variable (α : Act Γ X)

instance : TopologicalSpace α.Space := inferInstanceAs (TopologicalSpace X)
instance [CompactSpace X] : CompactSpace α.Space := inferInstanceAs (CompactSpace X)
instance [T2Space X] : T2Space α.Space := inferInstanceAs (T2Space X)
instance [MetrizableSpace X] : MetrizableSpace α.Space := inferInstanceAs (MetrizableSpace X)
instance [ZeroDimensionalSpace X] : ZeroDimensionalSpace α.Space :=
  inferInstanceAs (ZeroDimensionalSpace X)
instance [IsCantor X] : IsCantor α.Space := inferInstanceAs (IsCantor X)

instance : MulAction Γ α.Space where
  smul g x := α.map g x
  one_smul := α.map_one
  mul_smul := α.map_mul

theorem smul_def (g : Γ) (x : α.Space) : g • x = α.map g x := rfl

instance : ContinuousConstSMul Γ α.Space := ⟨fun g => (α.map g).continuous⟩

/-! ### Convergence of actions -/

omit α in
theorem continuous_map (g : Γ) : Continuous fun α : Act Γ X => α.map g := by
  have h : Continuous (Subtype.val : {f : Γ → C(X, X) // f 1 = ContinuousMap.id X ∧
    ∀ g h, f (g * h) = (f g).comp (f h)} → Γ → C(X, X)) := continuous_subtype_val
  exact (continuous_apply g).comp h

/-- Uniform convergence for each group element, in terms of a metric. -/
theorem tendsto_iff_uniform {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*} {l : Filter ι}
    {β : ι → Act Γ X} {α : Act Γ X} : Filter.Tendsto β l (𝓝 α) ↔
      ∀ g, TendstoUniformly (fun i => (β i).map g) (α.map g) l := by
  refine tendsto_subtype_rng.trans (tendsto_pi_nhds.trans (forall_congr' fun g => ?_))
  exact ContinuousMap.tendsto_iff_tendstoUniformly

omit α in
/-- Between a compact set and an open neighborhood there is a clopen set. -/
theorem exists_isClopen_between [ZeroDimensionalSpace X] {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (h : K ⊆ U) : ∃ D, IsClopen D ∧ K ⊆ D ∧ D ⊆ U := by
  refine hK.induction_on (p := fun T => ∃ D, IsClopen D ∧ T ⊆ D ∧ D ⊆ U) ?_ ?_ ?_ ?_
  · exact ⟨∅, isClopen_empty, subset_rfl, Set.empty_subset U⟩
  · rintro S T hST ⟨D, hD, h1, h2⟩
    exact ⟨D, hD, hST.trans h1, h2⟩
  · rintro S T ⟨D, hD, h1, h2⟩ ⟨D', hD', h1', h2'⟩
    exact ⟨D ∪ D', hD.union hD', Set.union_subset_union h1 h1', Set.union_subset h2 h2'⟩
  · intro x hx
    obtain ⟨D, hD, hxD, hDU⟩ := exists_isClopen_mem_of_isOpen hU (h hx)
    exact ⟨D, mem_nhdsWithin_of_mem_nhds (hD.2.mem_nhds hxD), D, hD, subset_rfl, hDU⟩

omit [TopologicalSpace X] α in
/-- **Small clopen sets** (proof of Theorem 9.1). Finitely many clopen sets of small diameter cover a compact
metric space with a clopen base. -/
theorem exists_small_cover {Y : Type*} [MetricSpace Y] [CompactSpace Y] [ZeroDimensionalSpace Y] {ε : ℝ}
    (hε : 0 < ε) : ∃ 𝒟 : Finset (Set Y),
      (∀ D ∈ 𝒟, IsClopen D ∧ ∀ y ∈ D, ∀ y' ∈ D, dist y y' < ε) ∧ ∀ y, ∃ D ∈ 𝒟, y ∈ D := by
  classical
  choose D hD hyD hDε using fun y : Y =>
    exists_isClopen_mem_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self (x := y) (half_pos hε))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover D (fun y => (hD y).2)
    fun y _ => Set.mem_iUnion.2 ⟨y, hyD y⟩
  refine ⟨T.image D, fun E hE => ?_, fun y => ?_⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hE
    refine ⟨hD z, fun y hy y' hy' => ?_⟩
    calc dist y y' ≤ dist y z + dist y' z := dist_triangle_right y y' z
      _ < ε / 2 + ε / 2 := add_lt_add (hDε z hy) (hDε z hy')
      _ = ε := add_halves ε
  · obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ y))
    exact ⟨D z, Finset.mem_image_of_mem _ hz, hy⟩

omit [TopologicalSpace X] α in
/-- Maps between compact spaces, where the second one is metrizable with a clopen base, converge uniformly
exactly when the preimages of each clopen set are eventually equal. Uniformly close maps send the preimage
of a clopen set `D` into `D`, and its complement into the complement. Conversely, if the preimages of finitely
many small clopen sets that cover the space agree, the old and the new value at each point lie in one small
set. -/
theorem tendsto_clopen_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MetrizableSpace Y] [ZeroDimensionalSpace Y] {ι : Type*} {l : Filter ι}
    {β : ι → C(X, Y)} {α : C(X, Y)} :
    Filter.Tendsto β l (𝓝 α) ↔ ∀ D : Set Y, IsClopen D → ∀ᶠ i in l, β i ⁻¹' D = α ⁻¹' D := by
  letI : MetricSpace Y := metrizableSpaceMetric Y
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  constructor
  · intro h D hD
    -- a clopen set and its complement are at a positive distance
    have key : ∀ D : Set Y, IsClopen D → ∃ δ > 0, ∀ y ∈ D, ∀ y', dist y y' < δ → y' ∈ D := by
      intro D hD
      obtain ⟨δ, hδ, h1⟩ := hD.1.isCompact.exists_thickening_subset_open hD.2 subset_rfl
      exact ⟨δ, hδ, fun y hy y' hyy => h1 (Metric.mem_thickening_iff.2 ⟨y, hy, by rwa [dist_comm]⟩)⟩
    obtain ⟨δ, hδ, h1⟩ := key D hD
    obtain ⟨δ', hδ', h2⟩ := key Dᶜ hD.compl
    filter_upwards [h δ hδ, h δ' hδ'] with i h3 h4
    ext x
    by_cases hx : α x ∈ D
    · exact iff_of_true (h1 _ hx _ (h3 x)) hx
    · exact iff_of_false (h2 _ hx _ (h4 x)) hx
  · intro h ε hε
    obtain ⟨𝒟, h𝒟, hcov⟩ := exists_small_cover (Y := Y) hε
    filter_upwards [(Filter.eventually_all_finset 𝒟).2 fun D hD => h D (h𝒟 D hD).1] with i hi x
    obtain ⟨D, hD, hx⟩ := hcov (α x)
    refine (h𝒟 D hD).2 _ hx _ ?_
    have h1 : x ∈ β i ⁻¹' D := by
      rw [hi D hD]
      exact hx
    exact h1

omit α in
/-- **Neighborhoods of an action** (proof of Theorem 9.1). Actions `β i` converge to `α` exactly when for
each group element and each clopen set the preimages are eventually equal. -/
theorem tendsto_iff [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] {ι : Type*}
    {l : Filter ι} {β : ι → Act Γ X} {α : Act Γ X} : Filter.Tendsto β l (𝓝 α) ↔
      ∀ g (D : Set X), IsClopen D → ∀ᶠ i in l, (β i).map g ⁻¹' D = α.map g ⁻¹' D :=
  tendsto_subtype_rng.trans (tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_clopen_iff))

theorem eventually_preimage [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] (g : Γ)
    {D : Set X} (hD : IsClopen D) : ∀ᶠ β : Act Γ X in 𝓝 α, β.map g ⁻¹' D = α.map g ⁻¹' D :=
  tendsto_iff.1 (show Filter.Tendsto (fun β : Act Γ X => β) (𝓝 α) (𝓝 α) from Filter.tendsto_id) g D hD

/-- **The space of actions is Polish.** The equations for an action define a closed set. -/
instance [Countable Γ] [CompactSpace X] [MetrizableSpace X] : PolishSpace (Act Γ X) := by
  letI : MetricSpace X := metrizableSpaceMetric X
  have h1 : IsClosed {f : Γ → C(X, X) | f 1 = ContinuousMap.id X} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have h2 : IsClosed {f : Γ → C(X, X) | ∀ g h, f (g * h) = (f g).comp (f h)} := by
    have e : {f : Γ → C(X, X) | ∀ g h, f (g * h) = (f g).comp (f h)} =
        ⋂ g, ⋂ h, {f | f (g * h) = (f g).comp (f h)} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    exact isClosed_iInter fun g => isClosed_iInter fun h => isClosed_eq (continuous_apply _)
      ((continuous_apply g).compCM (continuous_apply h))
  have h : IsClosed {f : Γ → C(X, X) | f 1 = ContinuousMap.id X ∧
      ∀ g h, f (g * h) = (f g).comp (f h)} := h1.inter h2
  exact h.polishSpace

end Act

/-! ### Minimal actions -/

section Minimal

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X]

variable (Γ X) in
/-- **The minimal actions**, those with every orbit dense. -/
def minimalActions : Set (Act Γ X) := {α | MulAction.IsMinimal Γ α.Space}

/-- **The minimal actions form a `G_δ`** (proof of Theorem 9.1). An action is minimal exactly when for
each nonempty clopen set finitely many translates cover the space. A fixed finite cover persists. -/
theorem isGδ_minimalActions [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    IsGδ (minimalActions Γ X) := by
  have e : minimalActions Γ X = ⋂ C : {C : Clopens X // (C : Set X).Nonempty},
      {α | ∃ G : Finset Γ, ∀ x, ∃ g ∈ G, α.map g x ∈ (C : Clopens X)} := by
    ext α
    rw [Set.mem_iInter]
    constructor
    · intro h C
      have h1 : ∀ x : X, ∃ g : Γ, α.map g x ∈ (C : Clopens X) := fun x => by
        obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (h.dense_orbit (x : α.Space)).exists_mem_open
          (C : Clopens X).isOpen C.2
        exact ⟨g, hg⟩
      obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover
        (fun g => α.map g ⁻¹' ((C : Clopens X) : Set X))
        (fun g => (C : Clopens X).isOpen.preimage (α.map g).continuous)
        fun x _ => Set.mem_iUnion.2 (h1 x)
      refine ⟨G, fun x => ?_⟩
      obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 (hG (Set.mem_univ x))
      exact ⟨g, hg, hx⟩
    · intro h
      refine ⟨fun x => dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_⟩
      obtain ⟨C, hC, hyC, hCU⟩ := exists_isClopen_mem_of_isOpen (X := α.Space) hU hy
      obtain ⟨G, hG⟩ := h ⟨⟨C, hC⟩, y, hyC⟩
      obtain ⟨g, _, hg⟩ := hG x
      exact ⟨g • x, hCU hg, ⟨g, rfl⟩⟩
  rw [e]
  haveI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  refine IsGδ.iInter_of_isOpen fun C => isOpen_iff_mem_nhds.2 ?_
  rintro α ⟨G, hG⟩
  have h1 : ∀ᶠ β : Act Γ X in 𝓝 α, ∀ g ∈ G, β.map g ⁻¹' ((C : Clopens X) : Set X) =
      α.map g ⁻¹' ((C : Clopens X) : Set X) :=
    (Filter.eventually_all_finset G).2 fun g _ => α.eventually_preimage g (C : Clopens X).isClopen
  filter_upwards [h1] with β hβ
  refine ⟨G, fun x => ?_⟩
  obtain ⟨g, hg, hx⟩ := hG x
  have h2 : x ∈ β.map g ⁻¹' ((C : Clopens X) : Set X) := by
    rw [hβ g hg]
    exact hx
  exact ⟨g, hg, h2⟩

/-- The space of minimal actions is Polish. -/
instance [Countable Γ] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    PolishSpace (minimalActions Γ X) := isGδ_minimalActions.polishSpace

end Minimal

/-! ### Solutions of a system for varying actions -/

section Solvable

variable {Γ X K N : Type*} [Group Γ] [TopologicalSpace X]

/-- The system `𝓢` with the constants `c` has a clopen solution for the action `α`. -/
def Act.Solvable (α : Act Γ X) (𝓢 : System Γ K N) (c : K → Set X) : Prop :=
  ∃ P : N → Set α.Space, (∀ n, IsClopen (P n)) ∧ Solves (Z := α.Space) 𝓢 c P

/-- A translate is the preimage under the inverse. -/
theorem Act.eval_move (α : Act Γ X) (c : K → Set X) (P : N → Set X) (g : Γ) (e : SetExpr Γ K N) :
    (SetExpr.eval (Z := α.Space) c P (.move g e) : Set X) =
      α.map g⁻¹ ⁻¹' (SetExpr.eval (Z := α.Space) c P e : Set X) :=
  Set.ext fun _ => mem_translate (Z := α.Space)

/-- The set named by an expression in clopen sets does not change if the action changes a little. -/
theorem Act.eventually_eval [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    (α : Act Γ X) {c : K → Set X} {P : N → Set X} (hc : ∀ k, IsClopen (c k)) (hP : ∀ n, IsClopen (P n))
    (e : SetExpr Γ K N) : ∀ᶠ β : Act Γ X in 𝓝 α,
      (SetExpr.eval (Z := β.Space) c P e : Set X) = SetExpr.eval (Z := α.Space) c P e := by
  induction e with
  | const _ => exact Filter.Eventually.of_forall fun _ => rfl
  | unknown _ => exact Filter.Eventually.of_forall fun _ => rfl
  | empty => exact Filter.Eventually.of_forall fun _ => rfl
  | compl _ ih => exact ih.mono fun _ h => congrArg (fun E : Set X => Eᶜ) h
  | inter _ _ ih ih' =>
    exact (ih.and ih').mono fun _ h => congrArg₂ (fun E E' : Set X => E ∩ E') h.1 h.2
  | union _ _ ih ih' =>
    exact (ih.and ih').mono fun _ h => congrArg₂ (fun E E' : Set X => E ∪ E') h.1 h.2
  | move g e ih =>
    have hc' : ∀ k, IsClopen (X := α.Space) (c k) := hc
    have hP' : ∀ n, IsClopen (X := α.Space) (P n) := hP
    have hE' : IsClopen (SetExpr.eval (Z := α.Space) c P e) := SetExpr.isClopen_eval hc' hP' e
    have hE : IsClopen (SetExpr.eval (Z := α.Space) c P e : Set X) := hE'
    filter_upwards [ih, α.eventually_preimage g⁻¹ hE] with β h1 h2
    rw [β.eval_move, α.eval_move, h1, h2]

/-- **Solvability by clopen sets is an open condition on the action.** -/
theorem Act.isOpen_solvable [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    (𝓢 : System Γ K N) {c : K → Set X} (hc : ∀ k, IsClopen (c k)) :
    IsOpen {α : Act Γ X | α.Solvable 𝓢 c} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro α ⟨P, hP, h⟩
  have h1 : ∀ᶠ β : Act Γ X in 𝓝 α, ∀ q ∈ 𝓢,
      (SetExpr.eval (Z := β.Space) c P q.1 : Set X) = SetExpr.eval (Z := α.Space) c P q.1 ∧
        (SetExpr.eval (Z := β.Space) c P q.2 : Set X) = SetExpr.eval (Z := α.Space) c P q.2 :=
    (Filter.eventually_all_finset 𝓢).2 fun q _ =>
      (α.eventually_eval hc hP q.1).and (α.eventually_eval hc hP q.2)
  filter_upwards [h1] with β hβ
  exact ⟨P, hP, fun q hq => ((hβ q hq).1.trans (h q hq)).trans (hβ q hq).2.symm⟩

end Solvable

/-! ### Transport of an action -/

/-- The action on `X` that a homeomorphism `b : Y → X` transports from `Y`. -/
def Act.conj {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y] [MulAction Γ Y]
    [ContinuousConstSMul Γ Y] (b : Y ≃ₜ X) : Act Γ X :=
  ⟨fun g => ⟨fun x => b (g • b.symm x),
    b.continuous.comp ((continuous_const_smul g).comp b.symm.continuous)⟩, by
    refine ContinuousMap.ext fun x => ?_
    change b ((1 : Γ) • b.symm x) = x
    rw [one_smul, b.apply_symm_apply], fun g h => by
    refine ContinuousMap.ext fun x => ?_
    change b ((g * h) • b.symm x) = b (g • b.symm (b (h • b.symm x)))
    rw [b.symm_apply_apply, mul_smul]⟩

theorem Act.conj_map {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Γ Y] [ContinuousConstSMul Γ Y] (b : Y ≃ₜ X) (g : Γ) (x : X) :
    (Act.conj (Γ := Γ) b).map g x = b (g • b.symm x) := rfl

/-- The inverse of the homeomorphism is equivariant. -/
theorem Act.conj_symm_smul {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Γ Y] [ContinuousConstSMul Γ Y] (b : Y ≃ₜ X) (g : Γ)
    (x : (Act.conj (Γ := Γ) b).Space) : b.symm (g • x : (Act.conj (Γ := Γ) b).Space) =
      g • b.symm x := b.symm_apply_apply _

/-- The transported action is minimal if the given one is. -/
theorem Act.isMinimal_conj {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Γ Y] [ContinuousConstSMul Γ Y] [MulAction.IsMinimal Γ Y] (b : Y ≃ₜ X) :
    MulAction.IsMinimal Γ (Act.conj (Γ := Γ) b).Space := by
  refine ⟨fun x => ?_⟩
  have h : Dense (b '' MulAction.orbit Γ (b.symm x)) :=
    b.surjective.denseRange.dense_image b.continuous (MulAction.dense_orbit Γ (b.symm x))
  have e : b '' MulAction.orbit Γ (b.symm x) =
      (MulAction.orbit (α := (Act.conj (Γ := Γ) b).Space) Γ x : Set X) := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • b.symm x, ⟨g, rfl⟩, rfl⟩
  rw [e] at h
  exact h

end Paper1
