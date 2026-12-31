import Paper1.Actions
import Paper1.Coding
import Mathlib.Basic.Finite.Sum
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Paper 1: Theorem 9.1, generic actions

`theorem91` is Theorem 9.1 for the space of all actions, and `theorem91_minimal` for the space of minimal
actions. The property of the actions in the theorem is `Act.SolutionsSuffice`. It is equivalent to
`Act.ExtensionsSuffice`, where only clopen solutions on extensions are used (`Act.solutionsSuffice_iff`).
-/

namespace Paper1

open Topology TopologicalSpace

universe u v w

/-! ### Approximation from an extension -/

section Approximation

variable {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [IsCantor X] [TopologicalSpace Y] [IsCantor Y]
  [MulAction Γ Y] [ContinuousConstSMul Γ Y]

omit [IsCantor X] in
theorem continuous_decide_mem {E : Set X} [DecidablePred (· ∈ E)] (hE : IsClopen E) :
    Continuous fun x => decide (x ∈ E) := by
  rw [continuous_bool_rng true]
  have e : (fun x => decide (x ∈ E)) ⁻¹' {true} = E := by
    ext x
    simp
  rwa [e]

/-- **Approximation in a given neighborhood** (proof of Theorem 9.1). Let `π : Y → X` be an extension of
the action `α` by a Cantor space. Finitely many clopen sets `c k` and finitely many pairs of a group
element and a clopen set are given. Some homeomorphism `b : Y → X` agrees with `π` on all these sets, and
the action transported by `b` agrees with `α` on the given pairs. -/
theorem exists_homeomorph_near (α : Act Γ X) {π : Y → α.Space} (hπ : IsExtension Γ π) {K : Type*}
    [Finite K] {c : K → Set X} (hc : ∀ k, IsClopen (c k)) (F : Finset (Γ × Clopens X)) :
    ∃ b : Y ≃ₜ X, (∀ k y, b y ∈ c k ↔ π y ∈ c k) ∧ ∀ q ∈ F,
      (Act.conj (Γ := Γ) b).map q.1 ⁻¹' (q.2 : Set X) = α.map q.1 ⁻¹' (q.2 : Set X) := by
  classical
  -- the atom of a point, for the sets `c k`, `D` and `g⁻¹ D`
  let p : X → (K → Bool) × (F → Bool × Bool) := fun x => (fun k => decide (x ∈ c k), fun q =>
    (decide (x ∈ (q.1.2 : Set X)), decide (α.map q.1.1 x ∈ (q.1.2 : Set X))))
  have hp : IsLocallyConstant p := by
    refine (IsLocallyConstant.iff_continuous p).2 ?_
    refine (continuous_pi fun k => continuous_decide_mem (hc k)).prodMk (continuous_pi fun q => ?_)
    exact (continuous_decide_mem q.1.2.isClopen).prodMk
      ((continuous_decide_mem q.1.2.isClopen).comp (α.map q.1.1).continuous)
  have hπc : Continuous (π : Y → X) := hπ.continuous
  have hπs : Function.Surjective (π : Y → X) := hπ.surjective
  obtain ⟨b, hb⟩ := exists_homeomorph_of_labels hp (hp.comp_continuous hπc) (hπs.range_comp p)
  have h1 : ∀ k y, b y ∈ c k ↔ π y ∈ c k := fun k y =>
    decide_eq_decide.1 (congrFun (congrArg Prod.fst (hb y)) k)
  have h2 : ∀ q ∈ F, ∀ y, (b y ∈ (q.2 : Set X) ↔ π y ∈ (q.2 : Set X)) ∧
      (α.map q.1 (b y) ∈ (q.2 : Set X) ↔ α.map q.1 (π y) ∈ (q.2 : Set X)) := fun q hq y => by
    have h := congrFun (congrArg Prod.snd (hb y)) ⟨q, hq⟩
    exact ⟨decide_eq_decide.1 (congrArg Prod.fst h), decide_eq_decide.1 (congrArg Prod.snd h)⟩
  refine ⟨b, h1, fun q hq => Set.ext fun x => ?_⟩
  have h3 := (h2 q hq (q.1 • b.symm x)).1
  have h4 := (h2 q hq (b.symm x)).2
  rw [b.apply_symm_apply] at h4
  have h5 : π (q.1 • b.symm x) = α.map q.1 (π (b.symm x)) := hπ.map_smul q.1 (b.symm x)
  have h6 : π (q.1 • b.symm x) ∈ (q.2 : Set X) ↔ α.map q.1 (π (b.symm x)) ∈ (q.2 : Set X) :=
    iff_of_eq (congrArg (fun z : X => z ∈ (q.2 : Set X)) h5)
  exact h3.trans (h6.trans h4.symm)

omit [IsCantor X] [IsCantor Y] in
/-- The transported action has a clopen solution if the extension has one. -/
theorem solvable_conj {α : Act Γ X} {π : Y → α.Space} {K N : Type*} {c : K → Set X} {b : Y ≃ₜ X}
    (hb : ∀ k y, b y ∈ c k ↔ π y ∈ c k) {𝓢 : System Γ K N}
    (h : ∃ P : N → Set Y, (∀ n, IsClopen (P n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) P) :
    (Act.conj (Γ := Γ) b).Solvable 𝓢 c := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun n => b.symm ⁻¹' P n, fun n => (hP n).preimage b.symm.continuous, ?_⟩
  have h1 := h.preimage (s := fun x : (Act.conj (Γ := Γ) b).Space => b.symm x)
    (Act.conj_symm_smul b)
  have h2 : (fun k => (fun x : (Act.conj (Γ := Γ) b).Space => b.symm x) ⁻¹' (π ⁻¹' c k)) = c := by
    funext k
    have h3 : ∀ x : X, π (b.symm x) ∈ c k ↔ x ∈ c k := fun x => by
      have h4 := hb k (b.symm x)
      rw [b.apply_symm_apply] at h4
      exact h4.symm
    exact Set.ext h3
  rw [h2] at h1
  exact h1

/-- **An action is a limit of actions with a clopen solution, if an extension by a Cantor space has a
clopen solution** (proof of Theorem 9.1). Here `T` is a space of actions. It contains the actions
transported from the extension by homeomorphisms that respect the given clopen sets `c' k`. -/
theorem mem_closure_solvable_on {T : Type*} [TopologicalSpace T] {ρ : T → Act Γ X}
    (hρ : IsInducing ρ) (t : T) {π : Y → (ρ t).Space} (hπ : IsExtension Γ π) {K K' N : Type*}
    [Finite K] [Finite K'] {c : K → Set X} (hc : ∀ k, IsClopen (c k)) {c' : K' → Set X}
    (hc' : ∀ k, IsClopen (c' k)) {𝓢 : System Γ K N}
    (h : ∃ P : N → Set Y, (∀ n, IsClopen (P n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) P)
    (hT : ∀ b : Y ≃ₜ X, (∀ k y, b y ∈ c' k ↔ π y ∈ c' k) → ∃ t', ρ t' = Act.conj b) :
    t ∈ closure {t | (ρ t).Solvable 𝓢 c} := by
  classical
  have hcc : ∀ k : K ⊕ K', IsClopen (Sum.elim c c' k) := by
    rintro (k | k)
    · exact hc k
    · exact hc' k
  choose b hb hbF using fun F : Finset (Γ × Clopens X) => exists_homeomorph_near (ρ t) hπ hcc F
  choose u hu using fun F => hT (b F) fun k y => hb F (Sum.inr k) y
  have hlim : Filter.Tendsto u Filter.atTop (𝓝 t) := by
    rw [hρ.tendsto_nhds_iff, Act.tendsto_iff]
    intro g D hD
    filter_upwards [Filter.eventually_ge_atTop ({(g, ⟨D, hD⟩)} : Finset (Γ × Clopens X))] with F hF
    change (ρ (u F)).map g ⁻¹' D = _
    rw [hu F]
    exact hbF F (g, ⟨D, hD⟩) (hF (Finset.mem_singleton_self _))
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun F => ?_)
  change (ρ (u F)).Solvable 𝓢 c
  rw [hu F]
  exact solvable_conj (fun k y => hb F (Sum.inl k) y) h

/-- The case in which `T` contains all actions transported from the extension. -/
theorem mem_closure_solvable {T : Type*} [TopologicalSpace T] {ρ : T → Act Γ X} (hρ : IsInducing ρ)
    (t : T) {π : Y → (ρ t).Space} (hπ : IsExtension Γ π) {K N : Type*} [Finite K] {c : K → Set X}
    (hc : ∀ k, IsClopen (c k)) {𝓢 : System Γ K N}
    (h : ∃ P : N → Set Y, (∀ n, IsClopen (P n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) P)
    (hT : ∀ b : Y ≃ₜ X, ∃ t', ρ t' = Act.conj b) : t ∈ closure {t | (ρ t).Solvable 𝓢 c} :=
  mem_closure_solvable_on hρ t hπ hc (c' := fun k : Empty => k.elim) (fun k => k.elim) h
    fun b _ => hT b

end Approximation

/-! ### Making the extension a Cantor space -/

/-- The space `{0,1}^ℕ` with the trivial action. -/
def TrivialCantor := ℕ → Bool

instance : TopologicalSpace TrivialCantor := inferInstanceAs (TopologicalSpace (ℕ → Bool))
instance : IsCantor TrivialCantor := inferInstanceAs (IsCantor (ℕ → Bool))
instance {Γ : Type*} [Monoid Γ] : MulAction Γ TrivialCantor where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
instance {Γ : Type*} [Monoid Γ] : ContinuousConstSMul Γ TrivialCantor := ⟨fun _ => continuous_id⟩

/-- The product of a compact metrizable zero-dimensional space with a Cantor space is a Cantor space. -/
instance {Y : Type*} [TopologicalSpace Y] [Nonempty Y] [CompactSpace Y] [MetrizableSpace Y]
    [ZeroDimensionalSpace Y] : IsCantor (Y × TrivialCantor) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton := by
    rintro ⟨y, z⟩ h
    refine IsCantor.not_isOpen_singleton z ?_
    have h1 : IsOpen ((fun z' : TrivialCantor => (y, z')) ⁻¹' {(y, z)}) :=
      h.preimage (continuous_const.prodMk continuous_id)
    have e : (fun z' : TrivialCantor => (y, z')) ⁻¹' {(y, z)} = {z} := by
      ext z'
      simp
    rwa [e] at h1

section MinimalSubset

variable {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]

/-- **A compact space with an action has a minimal nonempty closed invariant subset**, and the action on
this subset is minimal. -/
theorem exists_minimal_subset [CompactSpace Y] [Nonempty Y] : ∃ Z : SubMulAction Γ Y,
    IsClosed (Z : Set Y) ∧ (Z : Set Y).Nonempty ∧ MulAction.IsMinimal Γ Z := by
  let S : Set (Set Y) := {Z | IsClosed Z ∧ Z.Nonempty ∧ ∀ g : Γ, ∀ y ∈ Z, g • y ∈ Z}
  obtain ⟨M, hM⟩ := zorn_superset S fun c hcS hc => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Set.univ, ⟨isClosed_univ, Set.univ_nonempty, fun _ _ _ => trivial⟩,
        fun s hs => absurd hs (Set.notMem_empty s)⟩
    · haveI := hne.to_subtype
      refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hcS hs).1, ?_, fun g y hy s hs =>
        (hcS hs).2.2 g y (hy s hs)⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun a ha b hb => (hc.total ha hb).elim (fun h => ⟨a, ha, subset_rfl, h⟩)
          fun h => ⟨b, hb, h, subset_rfl⟩)
        (fun s hs => (hcS hs).2.1) (fun s hs => (hcS hs).1.isCompact) fun s hs => (hcS hs).1
  obtain ⟨hMc, hMne, hMi⟩ := hM.prop
  refine ⟨⟨M, fun g y hy => hMi g y hy⟩, hMc, hMne, ⟨fun z y => ?_⟩⟩
  -- the closure of an orbit is all of `M`
  have h1 : closure (MulAction.orbit Γ (z : Y)) ∈ S := by
    refine ⟨isClosed_closure, ⟨z, subset_closure (MulAction.mem_orbit_self _)⟩, fun g y hy => ?_⟩
    refine map_mem_closure (continuous_const_smul g) hy ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨g * h, mul_smul g h (z : Y)⟩
  have h2 : closure (MulAction.orbit Γ (z : Y)) ⊆ M := by
    refine closure_minimal ?_ hMc
    rintro _ ⟨g, rfl⟩
    exact hMi g _ z.2
  have h3 : M ⊆ closure (MulAction.orbit Γ (z : Y)) := hM.le_of_le h1 h2
  rw [closure_subtype]
  have h4 : ((↑) '' MulAction.orbit Γ z : Set Y) = MulAction.orbit Γ (z : Y) := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • z, ⟨g, rfl⟩, rfl⟩
  rw [h4]
  exact h3 y.2

/-- **A minimal compact extension of a Cantor space is a Cantor space.** An isolated point would make the
space discrete by minimality, and so finite. -/
theorem isCantor_of_isMinimal [CompactSpace Y] [MetrizableSpace Y] [ZeroDimensionalSpace Y]
    [Nonempty Y] [MulAction.IsMinimal Γ Y] {X : Type*} [TopologicalSpace X] [IsCantor X]
    {f : Y → X} (hf : Function.Surjective f) : IsCantor Y where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton y hy := by
    have h1 : ∀ y' : Y, IsOpen ({y'} : Set Y) := by
      intro y'
      obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (MulAction.dense_orbit Γ y').exists_mem_open hy ⟨y, rfl⟩
      have e : (fun z : Y => g • z) ⁻¹' {y} = {y'} := by
        ext z
        constructor
        · exact fun hz => MulAction.injective g (Eq.trans hz (Eq.symm hg))
        · rintro rfl
          exact hg
      rw [← e]
      exact hy.preimage (continuous_const_smul g)
    haveI : DiscreteTopology Y := discreteTopology_iff_isOpen_singleton.2 h1
    haveI : Finite Y := finite_of_compact_of_discrete
    haveI : Finite X := Finite.of_surjective f hf
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact IsCantor.not_isOpen_singleton x (isOpen_discrete _)

/-- A continuous equivariant map from a nonempty compact space to a minimal Hausdorff space is
surjective. -/
theorem surjective_of_isMinimal [CompactSpace Y] [Nonempty Y] {X : Type*} [TopologicalSpace X]
    [T2Space X] [MulAction Γ X] [ContinuousConstSMul Γ X] [MulAction.IsMinimal Γ X] {f : Y → X}
    (hf : Continuous f) (hfs : ∀ (g : Γ) y, f (g • y) = g • f y) : Function.Surjective f := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  intro x
  refine closure_minimal ?_ (isCompact_range hf).isClosed (MulAction.dense_orbit Γ (f y) x)
  rintro _ ⟨g, rfl⟩
  exact ⟨g • y, hfs g y⟩

end MinimalSubset

/-! ### Encoding an arbitrary solution -/

/-- **Encoding an arbitrary solution** (proof of Theorem 9.1). The group acts on a set `D`, and `j` is an
equivariant map from `D` to `X` with dense image. Arbitrary subsets of `D` that solve the lifted system
give a clopen solution on a compact metrizable zero-dimensional extension of `X`. The map `s` sends a
point of `D` to its encoding. -/
theorem exists_extension_of_solution {Γ : Type u} {X : Type v} {N : Type w} {D K : Type*} [Group Γ]
    [Countable Γ] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [MulAction Γ D] [Countable N] {𝓢 : System Γ K N}
    {c : K → Set X} (hc : ∀ k, IsClopen (c k)) {j : D →[Γ] X} (hj : DenseRange j) {B : N → Set D}
    (h : Solves 𝓢 (fun k => j ⁻¹' c k) B) :
    ∃ (Y : Type (max u v w)) (_ : TopologicalSpace Y) (_ : MulAction Γ Y)
      (_ : ContinuousConstSMul Γ Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : ZeroDimensionalSpace Y) (π : Y → X) (s : D → Y), IsExtension Γ π ∧
        (DenseRange s ∧ (∀ (g : Γ) d, s (g • d) = g • s d) ∧ ∀ d, π (s d) = j d) ∧
        ∃ Q : N → Set Y, (∀ n, IsClopen (Q n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) Q :=
  ⟨CodeSpace j B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, CodeSpace.proj, CodeSpace.lift j B, CodeSpace.isExtension hj,
    ⟨CodeSpace.denseRange_lift, CodeSpace.lift_smul, fun _ => rfl⟩, CodeSpace.coord,
    CodeSpace.isClopen_coord, CodeSpace.solves_coord hc h⟩

/-! ### The category argument -/

/-- In a Baire space, for countably many open sets `V i`, there is a dense `G_δ` whose points lie in
`V i` whenever they lie in the closure of `V i`. -/
theorem exists_generic {T ι : Type*} [TopologicalSpace T] [BaireSpace T] [Countable ι]
    {V : ι → Set T} (hV : ∀ i, IsOpen (V i)) :
    ∃ 𝒢 : Set T, IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ t ∈ 𝒢, ∀ i, t ∈ closure (V i) → t ∈ V i := by
  have h1 : ∀ i, IsOpen (V i ∪ (closure (V i))ᶜ) := fun i =>
    (hV i).union isClosed_closure.isOpen_compl
  refine ⟨⋂ i, (V i ∪ (closure (V i))ᶜ), IsGδ.iInter_of_isOpen h1,
    dense_iInter_of_isOpen h1 fun i => ?_, fun t ht i hi => ?_⟩
  · intro t
    by_cases ht : t ∈ closure (V i)
    · exact closure_mono Set.subset_union_left ht
    · exact subset_closure (Or.inr ht)
  · exact (Set.mem_iInter.1 ht i).resolve_right fun h => h hi

/-! ### Theorem 9.1 -/

/-- **The property in Theorem 9.1**, for an action `α` on `X`. Let the group act on a set `Ω` without a
topology, and let `j` be an equivariant map from `Ω` to `X` with dense image. If a finite system with clopen
constants on `X` has a solution by arbitrary subsets of `Ω`, it has a clopen solution on `X`. -/
def Act.SolutionsSuffice {Γ X : Type*} [Group Γ] [TopologicalSpace X] (α : Act Γ X) : Prop :=
  ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set X), (∀ i, IsClopen (c i)) →
    ∀ (Ω : Type w) [MulAction Γ Ω] (j : Ω →[Γ] α.Space), DenseRange j →
      (∃ P : Fin n → Set Ω, Solves 𝓢 (fun i => j ⁻¹' c i) P) → α.Solvable 𝓢 c

/-- **The property for extensions.** A finite system with clopen constants on `X` has a clopen solution on `X`
if it has one on some compact metrizable zero-dimensional extension. -/
def Act.ExtensionsSuffice {Γ X : Type*} [Group Γ] [TopologicalSpace X] (α : Act Γ X) : Prop :=
  ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set X), (∀ i, IsClopen (c i)) →
    ∀ (Y : Type w) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [ZeroDimensionalSpace Y]
      [MulAction Γ Y] [ContinuousConstSMul Γ Y] (π : Y → α.Space), IsExtension Γ π →
      (∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π ⁻¹' c i) P) →
      α.Solvable 𝓢 c

/-- **The property for `Ω = X`.** A finite system with clopen constants has a clopen solution if it has a
solution by arbitrary subsets of `X`. -/
def Act.SetsSuffice {Γ X : Type*} [Group Γ] [TopologicalSpace X] (α : Act Γ X) : Prop :=
  ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set X), (∀ i, IsClopen (c i)) →
    (∃ P : Fin n → Set α.Space, Solves (Z := α.Space) 𝓢 c P) → α.Solvable 𝓢 c

section Main

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [IsCantor X]

/-- **The extensions may be taken in the lowest universe.** The product of `Y` with a Cantor space is a
Cantor space, and so it is homeomorphic to `{0,1}^ℕ`. -/
theorem Act.ExtensionsSuffice.of_type {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) :
    Act.ExtensionsSuffice.{w} α := by
  intro k n 𝓢 c hc Y _ _ _ _ _ _ π hπ hsol
  obtain ⟨P, hP, hs⟩ := hsol
  haveI : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty α.Space)
    obtain ⟨y, _⟩ := hπ.surjective x
    exact ⟨y⟩
  obtain ⟨b⟩ := nonempty_homeomorph (Y × TrivialCantor) (ℕ → Bool)
  let β : Act Γ (ℕ → Bool) := Act.conj b
  let f : β.Space → Y := fun z => (b.symm z).1
  have hf : Continuous f := continuous_fst.comp b.symm.continuous
  have hfs : ∀ (g : Γ) z, f (g • z) = g • f z := fun g z =>
    congrArg Prod.fst (Act.conj_symm_smul b g z)
  exact h k n 𝓢 c hc β.Space (fun z => π (f z))
    ⟨hπ.continuous.comp hf, hπ.surjective.comp (Prod.fst_surjective.comp b.symm.surjective),
      fun g z => (congrArg π (hfs g z)).trans (hπ.map_smul g (f z))⟩
    ⟨fun i => f ⁻¹' P i, fun i => (hP i).preimage hf, hs.preimage hfs⟩

/-- **From extensions to arbitrary sets.** Let the group act on a set `D` without a topology, and let `j` be
an equivariant map from `D` to `X` with dense image. If arbitrary subsets of `D` solve the lifted system, it
has a clopen solution on `X`. -/
theorem Act.ExtensionsSuffice.of_dense [Countable Γ] {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α)
    {K N : Type*} [Finite K] [Finite N] {𝓢 : System Γ K N} {c : K → Set X}
    (hc : ∀ k, IsClopen (c k)) {D : Type*} [MulAction Γ D] {j : D →[Γ] α.Space} (hj : DenseRange j)
    {B : N → Set D} (hB : Solves 𝓢 (fun k => j ⁻¹' c k) B) : α.Solvable 𝓢 c := by
  -- number the constants and the unknowns
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  obtain ⟨n, ⟨e'⟩⟩ := Finite.exists_equiv_fin N
  have hc' : ∀ i, IsClopen (X := α.Space) (c (e.symm i)) := fun i => hc _
  have h1 : Solves (𝓢.map e e') (fun i => j ⁻¹' c (e.symm i)) fun i => B (e'.symm i) := by
    rw [solves_map]
    simpa only [Equiv.symm_apply_apply] using hB
  obtain ⟨Y, _, _, _, _, _, _, π, _, hπ, _, hQ⟩ := exists_extension_of_solution hc' hj h1
  obtain ⟨P, hP, hs⟩ := h.of_type k n _ _ (fun i => hc _) Y π hπ hQ
  refine ⟨fun n => P (e' n), fun n => hP _, ?_⟩
  have h2 := solves_map.1 hs
  simpa only [Equiv.symm_apply_apply] using h2

/-- The property for extensions implies the property in Theorem 9.1, for sets `Ω` in every universe. -/
theorem Act.ExtensionsSuffice.solutionsSuffice [Countable Γ] {α : Act Γ X}
    (h : Act.ExtensionsSuffice.{0} α) : Act.SolutionsSuffice.{w} α := by
  rintro k n 𝓢 c hc Ω _ j hj ⟨P, hP⟩
  exact h.of_dense hc hj hP

/-- **The two forms of the property are equivalent.** -/
theorem Act.solutionsSuffice_iff [Countable Γ] {α : Act Γ X} :
    Act.SolutionsSuffice.{0} α ↔ Act.ExtensionsSuffice.{0} α := by
  refine ⟨?_, fun h => h.solutionsSuffice⟩
  rintro h k n 𝓢 c hc Y _ _ _ _ _ _ π hπ ⟨P, _, hP⟩
  exact h k n 𝓢 c hc Y ⟨π, hπ.map_smul⟩ hπ.surjective.denseRange ⟨P, hP⟩

/-- For `Ω = X` arbitrary subsets of `X` suffice. -/
theorem Act.ExtensionsSuffice.setsSuffice [Countable Γ] {α : Act Γ X}
    (h : Act.ExtensionsSuffice.{0} α) : α.SetsSuffice := by
  rintro k n 𝓢 c hc ⟨P, hP⟩
  exact h.of_dense hc (j := (MulActionHom.id Γ : α.Space →[Γ] α.Space))
    Function.surjective_id.denseRange hP

/-- **The category argument** for a space `T` of actions. For the actions in some dense `G_δ` a system has
a clopen solution as soon as the action is a limit of actions in `T` for which it has one. -/
theorem exists_generic_actions [Countable Γ] {T : Type*} [TopologicalSpace T] [BaireSpace T]
    {ρ : T → Act Γ X} (hρ : Continuous ρ) : ∃ 𝒢 : Set T, IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ t ∈ 𝒢,
      ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set X), (∀ i, IsClopen (c i)) →
        t ∈ closure {t | (ρ t).Solvable 𝓢 c} → (ρ t).Solvable 𝓢 c := by
  haveI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_generic
    (V := fun σ : Σ k n : ℕ, System Γ (Fin k) (Fin n) × (Fin k → Clopens X) =>
      {t | (ρ t).Solvable σ.2.2.1 fun i => (σ.2.2.2 i : Set X)})
    fun σ => (Act.isOpen_solvable σ.2.2.1 fun i => (σ.2.2.2 i).isClopen).preimage hρ
  exact ⟨𝒢, h1, h2, fun t ht k n 𝓢 c hc => h3 t ht ⟨k, n, 𝓢, fun i => ⟨c i, hc i⟩⟩⟩

/-- **The approximation step for all actions** (proof of Theorem 9.1). If the system has a clopen solution
on an extension, the action is a limit of actions with a clopen solution on `X`. -/
theorem mem_closure_of_extension (α : Act Γ X) {k n : ℕ} {𝓢 : System Γ (Fin k) (Fin n)}
    {c : Fin k → Set X} (hc : ∀ i, IsClopen (c i)) {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MetrizableSpace Y] [ZeroDimensionalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
    {π : Y → α.Space} (hπ : IsExtension Γ π)
    (h : ∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π ⁻¹' c i) P) :
    α ∈ closure {β : Act Γ X | β.Solvable 𝓢 c} := by
  haveI : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty α.Space)
    obtain ⟨y, _⟩ := hπ.surjective x
    exact ⟨y⟩
  -- the product with a Cantor space on which the group acts trivially
  have hfst : IsExtension Γ (fun y : Y × TrivialCantor => π y.1) :=
    ⟨hπ.continuous.comp continuous_fst, hπ.surjective.comp Prod.fst_surjective,
      fun g y => hπ.map_smul g y.1⟩
  obtain ⟨P, hP, h⟩ := h
  exact mem_closure_solvable (ρ := fun β : Act Γ X => β) IsInducing.id α hfst hc
    ⟨fun i => Prod.fst ⁻¹' P i, fun i => (hP i).preimage continuous_fst,
      h.preimage (s := (Prod.fst : Y × TrivialCantor → Y)) fun _ _ => rfl⟩ fun b => ⟨_, rfl⟩

/-- **The approximation step for minimal actions** (proof of Theorem 9.1). If the system has a clopen
solution on an extension, the minimal action is a limit of minimal actions with a clopen solution. -/
theorem mem_closure_of_extension_minimal (α : minimalActions Γ X) {k n : ℕ}
    {𝓢 : System Γ (Fin k) (Fin n)} {c : Fin k → Set X} (hc : ∀ i, IsClopen (c i)) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [ZeroDimensionalSpace Y] [MulAction Γ Y]
    [ContinuousConstSMul Γ Y] {π : Y → (α : Act Γ X).Space} (hπ : IsExtension Γ π)
    (h : ∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π ⁻¹' c i) P) :
    α ∈ closure {β : minimalActions Γ X | (β : Act Γ X).Solvable 𝓢 c} := by
  haveI : MulAction.IsMinimal Γ (α : Act Γ X).Space := α.2
  haveI : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (α : Act Γ X).Space)
    obtain ⟨y, _⟩ := hπ.surjective x
    exact ⟨y⟩
  -- a minimal nonempty closed invariant subset
  obtain ⟨Z, hZ, hZne, hZm⟩ := exists_minimal_subset (Γ := Γ) (Y := Y)
  haveI : Nonempty Z := hZne.to_subtype
  haveI : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  haveI : MetrizableSpace Z := IsEmbedding.subtypeVal.metrizableSpace
  have hcont : Continuous fun z : Z => π z := hπ.continuous.comp continuous_subtype_val
  have hsmul : ∀ (g : Γ) (z : Z), π ((g • z : Z) : Y) = g • π z := fun g z => hπ.map_smul g z
  have hsurj : Function.Surjective fun z : Z => π z := surjective_of_isMinimal hcont hsmul
  haveI : IsCantor Z := isCantor_of_isMinimal (Γ := Γ) hsurj
  obtain ⟨P, hP, h⟩ := h
  exact mem_closure_solvable (ρ := fun β : minimalActions Γ X => (β : Act Γ X))
    IsInducing.subtypeVal α (π := fun z : Z => π z) ⟨hcont, hsurj, hsmul⟩ hc
    ⟨fun i => Subtype.val ⁻¹' P i, fun i => (hP i).preimage continuous_subtype_val,
      h.preimage (s := (Subtype.val : Z → Y)) fun _ _ => rfl⟩
    fun b => ⟨⟨Act.conj b, Act.isMinimal_conj b⟩, rfl⟩

/-- **Theorem 9.1 (generic actions), for the space of all actions.** A countable group acts on a Cantor
space `X`. In the space of actions there is a dense `G_δ` of actions for which the following holds
simultaneously for every finite system with clopen constants. If the system has a solution by arbitrary
subsets of a set `Ω`, on which the group acts and which has an equivariant map to `X` with dense image, then
it has a clopen solution on `X`. This is `Act.SolutionsSuffice`.

The equivalent property `Act.ExtensionsSuffice.{0}` does not mention the universe of `Ω`. So the same `G_δ`
works for all universes. -/
theorem theorem91 [Countable Γ] : ∃ 𝒢 : Set (Act Γ X), IsGδ 𝒢 ∧ Dense 𝒢 ∧
    ∀ α ∈ 𝒢, Act.ExtensionsSuffice.{0} α ∧ Act.SolutionsSuffice.{w} α := by
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_generic_actions (ρ := fun β : Act Γ X => β) continuous_id
  refine ⟨𝒢, h1, h2, fun α hα => ?_⟩
  have h : Act.ExtensionsSuffice.{0} α := fun k n 𝓢 c hc Y _ _ _ _ _ _ π hπ h =>
    h3 α hα k n 𝓢 c hc (mem_closure_of_extension α hc hπ h)
  exact ⟨h, h.solutionsSuffice⟩

/-- **Theorem 9.1 (generic actions), for the space of minimal actions.** -/
theorem theorem91_minimal [Countable Γ] : ∃ 𝒢 : Set (minimalActions Γ X), IsGδ 𝒢 ∧ Dense 𝒢 ∧
    ∀ α ∈ 𝒢, Act.ExtensionsSuffice.{0} (α : Act Γ X) ∧ Act.SolutionsSuffice.{w} (α : Act Γ X) := by
  obtain ⟨𝒢, h1, h2, h3⟩ :=
    exists_generic_actions (ρ := fun β : minimalActions Γ X => (β : Act Γ X)) continuous_subtype_val
  refine ⟨𝒢, h1, h2, fun α hα => ?_⟩
  have h : Act.ExtensionsSuffice.{0} (α : Act Γ X) := fun k n 𝓢 c hc Y _ _ _ _ _ _ π hπ h =>
    h3 α hα k n 𝓢 c hc (mem_closure_of_extension_minimal α hc hπ h)
  exact ⟨h, h.solutionsSuffice⟩

end Main

end Paper1
