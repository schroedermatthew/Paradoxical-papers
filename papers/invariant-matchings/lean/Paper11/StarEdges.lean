import Paper11.Attach
import Paper11.JoinEdges
import Paper11.StarCharges
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Paper 11: the arms (Sections 10.1 and 10.2)

The inherited edges act on every slice of the product. The first arm of each center is fixed. The other arms are swaps that carry the charges of Section 10.1. The space of all
choices is nonempty and completely metrizable, and the choices that give a forest are dense.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

/-- A system on a space acts on every slice of a product. -/
def Sys.slab {I W : Type*} (M : Sys I W) (Z : Type*) : Sys I (W × Z) where
  act i := M.act i ×ˢ univ
  t i := Prod.map (M.t i) id
  inv i := ⟨fun x => Prod.ext ((M.inv i).invol x.1) rfl, fun x hx => ⟨(M.inv i).maps x.1 hx.1, mem_univ _⟩,
    fun x hx => Prod.ext ((M.inv i).off x.1 fun h => hx ⟨h, mem_univ _⟩) rfl⟩

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The first arms: the copy maps from the centers to the layers. -/
def first (e : Bool) : X.Ctr e → X.V := X.la e ∘ Subtype.val

theorem emb_first (e : Bool) : ClopenEmb (X.first e) := (X.emb_la e).comp (X.emb_val e)

theorem range_first (e : Bool) : range (X.first e) = X.la e '' X.arm e 0 := by rw [first, range_comp, Subtype.range_coe]

theorem ce_ne_la (e e' : Bool) (c : X.Ctr e) (x : X.Cell) : X.ce e c ≠ X.la e' x := X.ce_ne_up e c _

/-- **The fixed edges**: the inherited edges and the first arms. -/
noncomputable def base : Sys (NN p ⊕ Bool) X.V where
  act
    | .inl i => X.up '' (X.J.sys.slab Cube).act i
    | .inr e => range (X.ce e) ∪ range (X.first e)
  t
    | .inl i => extendBy X.up ((X.J.sys.slab Cube).t i)
    | .inr e => link (X.ce e) (X.first e)
  inv
    | .inl i => isInv_extendBy X.emb_up.inj ((X.J.sys.slab Cube).inv i)
    | .inr e => isInv_link (X.emb_ce e).inj (X.emb_first e).inj fun c _ => X.ce_ne_la e e c _

theorem top_slab {I W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z] {M : Sys I W} (hM : M.Top) : (M.slab Z).Top :=
  ⟨fun i => (hM.clopen i).prod isClopen_univ, fun i => (hM.cont i).prodMap continuous_id⟩

theorem top_base : X.base.Top where
  clopen
    | .inl i => X.emb_up.isClopen_image ((top_slab X.J.top).clopen i)
    | .inr e => (X.emb_ce e).isClopen_range.union (X.emb_first e).isClopen_range
  cont
    | .inl i => continuous_extendBy X.emb_up ((top_slab X.J.top).cont i)
    | .inr e => (isSwap_link (X.emb_ce e) (X.emb_first e) fun c _ => X.ce_ne_la e e c _).cont

theorem base_up (i : NN p) (y : X.S.Y) (ω : Cube) : X.base.t (.inl i) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) := extendBy_apply X.emb_up.inj _ _

theorem base_act_up {i : NN p} {y : X.S.Y} {ω : Cube} : X.up (y, ω) ∈ X.base.act (.inl i) ↔ y ∈ X.J.sys.act i := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain rfl := X.emb_up.inj h
    exact hv.1
  · exact fun h => ⟨(y, ω), ⟨h, mem_univ _⟩, rfl⟩

theorem base_act_ce {i : NN p} {e : Bool} {c : X.Ctr e} : X.ce e c ∉ X.base.act (.inl i) := fun ⟨_, _, h⟩ => X.ce_ne_up e c _ h.symm

theorem base_first (e : Bool) (c : X.Ctr e) : X.base.t (.inr e) (X.ce e c) = X.first e c := link_left (X.emb_ce e).inj c
theorem base_first' (e : Bool) (c : X.Ctr e) : X.base.t (.inr e) (X.first e c) = X.ce e c :=
  link_right (X.emb_first e).inj (fun c _ => X.ce_ne_la e e c _) c

/-- **The product forest with the first arms is a forest**, since the first arms add leaves. -/
theorem forest_base : X.base.Forest := by
  let L : Set X.V := {v | ∃ e c, v = X.ce e c}
  have hLup : ∀ y, X.up y ∉ L := fun y ⟨e, c, h⟩ => X.ce_ne_up e c y h.symm
  let A : Set (NN p ⊕ Bool) := {i | ∃ e, i = .inr e}
  have hA : ∀ {i}, i ∉ A → ∃ i', i = .inl i' := fun {i} hi => by
    rcases i with i | e
    · exact ⟨i, rfl⟩
    · exact absurd ⟨e, rfl⟩ hi
  refine Sys.Forest.attach (S := A) (L := L) (id : X.V → X.V) ?_ ?_ (fun i hi x hx hxL => ?_) ?_ ?_
  · -- the inherited edges
    let g : X.V → X.S.Y := fun v => match v with
      | ⟨none, y⟩ => y.1
      | ⟨some _, _⟩ => X.S.kk false (0, X.S.p₀)
    refine X.J.forest'.pullback g (fun | .inl i => i | .inr _ => .inr .al) (fun i j hij h => ?_) (fun i x hx => ?_) fun i x hx => ?_
    · by_cases hi : i ∈ Aᶜ
      · by_cases hj : j ∈ Aᶜ
        · obtain ⟨i', rfl⟩ := hA hi
          obtain ⟨j', rfl⟩ := hA hj
          exact absurd (congrArg Sum.inl h) hij
        · rw [Sys.only_act_of_notMem hj]; exact disjoint_empty _
      · rw [Sys.only_act_of_notMem hi]; exact empty_disjoint _
    · by_cases hi : i ∈ Aᶜ
      · obtain ⟨i', rfl⟩ := hA hi
        rw [Sys.only_act hi] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hy.1
      · rw [Sys.only_act_of_notMem hi] at hx; exact hx.elim
    · by_cases hi : i ∈ Aᶜ
      · obtain ⟨i', rfl⟩ := hA hi
        rw [Sys.only_act hi] at hx
        obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hx
        rw [Sys.only_t hi, base_up]; rfl
      · rw [Sys.only_act_of_notMem hi] at hx; exact hx.elim
  · intro i hi x hx
    obtain ⟨i', rfl⟩ := hA hi
    obtain ⟨⟨y, ω⟩, hy, rfl⟩ := hx
    rw [base_up]
    exact ⟨fun h => absurd h (hLup _), fun h => absurd h (hLup _)⟩
  · obtain ⟨i', rfl⟩ := hA hi
    obtain ⟨y, hy, rfl⟩ := hx
    exact absurd hxL (hLup _)
  · rintro _ ⟨e, rfl⟩ x (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [base_first]
      exact ⟨fun h => absurd h (hLup _), fun h => absurd ⟨e, c, rfl⟩ h⟩
    · rw [base_first']
      exact ⟨fun _ => hLup _, fun _ => ⟨e, c, rfl⟩⟩
  · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ x hx y hy hxL hyL h
    obtain rfl : x = y := h
    rcases hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases hy with ⟨c', h'⟩ | ⟨c', h'⟩
      · obtain rfl : e' = e := Option.some.inj (congrArg Sigma.fst h')
        exact ⟨rfl, rfl⟩
      · exact absurd h'.symm (X.ce_ne_la e e' c _)
    · exact absurd hxL (hLup _)

/-! ### The space of all choices -/

/-- The names of the arms that are not fixed. -/
abbrev Later (p : Par) := Bool × {j : Fin p.d // j ≠ 0}

/-- The centers of an arm. -/
def src (v : Later p) : Set X.V := range (X.ce v.1)
/-- The ends of an arm. -/
def tgt (v : Later p) : Set X.V := X.la v.1 '' X.arm v.1 v.2

theorem isClopen_src (v : Later p) : IsClopen (X.src v) := (X.emb_ce v.1).isClopen_range
theorem isClopen_tgt (v : Later p) : IsClopen (X.tgt v) := (X.emb_la v.1).isClopen_image (X.isClopen_arm _ _)
theorem disjoint_arm (v : Later p) : Disjoint (X.src v) (X.tgt v) := disjoint_left.2 fun _ ⟨c, hc⟩ ⟨x, _, hx⟩ => X.ce_ne_la v.1 v.1 c x (hc.trans hx.symm)

/-- **The space of the maps of an arm**: they carry the adjusted charge of the centers. -/
noncomputable abbrev ArmSpace (v : Later p) : Set C(X.V, X.V) := SwapSpace (X.val (X.shift v.1 v.2)) (X.val 0) (X.src v) (X.tgt v)

/-- **The space of all choices.** -/
abbrev Choices := ∀ v : Later p, X.ArmSpace v

instance : TopologicalSpace.MetrizableSpace X.V := TopologicalSpace.metrizableSpace_of_t3_secondCountable _

theorem nonempty_armSpace (v : Later p) : (X.ArmSpace v).Nonempty := by
  obtain ⟨σ, h1, h2⟩ := exists_swap (X.isClopen_src v) (X.isClopen_tgt v) (X.disjoint_arm v) ((X.fillsOn_val (X.shift v.1 v.2)).mono (subset_univ _))
    ((X.fillsOn_val 0).mono (subset_univ _)) (X.total_eq v.1 v.2)
  exact ⟨⟨σ, h1.cont⟩, h1, h2⟩

instance (v : Later p) : TopologicalSpace.IsCompletelyMetrizableSpace (X.ArmSpace v) := isCompletelyMetrizable_swapSpace (X.isClopen_src v).1 (X.isClopen_tgt v).1

/-- The space of all choices is nonempty and completely metrizable (Section 10.1). -/
theorem choices_space : Nonempty X.Choices ∧ TopologicalSpace.IsCompletelyMetrizableSpace X.Choices := ⟨⟨fun v => ⟨_, (X.nonempty_armSpace v).choose_spec⟩⟩, inferInstance⟩

/-- **The edges for a choice of the arms.** -/
noncomputable def sys (θ : X.Choices) : Sys ((NN p ⊕ Bool) ⊕ Later p) X.V := X.base.sum (Sys.ofSwaps θ)

theorem top_sys (θ : X.Choices) : (X.sys θ).Top := X.top_base.sum (Sys.top_ofSwaps X.isClopen_src X.isClopen_tgt θ)

theorem isOpen_noCyc (m : ℕ) : IsOpen {θ : X.Choices | (X.sys θ).NoCyc m} := isOpen_family_noCyc X.top_base X.isClopen_src X.isClopen_tgt m

/-- **The choices that give a forest** form a dense set (Section 10.2), and this set is a countable intersection of open sets. -/
theorem dense_forest : Dense {θ : X.Choices | (X.sys θ).Forest} :=
  dense_family X.top_base X.forest_base X.isClopen_src X.isClopen_tgt X.disjoint_arm (fun _ => (X.fillsOn_val _).mono (subset_univ _)) fun _ => (X.fillsOn_val 0).mono (subset_univ _)

theorem dense_noCyc (m : ℕ) : Dense {θ : X.Choices | (X.sys θ).NoCyc m} := X.dense_forest.mono fun _ h => Sys.forest_iff.1 h m

end Star

end Paper11
