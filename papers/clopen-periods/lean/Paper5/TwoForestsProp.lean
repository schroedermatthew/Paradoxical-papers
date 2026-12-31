import Paper5.TwoForestsSite
import Paper5.ExactModels

/-!
# Two forests from an action with no invariant probability (Proposition 9)

Each family is encoded by an endpoint for each vertex and each label.
Injectivity of the joint map excludes multiple incoming arrows, including
parallel arrows. A finite induced subgraph has a vertex with no outgoing
arrow inside it, so this vertex has at most one incidence. This excludes
every undirected cycle, including a loop or two opposite arrows.
-/

noncomputable section
namespace Paper5.Arrows
open Classical TopologicalSpace

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {n k : ℕ}

/-- Family of forests on the two disjoint blocks of n and n+1 layers.
The endpoints at the identity have finite range by compactness. -/
structure Family (Γ Z : Type) [Group Γ] [TopologicalSpace Z] [MulAction Γ Z] (n k : ℕ) where
  edge : Z → Site Γ (Levels n) → Fin (k+1) → Site Γ (Levels n)
  lc : ∀ v c, IsLocallyConstant fun z => edge z v c
  eqv : ∀ (g : Γ) z v c, edge (g • z) (g • v) c = g • edge z v c
  inj : ∀ z v w c d, edge z v c = edge z w d → v = w ∧ c = d
  leaf : ∀ z (s : Finset (Site Γ (Levels n))), s.Nonempty →
    ∃ v ∈ s, ∀ c, edge z v c ∉ s
  block : ∀ z v c, side (edge z v c).layer = side v.layer

omit [ContinuousConstSMul Γ X] in
theorem Family.finite_orbits [CompactSpace X] (A : Family Γ X n k) :
    ∃ T : Set (Site Γ (Levels n)), T.Finite ∧ ∀ x v c, v.pos⁻¹ • A.edge x v c ∈ T := by
  let R := fun l c => Set.range fun x => A.edge x ⟨1,l⟩ c
  refine ⟨⋃ l, ⋃ c, R l c, Set.finite_iUnion fun l => Set.finite_iUnion fun c =>
    (A.lc _ _).range_finite,fun x v c => ?_⟩
  rw [← A.eqv]
  have h : v.pos⁻¹ • v = Site.mk 1 v.layer := by
    change Site.mk (v.pos⁻¹ * v.pos) v.layer = _
    rw [inv_mul_cancel]
  rw [h]
  exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_,_,rfl⟩⟩

def Net.family (D : Net Γ X (Site Γ (Levels n)) (Fin (k+1))) (hd : Respects D) :
    Family Γ D.Choices n k where
  edge z v c := D.edge z.val.1 v (z.val.2 v) c
  lc v c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have b : IsLocallyConstant fun y : D.Choices => y.val.2 v :=
      by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro y
        have h : Continuous fun t : D.Choices => t.val.2 v :=
          (continuous_apply v).comp (continuous_snd.comp continuous_subtypeVal)
        exact ((isOpen_discrete ({y.val.2 v} : Set Bool)).preimage h).mem_nhds (x := y) rfl
    filter_upwards [b.eventually_eq z, ((D.lc v (z.val.2 v) c).comp_continuous
      D.proj.continuous).eventually_eq z] with y hy eq
    rw [hy]
    exact eq
  eqv g z v c := by
    change D.edge (g • z.val.1) (g • v) (z.val.2 (g⁻¹ • g • v)) c = _
    rw [inv_smul_smul,D.eqv]
  inj z v w c d h := ⟨(D.inj _ _ _ _ _ _ _ h).1,(D.inj _ _ _ _ _ _ _ h).2.2⟩
  leaf := D.leaf
  block := fun _ _ _ => hd _ _ _ _

variable (Γ) [Countable Γ]

/-- The base may be taken with all stabilizer elements of finite order.
The index type of the auxiliary product can be empty. -/
theorem base (hg : ¬Paper1.IsAmenable Γ) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : Nonempty U) (_ : CompactSpace U)
      (_ : MetrizableSpace U) (_ : ZeroDimensionalSpace U)
      (_ : MulAction Γ U) (_ : ContinuousConstSMul Γ U),
      Nonempty (Charge Γ U ℤ) ∧ ¬HasInvariantProbability Γ U ∧
      (∀ g : Γ, ∀ u : U, g • u = u → IsOfFinOrder g) ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ U) := by
  obtain ⟨W,_,_,_,_,_,_,_,⟨ν⟩,hw⟩ := proposition6 Γ hg
  obtain ⟨T,_,_,_,_,_,_,_,⟨μ⟩,ha⟩ := extra (Γ := Γ)
  let I := {g : Γ // ¬IsOfFinOrder g}
  let M := fun i : I => Moving.infiniteModel (R := ℤ) i.val i.property
  let Z := fun i : I => Coind (Subgroup.zpowers i.val) (M i).V
  let hμ (i : I) : Charge Γ (Z i) ℤ := Coind.chargeValue (M i).charge
  let ρ := Charge.productValue hμ
  refine ⟨(W × T) × (∀ i, Z i),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨(ν.withIntegerFactor μ).withIntegerFactor ρ⟩,?_,?_,?_⟩
  · exact fun h => hw (h.push ⟨fun x => x.1.1,continuous_fst.comp continuous_fst⟩ fun _ _ => rfl)
  · intro g v h
    by_contra hn
    let i : I := ⟨g,hn⟩
    have e : g • v.2 i = v.2 i := congrFun (congrArg Prod.snd h) i
    exact (M i).moves (Coind.eval (v.2 i))
      ((Coind.eval_smul (Moving.generator g) (v.2 i)).symm.trans (congrArg Coind.eval e))
  · exact fun h => (ha h).lift ⟨fun x => x.1.2,continuous_snd.comp continuous_fst⟩ fun _ _ => rfl

variable {Γ}

omit [Countable Γ] [ContinuousConstSMul Γ X] in
theorem Net.nonempty {V C : Type} [MulAction Γ V] [Nonempty X]
    (D : Net Γ X V C) : Nonempty D.Choices := by
  let x : X := Classical.arbitrary X
  by_contra bad
  have h := valuation (D.inj x) (fun _ : Unit => ∅) (fun _ => 1)
    (fun β hb => (bad ⟨⟨(x,β),hb⟩⟩).elim)
  simp [moment,Clear] at h

/-- Proposition 9. The two blocks are disjoint, the number n is
independent of k, and the exact-group clause holds on the common base. -/
theorem proposition9 (hg : ¬Paper1.IsAmenable Γ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (U : Type) (_ : TopologicalSpace U) (_ : Nonempty U)
      (_ : CompactSpace U) (_ : MetrizableSpace U) (_ : ZeroDimensionalSpace U)
      (_ : MulAction Γ U) (_ : ContinuousConstSMul Γ U),
      Nonempty (Charge Γ U ℤ) ∧ (∀ g : Γ, ∀ u : U, g • u = u → IsOfFinOrder g) ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ U) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : Nonempty Z) (_ : CompactSpace Z)
          (_ : MetrizableSpace Z) (_ : ZeroDimensionalSpace Z)
          (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
          Nonempty (Charge Γ Z ℤ) ∧ (∃ π : C(Z,U), ∀ (g : Γ) z, π (g • z) = g • π z) ∧
          Nonempty (Family Γ Z n k) := by
  obtain ⟨U,_,_,_,_,_,_,_,⟨μ⟩,hp,hf,ha⟩ := base Γ hg
  obtain ⟨n,hn,pack⟩ := large hp
  refine ⟨n,hn,U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨μ⟩,hf,ha,fun k _ => ?_⟩
  obtain ⟨D,hd⟩ := pair pack (Fin (k+1))
  let _ : MetrizableSpace D.Choices := (Topology.IsEmbedding.subtypeVal
    (p := fun p : U × (Site Γ (Levels n) → Bool) => Permitted (D.edge p.1) p.2)).metrizableSpace
  exact ⟨D.Choices,inferInstance,D.nonempty,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨D.lift μ⟩,⟨D.proj,fun _ _ => rfl⟩,⟨D.family hd⟩⟩

end Paper5.Arrows
