import NilpotentQuotients.Centers
import SolvableProof.Names

/-! # Names and charts

The charts of Section 3.2. A name on `J` with `q` values is a map from `J` to `Fin q`
(`Charts.Name`), and `J` acts on names by `(g • z) v = z (v * g)`. `charts` passes from the rule in
Lemma 6 to a chart. -/

noncomputable section
namespace NilpotentQuotients
open scoped Classical Pointwise
open SolvableHyperfinite.Charts (Name Valid)

/-- A chart for the names on `J` with the tests `T` (Section 3.2). For the type `i` it has `c i`
indices, the moves `P i` and the representatives `R i`. The set of subgroups is `M`. All finite sets
of the chart lie in the subgroup `H`. A name `z` with `q` values is valid if it is constant on the
cosets of `K` and differs at `v` and `s*v` for each `s` in `T` that moves the coset of `v`. -/
structure IsChart {J : Type} [Group J] {I : Type} (H : Subgroup J) (c : I → ℕ)
    (P R : I → Finset J) (M : Set (Subgroup J)) (T : Finset J) : Prop where
  moves : ∀ i, ∀ g ∈ P i, g ∈ H
  reps : ∀ i, ∀ g ∈ R i, g ∈ H
  tests : ∀ g ∈ T, g ∈ H
  one : 1 ∈ T
  symm : ∀ t ∈ T, t⁻¹ ∈ T
  rule : ∀ q, T.card < q → ∃ (D : ∀ i, Fin (c i) → Set (Name J q))
    (r : ∀ i, Fin (c i) → Name J q → J), (∀ i j, ∀ z ∈ D i j, r i j z ∈ R i) ∧
    ((∀ z, ∃ i j, z ∈ D i j) ∧ ∃ W : Finset J, (∀ g ∈ W, g ∈ H) ∧
      ∀ y z : Name J q, (∀ w ∈ W, y w = z w) →
        ∀ i j, (y ∈ D i j ↔ z ∈ D i j) ∧ (y ∈ D i j → r i j y = r i j z)) ∧
    ∀ K ∈ M, ∀ z, Valid K T z → ∀ i, ∀ g ∈ P i, ∀ j, z ∈ D i j → g • z ∈ D i j →
      (r i j z)⁻¹ * r i j (g • z) * g ∈ K

/-- A chart serves every smaller set of subgroups. -/
theorem IsChart.sub {J : Type} [Group J] {I : Type} {H : Subgroup J} {c : I → ℕ}
    {P R : I → Finset J} {M M' : Set (Subgroup J)} {T : Finset J} (h : IsChart H c P R M T)
    (s : M' ⊆ M) : IsChart H c P R M' T where
  moves := h.moves
  reps := h.reps
  tests := h.tests
  one := h.one
  symm := h.symm
  rule q hq := by
    obtain ⟨D,r,a,b,ok⟩ := h.rule q hq
    exact ⟨D,r,a,b,fun K hK => ok K (s hK)⟩

/-- Charts in `H` with one type and `k` indices for all finite sets of moves in `H`. They serve all
subgroups of `J`. -/
def Charts {J : Type} [Group J] (H : Subgroup J) (k : ℕ) : Prop :=
  ∀ P : Finset J, (∀ g ∈ P, g ∈ H) → ∃ R T : Finset J,
    IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) Set.univ T

/-- **From the rule to a chart** (Section 3.2). The number of indices depends on `H` only. -/
theorem charts {J : Type} [Group J] (H : Subgroup J) [Group.FG H]
    (h : Group.IsVirtuallyNilpotent H) : ∃ k, Charts H k := by
  obtain ⟨k,hk⟩ := Centers.chart H h
  refine ⟨k,fun P hP => ?_⟩
  obtain ⟨R,T,hR,hT,one,symm,rule⟩ := hk P hP
  refine ⟨R,T,fun _ => hP,fun _ => hR,hT,one,symm,fun q _ => ?_⟩
  obtain ⟨dom,rep,V,hV,reads,cov,mem,ok⟩ := rule q
  let plain (z : Name J q) : Centers.Name J := fun v => (z v).val
  refine ⟨fun _ j => {z | dom j (plain z)},fun _ j z => rep j (plain z),fun _ j z _ => mem j _,
    ⟨fun z => ⟨(),cov _⟩,V,hV,fun y z e _ j => ?_⟩,fun K _ z hz _ g hg j u v => ?_⟩
  · obtain ⟨a,b⟩ := reads (plain y) (plain z) (fun w hw => congrArg Fin.val (e w hw)) j
    exact ⟨a,fun _ => b⟩
  · rw [mul_assoc]
    exact ok K (plain z) (fun v => (z v).isLt) (fun v w m => congrArg Fin.val (hz.coset m))
      (fun s hs v m => hz.detect hs v (Fin.ext m)) j g hg u v

end NilpotentQuotients
