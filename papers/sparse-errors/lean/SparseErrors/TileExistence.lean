import SparseErrors.Absorb
import SparseErrors.Alternative
import SparseErrors.SubgroupSamples
import SparseErrors.Supply

/-! # Small-boundary partitions for countable amenable actions

We supply the input of §3.1 directly, in the scope needed for that
argument. One application of the finite priority construction followed
by comparison suffices. No hyperfinite exhaustion is used here. -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem generated {B : ℕ → Finset G} (f : LeftFolner B)
    (S : Finset G) (gen : GeneratesOn S X) (k : ℕ) (hk : 0 < k) :
    ∃ D : Finset G, ∃ u : Approximation X D,
      ∀ x, k * (edge S u x).card < (block u x).card := by
  obtain ⟨q,hq⟩ := lemma2 f
  obtain ⟨u,_,m,t⟩ := hq X _ (initial G X) univ MeasurableSet.univ
    (insert 1 S) (Finset.mem_insert_self ..) (budget k) (budget_pos k hk)
  rw [univ_inter] at t
  have t' := t.toIsTransfer.restrict
    (errors_mono (F := u.rel) (H := u.rel) (fun _ _ h => h) (Finset.subset_insert 1 S))
    (budget_pos k hk) le_rfl
  obtain ⟨R,mr,good,size⟩ := reserve u S k
  obtain ⟨F,ne,bound⟩ := supply u S k f gen hk R size t'
  obtain ⟨p,mp,hit,inj,W,move⟩ := window_match (comparison_amenable f) F ne
    (measurable_spoiled u S k) mr bound
  exact absorb u S k good size mp hit inj move

/-- The translations remain inside the generated subgroup. -/
theorem partition (a : Paper9.Amenable G) (S : Finset G) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (k : ℕ) (hk : 0 < k) :
    ∃ D : Finset G, ∃ u : Approximation X D, (∀ g ∈ D, g ∈ Subgroup.closure (↑S : Set G)) ∧
      ∀ x, k * (edge S u x).card < (block u x).card := by
  let H := Subgroup.closure (↑S : Set G)
  let j (g : ↥S) : H := ⟨g.val,Subgroup.subset_closure g.prop⟩
  let T := S.attach.image j
  have mem (g : G) (hg : g ∈ S) : j ⟨g,hg⟩ ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_attach ..)
  have gen : GeneratesOn T X := by
    intro A stable g x hx
    have step (b : G) (hb : b ∈ S) (c : G) (hc : c • x ∈ A) : (b*c) • x ∈ A := by
      rw [mul_smul]
      exact stable (j ⟨b,hb⟩) (mem b hb) hc
    exact Subgroup.closure_induction_left (p := fun h _ => h • x ∈ A)
      (by simpa) (fun b hb c _ => step b hb c)
      (fun b hb c _ => step b⁻¹ (sym b hb) c) g.prop
  let : MeasurableConstSMul H X := ⟨fun g => measurable_const_smul g.val⟩
  obtain ⟨B,f⟩ := subgroup_sequence a H
  obtain ⟨L,v,small⟩ := generated f T gen k hk
  let D := L.image Subtype.val
  let u : Approximation X D := {
    rel := v.rel
    eqv := v.eqv
    borel := v.borel
    moves := by
      intro x y h
      obtain ⟨g,hg,e⟩ := v.moves x y h
      exact ⟨_,Finset.mem_image_of_mem _ hg,e⟩
    one := Finset.mem_image_of_mem _ v.one
    symm := by
      intro g hg
      obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image_of_mem _ (v.symm _ hh) }
  refine ⟨D,u,?_,?_⟩
  · intro g hg
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hg
    exact h.prop
  intro x
  have eq : block u x = block v x := by
    ext y
    rw [mem_block,mem_block]
  have sub : edge S u x ⊆ edge T v x := by
    intro y hy
    obtain ⟨b,g,hg,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨eq ▸ b,_,mem g hg,h⟩
  rw [eq]
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans_lt (small x)

/-- A single instance on the universal shift supplies all actions.
The label argument enters only in this proof of the partition input. -/
theorem et2 {B : ℕ → Finset G} (f : LeftFolner B) : ET2 G := by
  let : MeasurableConstSMul G (Config G) :=
    ⟨fun g => Measurable.of_eval fun i => measurable_pi_apply (g⁻¹ * i)⟩
  intro S sym k hk
  obtain ⟨D,u,_,small⟩ := partition (X := Config G) (comparison_amenable f) S sym k hk
  exact ⟨D,u,small⟩

theorem partition_stages {B : ℕ → Finset G} (f : LeftFolner B)
    (T : ℕ → Finset G) (one : ∀ n, 1 ∈ T n)
    (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n) :
    ∃ D L : ℕ → Finset G, ∀ (Y : Type) [MulAction G Y] [MeasurableSpace Y]
      [StandardBorelSpace Y] [MeasurableConstSMul G Y],
        ∃ s : Stages G (fun _ => (Set.univ : Set Y)), s.T = T ∧ s.D = D ∧ s.L = L :=
  stages (et2 f) T one inc exh

end SparseErrors.Tiles
