import SparseErrors.TileExistence

/-! # §3.1. A uniform diameter bound and the whole-space conclusions -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- A uniform word bound on the allowed displacements is the diameter
bound in the ambient Schreier graph. Identity letters allow padding. -/
theorem bounded_words (S D : Finset G) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (inside : ∀ g ∈ D, g ∈ Subgroup.closure (↑S : Set G)) :
    ∃ n : ℕ, D ⊆ (insert 1 S)^n := by
  let T := insert 1 S
  have step {g b : G} (hg : g ∈ S) (e : ∃ n : ℕ, b ∈ T^n) :
      ∃ n : ℕ, g*b ∈ T^n := by
    obtain ⟨n,h⟩ := e
    exact ⟨n+1,by rw [pow_succ']; exact Finset.mul_mem_mul (Finset.mem_insert_of_mem hg) h⟩
  have words (g : G) (hg : g ∈ D) : ∃ n : ℕ, g ∈ T^n :=
    Subgroup.closure_induction_left (p := fun b _ => ∃ n : ℕ, b ∈ T^n)
      ⟨0,by simp⟩ (fun _ h _ _ => step h)
      (fun _ h _ _ => step (sym _ h)) (inside g hg)
  choose! r hr using words
  exact ⟨D.sup r,fun g hg => Finset.pow_subset_pow_right (Finset.mem_insert_self ..)
    (Finset.le_sup hg) (hr _ hg)⟩

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem schreier_partition {B : ℕ → Finset G} (f : LeftFolner B) (S : Finset G)
    (sym : ∀ g ∈ S, g⁻¹ ∈ S) (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, ∃ D : Finset G, ∃ u : Approximation X D, D ⊆ (insert 1 S)^n ∧
      ∀ x, k * (edge S u x).card < (block u x).card := by
  obtain ⟨D,u,h,b⟩ := partition (X := X) (comparison_amenable f) S sym k hk
  obtain ⟨n,w⟩ := bounded_words S D sym h
  exact ⟨n,D,u,w,b⟩

/-- Theorems A and B(a) for the list consisting of X, through the
partition argument. The sample sequence is chosen after the relation. -/
theorem whole_space {B : ℕ → Finset G} (h : LeftFolner B) :
    ∃ F : X → X → Prop, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      (∀ (S : Finset G) (k : ℕ), 0 < k → ∃ L : Finset G, ∃ m,
        BorelTransfer L (errors F S) univ k m ∧
        ∀ Y : Finset X, ↑Y ⊆ errors F S → k * Y.card ≤ (L • Y).card) ∧
      ∀ (S : Finset G) (P : ℕ → Finset G), LeftFolner P →
        Tendsto (fun j => density (errors F S) (P j)) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let T (n : ℕ) := insert (1 : G) ((Finset.range n).image f)
  have inc : Monotone T := fun _ _ le => Finset.insert_subset_insert 1
    (Finset.image_subset_image (Finset.range_mono le))
  have exh : ∀ g, ∃ n, g ∈ T n := by
    intro g
    obtain ⟨n,rfl⟩ := hf g
    exact ⟨n+1,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  obtain ⟨D,L,build⟩ := partition_stages h T (fun _ => Finset.mem_insert_self ..) inc exh
  obtain ⟨s,_,_,_⟩ := build X
  refine ⟨unionRel s.R,s.exhausts.equivalence,s.exhausts.borel_union,
    ⟨s.R,s.exhausts⟩,s.suborbit,?_,s.uniform⟩
  intro S k hk
  obtain ⟨L',m,t⟩ := s.final_transfer 0 S k hk
  rw [univ_inter] at t
  exact ⟨L',m,t,fun Y hy => by simpa using t.toIsTransfer.expansion Y hy⟩

end SparseErrors.Tiles
