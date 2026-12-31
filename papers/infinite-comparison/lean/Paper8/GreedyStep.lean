import Mathlib.Topology.Separation.Regular
import Paper8.GreedyCount

/-! §2. The shrinking operation in Lemma 1. The compact target is cut
using the old source neighborhood. The open target loses only the
image of the closure of the piece actually chosen. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Greedy

variable {J G L X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [Fintype J] {D : J → Finset G} {l : J → G → L}

structure Ready (D : J → Finset G) (l : J → G → L) (T : Finset (J × G))
    (R P : J → Set X) (C O : L → Set X) : Prop where
  valid : ∀ a ∈ T, a.2 ∈ D a.1
  closedR : ∀ j, IsClosed (R j)
  openedP : ∀ j, IsOpen (P j)
  inside : ∀ j, R j ⊆ P j
  closedC : ∀ k, IsClosed (C k)
  openedO : ∀ k, IsOpen (O k)
  inner : ∀ k, C k ⊆ O k
  count : ∀ j, ∀ x ∈ R j, Advantage D l P C j x
  active : ∀ j, ∀ x ∈ R j, ∀ b ∈ D j, b • x ∈ C (l j b) → (j,b) ∈ T

private theorem closed_cut {I : Type} {P : I → Set X} (hp : ∀ j, IsClosed (P j))
    (i : I) {W : Set X} (hw : IsOpen W) (j : I) : IsClosed (cut P i W j) := by
  apply (hp j).sdiff
  by_cases h : j = i <;> simp [h,hw]

private theorem open_cut {I : Type} {P : I → Set X} (hp : ∀ j, IsOpen (P j))
    (i : I) {W : Set X} (hw : IsClosed W) (j : I) : IsOpen (cut P i W j) := by
  apply (hp j).sdiff
  by_cases h : j = i <;> simp [h,hw]

variable [ContinuousConstSMul G X] [NormalSpace X]
    {T : Finset (J × G)} {R P : J → Set X} {C O : L → Set X} {i : J} {d : G}

theorem step (h : Ready D l (insert (i,d) T) R P C O) :
    ∃ W : Set X, IsOpen W ∧ closure W ⊆ P i ∩ ((fun x => d • x) ⁻¹' O (l i d)) ∧
      Ready D l T (cut R i W) (cut P i ((fun x => d • x) ⁻¹' C (l i d)))
        (cut C (l i d) ((fun x => d⁻¹ • x) ⁻¹' P i))
        (cut O (l i d) ((fun x => d⁻¹ • x) ⁻¹' closure W)) := by
  have hd : d ∈ D i := h.valid _ (mem_insert_self _ _)
  have hc := (h.closedC (l i d)).preimage (continuous_const_smul d)
  have ho := (h.openedO (l i d)).preimage (continuous_const_smul d)
  obtain ⟨W,hw,hs,hcl⟩ := normal_exists_closure_subset
    ((h.closedR i).inter hc) ((h.openedP i).inter ho)
    (fun _ e => ⟨h.inside _ e.1,h.inner _ e.2⟩)
  refine ⟨W,hw,hcl,fun a ha => h.valid a (mem_insert_of_mem ha),
    closed_cut h.closedR i hw,open_cut h.openedP i hc,?_,
    closed_cut h.closedC _ ((h.openedP i).preimage (continuous_const_smul d⁻¹)),
    open_cut h.openedO _ (isClosed_closure.preimage (continuous_const_smul d⁻¹)),?_,
    fun j x hx => preserve D l i d hd (h.count j x hx.1),?_⟩
  · intro j x hx
    refine ⟨h.inside j hx.1,?_⟩
    rintro ⟨rfl,he⟩
    exact hx.2 ⟨rfl,hs ⟨hx.1,he⟩⟩
  · intro k y hy
    refine ⟨h.inner k hy.1,?_⟩
    rintro ⟨e,he⟩
    exact hy.2 ⟨e,(hcl he).1⟩
  · intro j x hx b hb he
    rcases mem_insert.mp (h.active j x hx.1 b hb he.1) with eq|inside
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (hx.2 ⟨rfl,hs ⟨hx.1,he.1⟩⟩).elim
    · exact inside

end Paper8.Greedy
