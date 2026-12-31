import Paper7.SparseReserve
import Paper7.SparseCopy
import Paper7.SparsePack

/-! # Paper 7, §13.3. Deleting a separated family of pairs

For a small cluster at most one neighbor is deleted, so a check around
one centre suffices. For a large cluster the packing inequality pays
for the loss from the quantitative expansion bound.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W) [Fintype I]

private theorem neighbors_mono {U V : Set W} (sub : U ⊆ V) (A : Finset W) :
    C.N U A ⊆ C.N V A := by
  intro b hb
  exact C.mem_N.mpr ⟨sub (C.mem_N.mp hb).1,(C.mem_N.mp hb).2⟩

private def lost (U D : Set W) (A : Finset W) := (C.N U A).filter (· ∈ D)

private theorem mem_lost {U D : Set W} {A : Finset W} {b : W} :
    b ∈ C.lost U D A ↔ b ∈ C.N U A ∧ b ∈ D := Finset.mem_filter

private theorem count_deleted (U D : Set W) (A : Finset W) :
    (C.N U A).card = (C.N (U \ D) A).card + (C.lost U D A).card := by
  unfold lost
  have eq : C.N (U \ D) A = (C.N U A).filter (· ∉ D) := by
    ext
    simp only [mem_N,Finset.mem_filter,Set.mem_sdiff]
    tauto
  rw [eq,add_comm,Finset.card_filter_add_card_filter_not]

private theorem small_cluster {U S : Set W} {k : ℕ} (i : I)
    (test : ∀ z ∈ S, C.Local U z i (2*k+2))
    (A : Finset W) (cl : C.Cluster A) (small : A.card < k)
    (sub : ∀ x ∈ A, x ∈ U \ (S ∪ (C.τ i) '' S))
    (H : C.Hall U)
    (one : (C.lost U (S ∪ (C.τ i) '' S) A).card ≤ 1) :
    A.card ≤ (C.N (U \ (S ∪ (C.τ i) '' S)) A).card := by
  let D := S ∪ (C.τ i) '' S
  let M := C.lost U D A
  by_cases ex : M.Nonempty
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨hY,hD⟩ := C.mem_lost.mp hy
    have center : ∃ z ∈ S, y ∈ ({z,C.τ i z} : Set W) ∧ C.Dist z y 1 := by
      rcases hD with a|⟨z,hz,rfl⟩
      · exact ⟨y,a,by simp,C.dist_mono (C.dist_refl _) (by decide)⟩
      · exact ⟨z,hz,by simp,C.dist_step _ _⟩
    obtain ⟨z,hz,pair,dist⟩ := center
    have incl : ({z,C.τ i z} : Set W) ⊆ D := by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl|e
      · exact .inl hz
      · exact .inr ⟨z,hz,(Set.mem_singleton_iff.mp e).symm⟩
    have near (a : W) (ha : a ∈ A) : C.Dist z a (2*k+2) := by
      have d := C.near_cluster cl (C.neighbors_mono (Set.subset_univ U) A hY) ha
      exact C.dist_mono (C.dist_trans dist d) (by omega)
    refine (test z hz A (fun a ha => ⟨(sub _ ha).1,fun e => (sub _ ha).2 (incl e)⟩)
      near).trans (Finset.card_le_card ?_)
    intro b hb
    obtain ⟨⟨hu,avoid⟩,edge⟩ := C.mem_N.mp hb
    refine C.mem_N.mpr ⟨⟨hu,fun hd => ?_⟩,edge⟩
    have bm : b ∈ M := C.mem_lost.mpr ⟨C.mem_N.mpr ⟨hu,edge⟩,hd⟩
    have eq : b = y := Finset.card_le_one.mp one b bm y hy
    exact avoid (eq.symm ▸ pair)
  · have e : M.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ex)
    have count := C.count_deleted U D A
    change (C.N U A).card = (C.N (U \ D) A).card + M.card at count
    rw [e,add_zero] at count
    exact (H A (fun x hx => (sub x hx).1)).trans count.le

theorem delete_patch {n : ℕ} {U S : Set W} (h : C.Reserve n U) (i : I)
    (sep : ∀ x ∈ S, ∀ y ∈ S, C.Dist x y (4 * scale n + 6) → x = y)
    (test : ∀ z ∈ S, C.Local U z i (2 * scale n + 2)) :
    C.Reserve (n+1) (U \ (S ∪ (C.τ i) '' S)) := by
  let D := S ∪ (C.τ i) '' S
  have both (A : Finset W) (sub : ∀ x ∈ A, x ∈ U \ D) (cl : C.Cluster A) :
      A.card ≤ (C.N (U \ D) A).card ∧
      A.card + 2^(n+1) * A.card ≤ 2^(n+1) * ((C.N (U \ D) A).card + (n+1)) := by
    let M := C.lost U D A
    have hm : M ⊆ C.N Set.univ A :=
      fun _ hx => C.neighbors_mono (Set.subset_univ U) A (C.mem_lost.mp hx).1
    have hd : ∀ x ∈ M, x ∈ D := fun _ hx => (C.mem_lost.mp hx).2
    have old := h.2 A (fun x hx => (sub x hx).1) cl
    obtain ⟨bound,large⟩ :=
      reserve_bound old (C.count_deleted U D A) (C.loss cl sep i M hm hd)
    refine ⟨?_,bound⟩
    rcases le_or_gt (scale n) A.card with big|small
    · exact large big
    · exact C.small_cluster i test A cl small sub h.1 (C.small_loss cl sep i M hm hd small)
  exact ⟨C.hall_clusters fun A sub cl => (both A sub cl).1,
    fun A sub cl => (both A sub cl).2⟩

end Paper7.Sparse.Chart
