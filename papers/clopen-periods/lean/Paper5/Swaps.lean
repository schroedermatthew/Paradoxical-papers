import Paper5.Threshold
import Paper2.CentralPair
import Paper2.FiniteSplit
import Paper2.BlockSpectra

/-!
# Extending partial matches (§3.3)

Cut the total into three clopens of the same value. A cell of the
refinement matrix can be moved via a spare clopen by two global exchanges.
All motions preserve the clopen value.
-/

noncomputable section
open Classical
namespace Paper5.Model
open Paper2 TopologicalSpace
variable {V Q : Type} [TopologicalSpace V] {μ : Set V → Q}
  {A B D : Set V}

def Preserves (μ : Set V → Q) (f : V ≃ₜ V) : Prop :=
  ∀ U, IsClopen U → μ (f '' U) = μ U

theorem Preserves.comp {f g : V ≃ₜ V} (hf : Preserves μ f) (hg : Preserves μ g) :
    Preserves μ (f.trans g) := by
  intro U hu
  change μ ((g ∘ f) '' U) = μ U
  rw [Set.image_comp, hg _ (clopen_move hu f), hf _ hu]

theorem Preserves.inv {f : V ≃ₜ V} (hf : Preserves μ f) : Preserves μ f.symm := by
  intro U hu
  simpa [Set.image_image] using (hf _ (clopen_move hu f.symm)).symm

variable [AddCommMonoid Q] [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]

theorem exchange (h : Pairing.Splitting μ) (ha : IsClopen A) (hb : IsClopen B)
    (hd : Disjoint A B) (he : μ A = μ B) :
    ∃ f : V ≃ₜ V, Preserves μ f ∧ f '' A = B := by
  by_cases hn : A.Nonempty
  · have hn' := (h.nonempty_iff hb).mpr (he ▸ h.detects A ha hn)
    obtain ⟨e,hp⟩ := Cells.homogeneous_splitting h A B ha hb hn hn' he
    let f := Graph.Named.swapMap ha hb hd e
    have hf (x : A) : f x.val = (e x).val := Graph.Named.from_left e x
    refine ⟨f, Graph.Named.swapMap_preserves h.toClopenValue ha hb hd e hp, ?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hf ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).property
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨_,x.property,(hf x).trans (congrArg Subtype.val hx)⟩
  · have hn' : ¬B.Nonempty := by rwa [h.nonempty_iff ha, he, ← h.nonempty_iff hb] at hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.not_nonempty_iff_eq_empty.mp hn']
    exact ⟨Homeomorph.refl V, fun U _ => by simp, by simp⟩

theorem via_spare (h : Pairing.Splitting μ) (ha : IsClopen A) (hb : IsClopen B)
    (hd : IsClopen D) (had : Disjoint A D) (hbd : Disjoint B D)
    (he : μ A = μ B) (hle : Below (μ A) (μ D)) :
    ∃ f : V ≃ₜ V, Preserves μ f ∧ f '' A = B := by
  obtain ⟨c,hc⟩ := hle
  obtain ⟨W,hw,hwv,_⟩ := h.split_value D hd _ _ hc
  obtain ⟨e,he',heq⟩ := exchange h ha (hd.inter hw) (had.mono_right Set.inter_subset_left) hwv.symm
  obtain ⟨f,hf,hfq⟩ := exchange h (hd.inter hw) hb (hbd.symm.mono_left Set.inter_subset_left)
    (hwv.trans he)
  refine ⟨e.trans f, he'.comp hf, ?_⟩
  change (f ∘ e) '' A = B
  rw [Set.image_comp, heq, hfq]

omit [MetrizableSpace V] [ZeroDimensionalSpace V] in
/-- A rearrangement of copies of a clopen set preserves its total value (§3.3). -/
theorem conserved_on {Γ : Type} [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
    (h : Pairing.Splitting μ) (hp : ∀ g : Γ, Preserves μ (motion g))
    {m n : ℕ} (ha : IsClopen A) (he : Moves Γ (stack A m) (stack A n)) : m • μ A = n • μ A := by
  obtain ⟨I,_,U,g,hu,hs,ht⟩ := he
  have sum (k : ℕ) (P : I → Set V) (hc : ∀ i, IsClopen (P i))
      (eq : ∀ x, ∑ i, stack (P i) 1 x = stack A k x) :
      k • μ A = ∑ i, μ (P i) := by
    have heq : Graph.stack A k = fun x => ∑ i, stack (P i) 1 x :=
      (funext eq).symm
    rw [← h.toClopenValue.stack ha k, heq,
      h.toClopenValue.sum_value (fun i => stack (P i) 1) (fun i => stack_lc (hc i) 1)]
    exact Finset.sum_congr rfl fun i _ => (h.toClopenValue.stack (hc i) 1).trans (one_smul _ _)
  rw [sum m U hu hs, sum n _ (fun i => clopen_move (hu i) (motion (g i))) ht]
  exact Finset.sum_congr rfl fun i _ => (hp (g i) _ (hu i)).symm

omit [MetrizableSpace V] [ZeroDimensionalSpace V] in
theorem conserved {Γ : Type} [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
    (h : Pairing.Splitting μ) (hp : ∀ g : Γ, Preserves μ (motion g))
    {m n : ℕ} (he : Equidecomp Γ V m n) : m • μ Set.univ = n • μ Set.univ := by
  apply conserved_on h hp isClopen_univ
  simpa only [stack_univ] using equidecomp_iff.mp he

end Paper5.Model
