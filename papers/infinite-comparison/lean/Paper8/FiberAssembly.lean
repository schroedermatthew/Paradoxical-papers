import Paper8.FiberBlock

/-! §§8.5–8.6. Distinct models use disjoint sets of possible
destinations. Relative opens from the whole family cover the source. -/

open Set
namespace Paper8.Fiber
variable {G X Y P I : Type} [Group G] [MulAction G X] [MetricSpace X] [MetricSpace P]
    [ContinuousConstSMul G X] {e : P → X} {ρ : X → Y} {V : Set X}

/-- Assemble blocks, then thicken using compactness of the source. -/
theorem assemble (hc : Continuous e) (hv : IsOpen V)
    (S : I → Set P) (R : I → Set Y) {C : Set P} (hC : IsCompact C)
    (cover : ∀ x ∈ C, ∃ i, x ∈ S i) (dis : ∀ i j z, z ∈ R i → z ∈ R j → i = j)
    (pack : ∀ i, Block G e ρ (S i) V (R i)) :
    ComparesOn G (e '' C) V := by
  classical
  choose J fj U g op cov into sep using pack
  let L := Σ i, J i
  let A (p : L) := (Subtype.val : C → P) ⁻¹' U p.1 p.2
  let f (p : L) := g p.1 p.2
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have he : range (fun x : C => e x.val) = e '' C := by
    ext z
    simp only [mem_range,Subtype.exists,mem_image,exists_prop]
  rw [← he]
  refine thicken A f _ (hc.comp continuous_subtypeVal)
    (fun p => (op _ _).preimage continuous_subtypeVal) ?_ hv
    (fun p x hx => (into _ _ _ hx).1) ?_
  · intro x
    obtain ⟨i,hi⟩ := cover x x.property
    obtain ⟨j,hj⟩ := cov i _ hi
    exact ⟨⟨i,j⟩,hj⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ x y hx hy hxy
    change g i a • e x.val = g j b • e y.val at hxy
    have h : ρ (g i a • e x.val) ∈ R i := (into i a x.val hx).2
    rw [hxy] at h
    have eq := dis i j _ h (into j b y.val hy).2
    subst j
    exact congrArg (Sigma.mk i) (sep i a b _ _ hx hy hxy)

/-- A countable family of models, obtained by taking all the finite
families for individual compact members at once. -/
def Modeled (H : Type) [Group H] [MulAction H P] (C : Set P) : Prop :=
  ∃ (I : Type) (_ : Countable I) (M : I → Model H P), ∀ x ∈ C, ∃ i, (M i).single x

theorem modeled_of_union {H : Type} [Group H] [MulAction H P]
    {C : Set P} (K : ℕ → Set P) (d : ℕ → ℕ)
    (cover : ∀ x ∈ C, ∃ n, x ∈ K n)
    (models : ∀ n, ∃ M : Fin (d n + 1) → Model H P, ∀ x ∈ K n, ∃ i, (M i).single x) :
    Modeled H C := by
  choose M h using models
  refine ⟨Σ n, Fin (d n + 1),inferInstance,fun a => M a.1 a.2,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := cover _ hx
  obtain ⟨i,hi⟩ := h n _ hn
  exact ⟨⟨n,i⟩,hi⟩

end Paper8.Fiber
