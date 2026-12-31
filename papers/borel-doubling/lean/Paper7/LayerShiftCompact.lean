import Paper7.LayerShiftBase

/-! # Paper 7, §14.4. A compact closure inside the free shift

The independent set of §7.5 excludes consecutive members, so its two
membership bits give three colors directly. Keep both bits in
the code, so that inequality is a closed condition on two finite blocks.
-/

noncomputable section
open Set Function Topology Paper7.Extension
namespace Paper7.Layer

variable {G : Type} [Group G] [Countable G]

theorem three_colors (g : G) (hg : g ≠ 1) :
    ∃ c : free G → Color, Continuous c ∧ (∀ z, c z ≠ (true,true)) ∧
      ∀ z, c z ≠ c (g • z) := by
  exact separate_three (Homeomorph.smul g) (free_smul g hg)

private theorem colors_exist (g : G) :
    ∃ c : free G → Color, Continuous c ∧ (g ≠ 1 → ∀ z, c z ≠ c (g • z)) := by
  by_cases e : g = 1
  · exact ⟨fun _ => (false,false),continuous_const,fun ne => (ne e).elim⟩
  obtain ⟨c,hc,_,sep⟩ := three_colors g e
  exact ⟨c,hc,fun _ => sep⟩

private def color (g : G) : free G → Color := (colors_exist g).choose

private abbrev Index (G : Type) := ℕ ⊕ G × Bool

private def bits (z : free G) : Index G → Bool
  | .inl k => z.val 1 k
  | .inr (g,false) => (color g z).1
  | .inr (g,true) => (color g z).2

private theorem continuous_bits : Continuous (bits (G := G)) := by
  apply continuous_pi
  rintro (k | ⟨g,_|_⟩)
  · exact (continuous_apply k).comp ((continuous_apply (1 : G)).comp continuous_subtypeVal)
  · exact (colors_exist g).choose_spec.1.fst
  · exact (colors_exist g).choose_spec.1.snd

/-- Coordinate `h` retains the original label there and the colors at `h⁻¹ • z`. -/
def name (z : free G) (h : G) : Cantor := encode (bits (h⁻¹ • z))

theorem continuous_name : Continuous (name (G := G)) :=
  continuous_pi fun h => continuous_encode.comp
    (continuous_bits.comp (continuous_const_smul h⁻¹))

theorem name_smul (g : G) (z : free G) : name (g • z) = shift g (name z) := by
  funext h
  simp [shift,name,mul_smul]

private def old (z : G → Cantor) (h : G) (k : ℕ) : Bool :=
  z h (place (Index G) (.inl k))

omit [Group G] in
private theorem continuous_old : Continuous (old (G := G)) :=
  continuous_pi fun h => continuous_pi fun k =>
    (continuous_apply (place (Index G) (.inl k))).comp (continuous_apply h)

private theorem old_name (z : free G) : old (name z) = z.val := by
  funext h k
  simp [old,name,bits,shift]

theorem embedding_name : IsEmbedding (name (G := G)) := by
  apply IsEmbedding.of_comp continuous_name continuous_old
  rw [show old ∘ name = (Subtype.val : free G → G → Cantor) from funext old_name]
  exact IsEmbedding.subtypeVal

private def readColor (g h : G) (y : G → Cantor) : Color :=
  (y h (place (Index G) (.inr (g,false))),y h (place (Index G) (.inr (g,true))))

omit [Group G] in
private theorem continuous_readColor (g h : G) : Continuous (readColor g h) :=
  ((continuous_apply _).comp (continuous_apply h)).prodMk
    ((continuous_apply _).comp (continuous_apply h))

private theorem read_name (g h : G) (z : free G) :
    readColor g h (name z) = color g (h⁻¹ • z) := by
  simp [readColor,name,bits]

/-- No new stabilizer appears on taking the ambient compact closure. -/
theorem closure_free : closure (range (name (G := G))) ⊆ free G := by
  intro y hy g hg eq
  let U := {p : Color × Color | p.1 ≠ p.2}
  have closed := (isClosed_discrete U).preimage
    ((continuous_readColor g 1).prodMk (continuous_readColor g g⁻¹))
  have sep : readColor g 1 y ≠ readColor g g⁻¹ y := by
    apply closure_minimal _ closed hy
    rintro _ ⟨z,rfl⟩
    change readColor g 1 (name z) ≠ readColor g g⁻¹ (name z)
    rw [read_name,read_name,inv_one,inv_inv,one_smul]
    exact (colors_exist g).choose_spec.2 hg z
  have h : y g⁻¹ = y 1 := by simpa [shift] using congrFun eq 1
  exact sep (by simp [readColor,h])

/-- The equivariant embedding from §14.4, viewed inside the free part. -/
def ψ (z : free G) : free G := ⟨name z,closure_free (subset_closure (mem_range_self z))⟩

theorem embedding_ψ : IsEmbedding (ψ (G := G)) :=
  (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp embedding_name

theorem continuous_ψ : Continuous (ψ (G := G)) := embedding_ψ.continuous

theorem injective_ψ : Injective (ψ (G := G)) := embedding_ψ.injective

theorem ψ_smul (g : G) (z : free G) : ψ (g • z) = g • ψ z := Subtype.ext (name_smul g z)

/-- The compact set `K` in the label space. -/
def K (G : Type) [Group G] [Countable G] : Set (free G) := closure (range ψ)

theorem ψ_mem_K (z : free G) : ψ z ∈ K G := subset_closure (mem_range_self z)

theorem nonempty_K (G : Type) [Group G] [Countable G] : (K G).Nonempty :=
  ⟨_,ψ_mem_K (Classical.arbitrary (free G))⟩

theorem image_K (G : Type) [Group G] [Countable G] :
    Subtype.val '' K G = closure (range (name (G := G))) := by
  rw [K,IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact closure_free)

theorem compact_K (G : Type) [Group G] [Countable G] : IsCompact (K G) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff,image_K]
  exact isClosed_closure.isCompact

theorem invariant_K (g : G) : MapsTo (g • ·) (K G) (K G) := by
  have h : MapsTo (g • ·) (range (ψ (G := G))) (range ψ) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨g • z,ψ_smul g z⟩
  exact h.closure (continuous_const_smul g)

/-- Compact shift trick in a form independent of the choice of coding. -/
theorem compact_shift (G : Type) [Group G] [Countable G] :
    ∃ f : free G → free G, Continuous f ∧ Injective f ∧
      (∀ g : G, ∀ z, f (g • z) = g • f z) ∧ IsCompact (closure (range f)) ∧
      (∀ g : G, MapsTo (g • ·) (closure (range f)) (closure (range f))) :=
  ⟨ψ,continuous_ψ,injective_ψ,ψ_smul,compact_K G,invariant_K⟩

end Paper7.Layer
