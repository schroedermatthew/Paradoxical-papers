import Paper1.Systems
import Mathlib.Dynamics.Minimal

/-!
# Paper 1: extensions with singleton fibers (Sections 9.5 and 9.6)

`D` is an invariant subset of `X`, and `π : Y → X` is an extension in which `s x` is the only point over
`x`, for each `x ∈ D`.
-/

namespace Paper1

open Topology TopologicalSpace

variable {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [TopologicalSpace X]
  [TopologicalSpace Y] {D : SubMulAction Γ X} {π : Y → X} {s : D → Y}

/-- **Singleton fibers over `D`**: for `x ∈ D` the point `s x` is the only point over `x`. -/
def SingletonFibers (π : Y → X) (s : D → Y) : Prop := ∀ (x : D) (y : Y), π y = x ↔ y = s x

namespace SingletonFibers

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem proj_section (hs : SingletonFibers π s) (x : D) : π (s x) = x := (hs x _).2 rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem injective (hs : SingletonFibers π s) : Function.Injective s := fun x x' h =>
  Subtype.ext (by rw [← hs.proj_section x, h, hs.proj_section])

/-- The section is equivariant, because it is unique. -/
theorem section_smul (hs : SingletonFibers π s) (hπ : IsExtension Γ π) (g : Γ) (x : D) :
    s (g • x) = g • s x :=
  ((hs (g • x) _).1 (by rw [hπ.map_smul, hs.proj_section]; rfl)).symm

/-- **The section is continuous** (Section 9.6), because `Y` is compact. -/
theorem continuous_section [CompactSpace Y] [T2Space X] (hs : SingletonFibers π s)
    (hπ : IsExtension Γ π) : Continuous s := by
  refine continuous_def.2 fun V hV => ?_
  have h1 : IsClosed (π '' Vᶜ) := (hV.isClosed_compl.isCompact.image hπ.continuous).isClosed
  have h2 : s ⁻¹' V = Subtype.val ⁻¹' (π '' Vᶜ)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨y, hy, e⟩
      rw [(hs x y).1 e] at hy
      exact hy hx
    · intro hx
      by_contra h
      exact hx ⟨s x, h, hs.proj_section x⟩
  rw [h2]
  exact h1.isOpen_compl.preimage continuous_subtype_val

/-- **Descent of solutions** (Section 9.6). If a system with clopen constants on `X` has a clopen
solution on a compact extension with singleton fibers over `D`, it has a relatively clopen solution on
`D`. -/
theorem exists_solution_of_extension [CompactSpace Y] [T2Space X] (hs : SingletonFibers π s)
    (hπ : IsExtension Γ π) {K N : Type*} {𝓢 : System Γ K N} {c : K → Set X}
    (h : ∃ P : N → Set Y, (∀ n, IsClopen (P n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) P) :
    ∃ Q : N → Set D, (∀ n, IsClopen (Q n)) ∧ Solves 𝓢 (fun k => Subtype.val ⁻¹' c k) Q := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun n => s ⁻¹' P n, fun n => (hP n).preimage (hs.continuous_section hπ), ?_⟩
  have h1 := h.preimage (hs.section_smul hπ)
  have h2 : (fun k => s ⁻¹' (π ⁻¹' c k)) = fun k => Subtype.val ⁻¹' c k := by
    funext k
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, hs.proj_section, Set.mem_preimage]
  rwa [h2] at h1

/-- **No isolated points.** If `X` has no isolated points, neither has `Y`. -/
theorem not_isOpen_singleton [T1Space X] (hs : SingletonFibers π s) (hc : Continuous s)
    (hD : Dense (D : Set X)) (hd : DenseRange s) (hX : ∀ x : X, ¬IsOpen ({x} : Set X)) (y : Y) :
    ¬IsOpen ({y} : Set Y) := by
  intro hy
  obtain ⟨x, hx⟩ := hd.exists_mem_open hy ⟨y, rfl⟩
  have h1 : IsOpen ({x} : Set D) := by
    have e : s ⁻¹' {y} = {x} := by
      ext z
      constructor
      · exact fun hz => hs.injective (Eq.trans hz (Eq.symm hx))
      · rintro rfl
        exact hx
    rw [← e]
    exact hy.preimage hc
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 h1
  have hxU : (x : X) ∈ U := by
    have h2 : x ∈ (Subtype.val ⁻¹' U : Set D) := by
      rw [hUe]
      exact rfl
    exact h2
  have h3 : (U \ {(x : X)}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
    refine hX x ?_
    rw [← Set.Subset.antisymm h (Set.singleton_subset_iff.2 hxU)]
    exact hU
  obtain ⟨z, hzD, hz⟩ := hD.exists_mem_open (hU.sdiff isClosed_singleton) h3
  have h4 : (⟨z, hzD⟩ : D) ∈ (Subtype.val ⁻¹' U : Set D) := hz.1
  rw [hUe] at h4
  exact hz.2 (congrArg Subtype.val h4)

/-- **Minimality passes to `Y`.** The closure of an orbit projects onto `X`, so it contains every
unique lift of a point of `D`. -/
theorem isMinimal [CompactSpace Y] [T2Space X] (hs : SingletonFibers π s) (hπ : IsExtension Γ π)
    (hd : DenseRange s) [MulAction.IsMinimal Γ X] : MulAction.IsMinimal Γ Y := by
  refine ⟨fun y z => ?_⟩
  have h1 : IsClosed (π '' closure (MulAction.orbit Γ y)) :=
    (isClosed_closure.isCompact.image hπ.continuous).isClosed
  have h2 : MulAction.orbit Γ (π y) ⊆ π '' closure (MulAction.orbit Γ y) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g • y, subset_closure ⟨g, rfl⟩, hπ.map_smul g y⟩
  have h3 : Set.range s ⊆ closure (MulAction.orbit Γ y) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, e⟩ := closure_minimal h2 h1 (MulAction.dense_orbit Γ (π y) (x : X))
    rwa [← (hs x z).1 e]
  exact closure_minimal h3 isClosed_closure (hd z)

end SingletonFibers

/-- **Freeness passes to extensions.** -/
theorem IsExtension.isFreeAction (hπ : IsExtension Γ π) (h : IsFreeAction Γ X) :
    IsFreeAction Γ Y := fun g y hy => h g (π y) (by rw [← hπ.map_smul, hy])

omit [Group Γ] [MulAction Γ X] [MulAction Γ Y] in
/-- **The points with singleton fibers form a `G_δ`** (proof of Theorem 9.5). For each `n` the points
whose fiber contains two points at distance at least `1 / (n + 1)` form a closed set. -/
theorem isGδ_singleton_fibers [CompactSpace Y] [MetrizableSpace Y] [T2Space X] (hπ : Continuous π) :
    IsGδ {x : X | ∀ y y', π y = x → π y' = x → y = y'} := by
  letI : MetricSpace Y := metrizableSpaceMetric Y
  let F : ℕ → Set X := fun n => (fun p : Y × Y => π p.1) ''
    {p : Y × Y | π p.1 = π p.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}
  have hF : ∀ n, IsClosed (F n) := fun n => by
    have h1 : IsClosed {p : Y × Y | π p.1 = π p.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} :=
      (isClosed_eq (hπ.comp continuous_fst) (hπ.comp continuous_snd)).inter
        (isClosed_le continuous_const continuous_dist)
    exact (h1.isCompact.image (hπ.comp continuous_fst)).isClosed
  have e : {x : X | ∀ y y', π y = x → π y' = x → y = y'} = ⋂ n, (F n)ᶜ := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · rintro h n ⟨⟨y, y'⟩, ⟨h1, h2⟩, h3⟩
      have h4 : y = y' := h y y' h3 (h1.symm.trans h3)
      subst h4
      rw [dist_self] at h2
      have h5 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact absurd h2 (not_le.2 h5)
    · intro h y y' hy hy'
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n ⟨(y, y'), ⟨hy.trans hy'.symm, hn.le⟩, hy⟩
  rw [e]
  exact IsGδ.iInter_of_isOpen fun n => (hF n).isOpen_compl

end Paper1
