import Paper5.FixedOrbit
import Paper5.ColorSpace

/-!
# The common ray in §13.4

Positive words in the shared generators have strictly increasing
exponent sum. This gives a common active site outside any prescribed
finite set, so a finite modification cannot affect the root coefficient.
-/

namespace Paper5.Shared
open Filter Set Topology TopologicalSpace Classical

variable {Γ : Type} [Group Γ]

abbrev Probe (Γ : Type) [Group Γ] := Σ i : ColorIndex Γ, Γ × Fin (i.val.card + 1)

def probe (j : Probe Γ) : Clopens (ColorSpace Γ) :=
  ⟨{u | (u j.1).val j.2.1 = j.2.2},(isClopen_discrete ({j.2.2} : Set _)).preimage
    ((Coloring.continuous_eval j.2.1).comp (continuous_apply j.1))⟩

theorem near {u v : ColorSpace Γ} (h : ∀ i, {x | (u i).val x ≠ (v i).val x}.Finite) :
    Fixed.Near Γ u v := by
  let π : C(ColorSpace Γ,Unit) := ⟨fun _ => (),continuous_const⟩
  have sep (x y : ColorSpace Γ) (_ : π x = π y) (he : ∀ j, x ∈ probe j ↔ y ∈ probe j) :
      x = y := by
    funext i
    exact Subtype.ext (funext fun t => (he ⟨i,t,(y i).val t⟩).mpr rfl)
  intro f
  obtain ⟨D,hD⟩ := Forest.controls π probe sep f
  suffices ∀ᶠ g : Γ in cofinite, ∀ i ∈ D,
      Forest.test π probe i (g • u) = Forest.test π probe i (g • v) from
    this.mono fun _ hg => hD _ _ hg
  apply (eventually_all_finset D).mpr
  rintro (U|⟨i,t,c⟩) _
  · exact Eventually.of_forall fun _ => rfl
  have he : ∀ᶠ g : Γ in cofinite, (u i).val (g⁻¹*t) = (v i).val (g⁻¹*t) :=
    mem_cofinite.mpr ((h i).preimage ((Equiv.mulRight t).injective.comp inv_injective).injOn)
  filter_upwards [he] with g hg
  simp only [Forest.test,charFn_apply]
  apply if_congr _ rfl rfl
  change (u i).val (g⁻¹*t) = c ↔ (v i).val (g⁻¹*t) = c
  rw [hg]

variable {k : ℕ} {φ : FreeGroup (Fin (k+1)) →* Γ}
  {P : Set (ColorSpace Γ)} {a : C(ColorSpace Γ,ℤ)}

/-- The eligible generators preserve activity and the component coefficient. -/
def choices (φ : FreeGroup (Fin (k+1)) →* Γ) (P : Set (ColorSpace Γ))
    (a : C(ColorSpace Γ,ℤ)) (x : ColorSpace Γ) :=
  {i : Fin (k+1) | (φ (FreeGroup.of i))⁻¹ • x ∈ P ∧ a ((φ (FreeGroup.of i))⁻¹ • x) = a x}

/-- For each pair of active fields we can step without changing either coefficient. -/
def CommonStep (φ : FreeGroup (Fin (k+1)) →* Γ) (P : Set (ColorSpace Γ))
    (a : C(ColorSpace Γ,ℤ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (choices φ P a x ∩ choices φ P a y).Nonempty

theorem agree (hφ : Function.Injective φ)
    (hs : CommonStep φ P a)
    {x y : ColorSpace Γ} (hx : x ∈ P) (hy : y ∈ P) (he : Fixed.Near Γ x y) :
    a x = a y := by
  let d : FreeGroup (Fin (k+1)) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  let R := {v : FreeGroup (Fin (k+1)) | (φ v)⁻¹ • x ∈ P ∧ (φ v)⁻¹ • y ∈ P ∧
    a ((φ v)⁻¹ • x) = a x ∧ a ((φ v)⁻¹ • y) = a y}
  by_contra hn
  have f : R.Finite := ((mem_cofinite.mp (he a)).preimage
    (inv_injective.comp hφ).injOn).subset fun v hv h => hn (hv.2.2.1.symm.trans (h.trans hv.2.2.2))
  obtain ⟨v,hv',b⟩ := Finset.exists_max_image f.toFinset (fun w => (d w).toAdd)
    ⟨1,by simp [R,hx,hy]⟩
  have hv : v ∈ R := f.mem_toFinset.mp hv'
  obtain ⟨i,⟨h₁,e₁⟩,h₂,e₂⟩ := hs _ hv.1 _ hv.2.1
  have hi : v * FreeGroup.of i ∈ R := by
    simp only [R,mem_ofPred_eq,map_mul,mul_inv_rev,mul_smul]
    exact ⟨h₁,h₂,e₁.trans hv.2.2.1,e₂.trans hv.2.2.2⟩
  have hlt : (d v).toAdd < (d (v*FreeGroup.of i)).toAdd := by
    simp [d]
  exact hlt.not_ge (b _ (f.mem_toFinset.mpr hi))


theorem constant (hφ : Function.Injective φ)
    (hs : CommonStep φ P a) (hp : IsOpen P) :
    ∃ c : ℤ, ∀ x ∈ P, a x = c := by
  by_cases h : P.Nonempty
  · obtain ⟨x,hx⟩ := h
    refine ⟨a x, fun y hy => ?_⟩
    have hn : P ∩ a ⁻¹' {a y} ∈ 𝓝 y := (hp.inter
      ((isOpen_discrete _).preimage a.continuous)).mem_nhds ⟨hy,rfl⟩
    obtain ⟨w,⟨hw,e⟩,_,hd⟩ := ColorSpace.finite_change x y hn
    exact (show a w = a y from e).symm.trans (agree hφ hs hw hx (near hd))
  exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- Once descent gives the equation with coefficient a, the shared ray
forces divisibility. The difference between b and k is the background
flow divergence, and b vanishes on the inactive sites. -/
theorem divisible [Countable Γ] [Infinite Γ] (hφ : Function.Injective φ)
    (hs : CommonStep φ P a) (hp : IsOpen P)
    (b : C(ColorSpace Γ,ℤ)) (off : ∀ x ∉ P, b x = 0)
    (flow : b - (k : ℤ) • 1 ∈ differences Γ _) (m : ℤ)
    (eqn : m • 1 - a*b ∈ differences Γ _) : (k : ℤ) ∣ m := by
  obtain ⟨c,hc⟩ := constant hφ hs hp
  have e : a*b = c • b := by
    ext x
    by_cases hx : x ∈ P
    · simp [hc x hx]
    · simp [off x hx]
  rw [e] at eqn
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply (period_zero_iff Γ _).mp (ColorSpace.universal Γ).2
  have h := (differences Γ _).add_mem eqn ((differences Γ _).zsmul_mem flow c)
  rwa [smul_sub,smul_smul,sub_add_sub_cancel,mul_comm c,← sub_smul] at h

end Paper5.Shared
