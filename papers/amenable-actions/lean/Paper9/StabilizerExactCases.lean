import Paper9.StabilizerExact

/-! §8.3. Supply the three first-factor and second-factor
hypotheses of Lemma 25, using the proved dimension theorem. -/

open Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9
open Embed

variable {P L X : Type} [Group P] [Group L] [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X]

section
variable [MulAction (P × L) X] [ContinuousConstSMul (P × L) X]

theorem lemma25' [Countable P] [Countable L] (H : Subgroup P)
    (lf : LocallyFiniteGroup L)
    (casesP :
      (LocallyVirtuallyPolycyclic P ∧ Subsingleton L ∧
        (Set.range (firstStabilizer P L (X := X))).Countable) ∨
      VirtuallyPolycyclic P ∨
      (IsMulCommutative P ∧ (Set.range (firstStabilizer P L (X := X))).Countable)) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset (P × L), (∀ g ∈ D, g.1 ∈ Embed.Norm H) ∧
        ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, firstStabilizer P L x = H → firstStabilizer P L y = H →
        Orbit (P × L) x y → ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : Subgroup P, H < K → ∃ Δ : Finset (P × L), (∀ g ∈ Δ, g.1 ∈ Embed.Norm H) ∧
        ∀ x, firstStabilizer P L x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x := by
  rcases casesP with ⟨p,triv,cs⟩|p|⟨ab,cs⟩
  · apply exact_stratum H p.rigid cs
    apply works lf ⊤
    intro K fg
    have v := ((p.residue H).subgroup _ (⊤ : Subgroup (Residue H)).subtype_injective) K fg
    exact ⟨⊥,inferInstance,inferInstance,Or.inl triv,
      theorem22 _ (v.image _ (QuotientGroup.mk'_surjective _))⟩
  · have := p.countable
    exact exact_stratum H p.localize.rigid (Set.to_countable _)
      (works_poly theorem22 ((p.subgroup _ (Embed.Norm H).subtype_injective).image _
        (QuotientGroup.mk'_surjective _)) lf)
  · let : CommGroup P := { (inferInstance : Group P) with mul_comm := ab.is_comm.comm }
    have p : LocallyVirtuallyPolycyclic P := fun K _ =>
      virtually_of_polycyclic (Polycyclic.abelian K)
    exact exact_stratum H p.rigid cs (works_comm theorem22 (Residue H) lf)


theorem lemma25b [Countable L] (H : Subgroup P) (p : VirtuallyPolycyclic P)
    (lf : LocallyFiniteGroup L) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset (P × L), (∀ g ∈ D, g.1 ∈ Embed.Norm H) ∧
        ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, firstStabilizer P L x = H → firstStabilizer P L y = H →
        Orbit (P × L) x y → ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : Subgroup P, H < K → ∃ Δ : Finset (P × L), (∀ g ∈ Δ, g.1 ∈ Embed.Norm H) ∧
        ∀ x, firstStabilizer P L x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x := by
  have := p.countable_group
  exact lemma25' H lf (.inr (.inl p))

theorem lemma25c [Countable P] [Countable L] [IsMulCommutative P]
    (H : Subgroup P) (lf : LocallyFiniteGroup L)
    (cs : (Set.range (firstStabilizer P L (X := X))).Countable) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset (P × L), (∀ g ∈ D, g.1 ∈ Embed.Norm H) ∧
        ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, firstStabilizer P L x = H → firstStabilizer P L y = H →
        Orbit (P × L) x y → ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : Subgroup P, H < K → ∃ Δ : Finset (P × L), (∀ g ∈ Δ, g.1 ∈ Embed.Norm H) ∧
        ∀ x, firstStabilizer P L x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x :=
  lemma25' H lf (.inr (.inr ⟨inferInstance,cs⟩))

end

section
variable [MulAction P X] [ContinuousConstSMul P X]

theorem lemma25a [Countable P] (H : Subgroup P) (p : LocallyVirtuallyPolycyclic P)
    (cs : (Set.range (MulAction.stabilizer P (α := X))).Countable) :
    ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧
      (∀ n, ∃ D : Finset P, (∀ g ∈ D, g ∈ Embed.Norm H) ∧ ∀ x, ∃ g ∈ D, g • x = s n x) ∧
      (∀ x y, MulAction.stabilizer P x = H → MulAction.stabilizer P y = H →
        Orbit P x y → ∀ᶠ n in atTop, s n x = s n y) ∧
      ∀ K : Subgroup P, H < K → ∃ Δ : Finset P, (∀ g ∈ Δ, g ∈ Embed.Norm H) ∧
        ∀ x, MulAction.stabilizer P x = K → ∃ g ∈ Δ, ∀ᶠ n in atTop, s n x = g • x := by
  let : MulAction (P × Unit) X := MulAction.compHom X (MonoidHom.fst P Unit)
  have : ContinuousConstSMul (P × Unit) X := ⟨fun g => continuous_const_smul g.1⟩
  have e : firstStabilizer P Unit (X := X) = MulAction.stabilizer P := by
    funext x
    ext g
    rfl
  have c : (Set.range (firstStabilizer P Unit (X := X))).Countable := by rw [e]; exact cs
  have lf : LocallyFiniteGroup Unit := fun _ => Set.toFinite _
  obtain ⟨s,l,b,a,f⟩ := lemma25' (X := X) H lf (.inl ⟨p,inferInstance,c⟩)
  rw [e] at a f
  refine ⟨s,l,?_,?_,?_⟩
  · intro n
    obtain ⟨D,m,t⟩ := b n
    refine ⟨D.image Prod.fst,?_,?_⟩
    · intro g hg
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      exact m _ hu
    intro x
    obtain ⟨g,hg,i⟩ := t x
    exact ⟨g.1,Finset.mem_image_of_mem _ hg,i⟩
  · rintro x y i j ⟨g,hg⟩
    exact a _ _ i j ⟨(g,()),hg⟩
  intro K lt
  obtain ⟨Δ,m,t⟩ := f K lt
  refine ⟨Δ.image Prod.fst,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact m _ hu
  intro x hx
  obtain ⟨g,hg,j⟩ := t x hx
  exact ⟨g.1,Finset.mem_image_of_mem _ hg,j⟩

end
end Paper9
