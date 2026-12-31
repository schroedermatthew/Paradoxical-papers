import Paper8.LayerExponent
import Paper8.LayerTorsion
import Paper8.AbelianDirection

/-! Lemma 4 and its finite-orbit extension. The two assumptions concern
only finite tests in the kernel of the given quotient. -/

open Finset
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8
open Layer
variable {G R Q X : Type} [Group G] [Group R] [Group Q] [MulAction G X]

def DirectionCondition (ψ : R →* Q) (A : Subgroup R) [A.Normal] [IsMulCommutative A] : Prop :=
  ∀ S : Finset R, (∀ s ∈ S, ψ s = 1) →
    (∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set R) => g.val * x * g.val⁻¹).Finite) ∧
      FiniteOperatorSpan A S

theorem Layer.mod_bound (A : Subgroup R) [hn : A.Normal] [IsMulCommutative A]
    (ψ : R →* Q) (cond : DirectionCondition ψ A)
    (S : Finset R) (hs : ∀ s ∈ S, ψ s = 1) {m : ℕ} (hm : 0 < m) :
    SumBound (A.map (modMap A m)) (S.image (modMap A m)) 1 := by
  let σ := modMap A m
  let : (A.map σ).Normal := hn.map σ (QuotientGroup.mk'_surjective _)
  obtain ⟨ht,op⟩ := cond S hs
  refine torsion_bound (A.map σ) _ ?_ (mod_finite A S ht op hm)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow]; exact mod_one A hx⟩

variable [Infinite Q] [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

private theorem bounded_by_image {R' : Type} [Group R'] (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    (σ : R →* R') (onto : Function.Surjective σ)
    {b : ℕ} (base : OrbitSize (σ.comp ρ).ker X b)
    (A : Subgroup R) [hn : A.Normal] [IsMulCommutative A]
    (ker : A ≤ ψ.ker)
    (horb : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {p : ℕ} (hp : 0 < p) (t : Towers Q p)
    {O V : Set X} (v : Fin p → G) (inside : ∀ i x, x ∈ O → v i • x ∈ V)
    (dis : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    {C : Set X} (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    {F : Finset G} (hf : ReturnCover F C) (x₀ : X)
    (sub : σ.ker ≤ A)
    (bound : SumBound (A.map σ) (((kernelDiff (ψ.comp ρ) F).image ρ).image σ) 1) :
    Compares G V := by
  let π := ψ.comp ρ
  have conj (g) (hg : g ∈ A.comap ρ) (u : G) : ρ (MulAut.conj u g) ∈ A := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv]
    exact hn.conj_mem _ hg _
  let n := F.card * ((kernelDiff π F).card * (1 * b)) + 1
  obtain ⟨w,hw,hi⟩ := orbit_list (A.comap ρ) x₀ n
    (by rw [(horb _).encard_eq]; exact le_top)
  refine direction π (hs.comp hρ) (σ.comp ρ) (onto.comp hρ)
    base hp t hm ha v inside dis hc ho hco hf
    (J := 1) (Nat.lt_succ_self _) w hi ?_
  intro u
  let Z := univ.image fun j => (σ.comp ρ) (MulAut.conj u (w j))
  have hz (z) (he : z ∈ Z) : z ∈ A.map σ := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact Subgroup.mem_map_of_mem σ (conj _ (hw j) u)
  obtain ⟨B,hb,hA,upper⟩ := bound Z hz
  refine ⟨B,hb,?_,fun s he => upper _ (mem_image_of_mem σ (mem_image_of_mem ρ he))⟩
  intro g hg
  have he : ρ g ∈ (A.map σ).comap σ := hA _ hg
  rw [Subgroup.comap_map_eq_self sub] at he
  exact ker he

private theorem bounded (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    {b : ℕ} (base : OrbitSize ρ.ker X b)
    (A : Subgroup R) [hn : A.Normal] [IsMulCommutative A]
    (ker : A ≤ ψ.ker) (cond : DirectionCondition ψ A)
    (horb : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {p : ℕ} (hp : 0 < p) (t : Towers Q p)
    {O V : Set X} (v : Fin p → G) (inside : ∀ i x, x ∈ O → v i • x ∈ V)
    (dis : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    {C : Set X} (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    {F : Finset G} (hf : ReturnCover F C) (x₀ : X)
    {l : ℕ} (fix : ∀ a ∈ A.comap ρ, ∀ x : X, a^l.factorial • x = x) :
    Compares G V := by
  let π := ψ.comp ρ
  let S := (kernelDiff π F).image ρ
  have hS (s) (he : s ∈ S) : ψ s = 1 := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact kernelDiff_ker π F _ hg
  let σ := modMap A l.factorial
  have onto : Function.Surjective σ := QuotientGroup.mk'_surjective _
  have sub : σ.ker ≤ A := by
    rw [show σ.ker = multiples A l.factorial from QuotientGroup.ker_mk' _]
    exact multiples_le A _
  have eq : (fun a b : R ⧸ multiples A l.factorial => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (R ⧸ multiples A l.factorial)) := Subsingleton.elim _ _
  refine bounded_by_image ρ hρ ψ hs σ onto (mod_orbit A ρ hρ base fix) A ker horb hm ha
    hp t v inside dis hc ho hco hf x₀ sub ?_
  rw [eq]
  exact mod_bound A ψ cond S hS (Nat.factorial_pos l)

/-- Lemma 4 over a subgroup of constant finite orbit size b. -/
theorem lemma4_over (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    {b : ℕ} (base : OrbitSize ρ.ker X b)
    (A : Subgroup R) [hn : A.Normal] [IsMulCommutative A]
    (ker : A ≤ ψ.ker) (cond : DirectionCondition ψ A)
    (horb : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let π := ψ.comp ρ
  let : Infinite X := ⟨fun _ => horb hne.choose (Set.toFinite _)⟩
  obtain ⟨p,hp,t⟩ := ht
  have hits := (minimal_iff_hits G X).mp hm
  obtain ⟨O,v,ho,ne,inside,dis⟩ := disjoint_translates hits p hv hne
  obtain ⟨C,F,hc,hco,hf⟩ := compact_return hm ho ne
  let S := (kernelDiff π F).image ρ
  have hS (s) (he : s ∈ S) : ψ s = 1 := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact kernelDiff_ker π F _ hg
  obtain ⟨tor,op⟩ := cond S hS
  obtain ⟨J,_,good⟩ := one_direction A S tor op
  let l := F.card * ((kernelDiff π F).card * (J * b)) + 1
  have conj (g) (hg : g ∈ A.comap ρ) (u : G) : ρ (MulAut.conj u g) ∈ A := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv]
    exact hn.conj_mem _ hg _
  by_cases fix : ∀ a ∈ A.comap ρ, ∀ x : X, a^l.factorial • x = x
  case neg =>
    push Not at fix
    obtain ⟨a,ha',x,hx⟩ := fix
    refine direction π (hs.comp hρ) ρ hρ base hp t hm ha v inside dis hc ho hco hf
      (J := J) (Nat.lt_succ_self _) (fun j : Fin l => a^j.val) (injective_powers hx) ?_
    intro u
    obtain ⟨B,hb,hA,upper⟩ := good _ (conj a ha' u) l
    refine ⟨B,hb,fun g hg => ker (hA _ hg),fun s h => ?_⟩
    simp only [map_pow]
    exact upper _ (mem_image_of_mem ρ h)
  exact bounded ρ hρ ψ hs base A ker cond horb hm ha hp t v inside dis hc ho hco hf hne.choose fix

theorem lemma4 (π : G →* Q) (hs : Function.Surjective π)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (ker : A ≤ π.ker) (cond : DirectionCondition π A)
    (horb : ∀ x : X, (MulAction.orbit A x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  lemma4_over (MonoidHom.id G) Function.surjective_id π hs (identity_orbits G X)
    A ker cond horb hm ha ht hv hne

end Paper8
