import Paper9.StabilizerGcPersist

/-! §9. Theorem G(c) after the central kernel reduction. -/

open Set
namespace Paper9.OrbitG
open Embed Gc

variable {G X : Type} [Group G] [Countable G] [MetricSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {W P : Subgroup G} [W.FiniteIndex] [P.Normal]

theorem Gc.embedding (dim : CJMST) (sub : P ≤ W)
    (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    (lf : LocallyFiniteGroup (G ⧸ P)) (free : ∀ p ∈ P, ∀ x : X, p • x = x → p = 1) :
    EmbedsE0 (Orbit G (X := X)) := by
  let D := chain W
  let f (i) := W.subtype.comp (D i).subtype
  have inj (i) : Function.Injective (f i) :=
    W.subtype_injective.comp (D i).subtype_injective
  have : ∀ i, IsMulFG (D i) := chain_fg W
  have vp (i) := stage sub com lf (f i) (inj i)
  have ex (g : W) : ∃ i, g ∈ D i := ⟨_,chain_mem W g _ (Nat.lt_succ_self _)⟩
  apply lemma21
  apply Agreement.finiteIndex W (digits X)
  have : ContinuousConstSMul W X := ⟨fun g => continuous_const_smul g.val⟩
  refine agreement_rad dim D (chain_mono W) ex vp ?_
  intro i g x e
  have s := stab lf free (f i) (inj i) (fun _ _ => rfl) x
  have : (P.comap (f i)).FiniteIndex := stageIndex lf _
  refine lemma33b (tor_sub s e) (P.comap (f i)) ?_
  intro u hu
  apply inj i
  rw [map_mul,map_mul]
  exact (com _ g.val.property _ hu).symm

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
theorem Gc.condition (sub : P ≤ W) (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    (lf : LocallyFiniteGroup (G ⧸ P)) (free : ∀ p ∈ P, ∀ x : X, p • x = x → p = 1) :
    ConditionN G X := by
  obtain ⟨k,hk⟩ := test com
  let D (i) := chain G (k+i)
  have : ∀ i, IsMulFG (D i) := fun _ => chain_fg G _
  have inc : Monotone D := fun _ _ h => chain_mono G (Nat.add_le_add_left h k)
  have ex (g : G) : ∃ i, g ∈ D i := ⟨idx g+1,chain_mem G g _ (by omega)⟩
  have vp (i) := stage sub com lf (D i).subtype (D i).subtype_injective
  refine condition_rad D inc ex vp ?_ ?_
  · intro i j le
    exact persist sub com lf (hk _ (Nat.le_add_right _ _)) (inc le)
  · intro i μ _ _
    exact Filter.Eventually.of_forall (stab lf free (D i).subtype (D i).subtype_injective
      (fun _ _ => rfl))

theorem reduced_gc [Nonempty X] [PerfectSpace X] (dim : CJMST) (hm : MulAction.IsMinimal G X)
    (W P : Subgroup G) [W.FiniteIndex] [P.Normal]
    (sub : P ≤ W) (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    (lf : LocallyFiniteGroup (G ⧸ P)) (free : ∀ p ∈ P, ∀ x : X, p • x = x → p = 1) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  have localvp : LocallyVirtuallyPolycyclic G := fun D _ =>
    stage sub com lf D.subtype D.subtype_injective
  exact (corollary32N localvp.amenable hm (Gc.condition sub com lf free)).mpr
    (Gc.embedding dim sub com lf free)

end Paper9.OrbitG
