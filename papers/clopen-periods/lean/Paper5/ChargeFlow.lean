import Mathlib.Tactic.DeriveCountable
import Paper5.ChargeCoding
import Paper1.Tarski

/-!
# A compact convex family with positive divergence

A paradoxical decomposition of the group supplies a bounded flow. Keep all
real flows with these bounds and lower divergence, and record integer threshold
tests. Rounding still leaves positive divergence when the scale exceeds the
number of labels.
-/

noncomputable section
namespace Paper5.Flow

open Euler
open scoped Classical

variable {Γ S : Type*} [Group Γ] [Fintype S] (δ : S → Γ) (N : ℕ)

def divergence (b : Γ) (a : Γ × S → ℝ) : ℝ :=
  ∑ s, (a (b * δ s, s) - a (b, s))

def flows : Set (Γ × S → ℝ) :=
  {a | ∀ p, a p ∈ Set.Icc 0 (N : ℝ)} ∩ {a | ∀ b, N ≤ divergence δ b a}

theorem compact_flows : IsCompact (flows δ N) := by
  apply (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_le continuous_const
    (by unfold divergence; fun_prop)

theorem convex_flows : Convex ℝ (flows δ N) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  constructor
  · intro p
    exact convex_Icc _ _ (hx p) (hy p) ha hb hab
  · intro g
    have h : divergence δ g (a • x + b • y) =
        a * divergence δ g x + b * divergence δ g y := by
      simp only [divergence, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    calc
      (N : ℝ) = a * N + b * N := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx' g) ha)
        (mul_le_mul_of_nonneg_left (hy' g) hb)

structure Channel (Γ S : Type*) where
  pos : Γ
  label : S
  level : ℕ
  deriving Countable

instance : MulAction Γ (Channel Γ S) where
  smul g i := ⟨g * i.pos, i.label, i.level⟩
  one_smul i := by change Channel.mk (1 * i.pos) i.label i.level = i; rw [one_mul]
  mul_smul g h i := by
    change Channel.mk (g * h * i.pos) i.label i.level =
      Channel.mk (g * (h * i.pos)) i.label i.level
    rw [mul_assoc]

def thresholds (a : Γ × S → ℝ) (i : Channel Γ S) : ℝ :=
  a (i.pos, i.label) - (i.level + 1 : ℕ)

def family := thresholds '' flows δ N

theorem compact_family : IsCompact (family δ N) :=
  (compact_flows δ N).image (by unfold thresholds; fun_prop)

theorem convex_family : Convex ℝ (family δ N) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨_, convex_flows δ N hx hy ha hb hab, ?_⟩
  ext i
  simp only [thresholds, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (↑(i.level + 1 : ℕ) : ℝ) * hab

instance : Stable Γ (family δ N) where
  stable g := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun p => x (g * p.1, p.2), ⟨fun p => hx.1 _, ?_⟩, rfl⟩
    intro b
    simpa [divergence, mul_assoc] using hx.2 (g * b)


def motions (U : Finset Γ) (s : U × Fin 2) : Γ := s.1.val

theorem flows_of_decomposition {U : Finset Γ} {P : Γ → Fin 2 → Set Γ}
    (hp : Paper1.IsDecomposition U P) :
    (flows (motions U) N).Nonempty := by
  let a : Γ × (U × Fin 2) → ℝ := fun p =>
    if p.1⁻¹ ∈ P p.2.1.val p.2.2 then (N : ℝ) else 0
  refine ⟨a, fun p => ?_, fun b => ?_⟩
  · unfold a; split <;> simp
  · have hout : ∑ s, a (b, s) = N := by
      obtain ⟨⟨g, j⟩, ⟨hg, hy⟩, he⟩ := hp.source b⁻¹
      rw [Finset.sum_eq_single ((⟨g, hg⟩ : U), j)]
      · exact ite_eq_left hy
      · intro s _ hs
        apply ite_eq_right
        intro hy'
        have h := he (s.1.val, s.2) ⟨s.1.property, hy'⟩
        exact hs (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2)
      · simp
    have hin (j : Fin 2) : ∑ s : U, a (b * s.val, s, j) = N := by
      obtain ⟨g, ⟨hg, y, hy, hey⟩, he⟩ := hp.target j b⁻¹
      rw [Finset.sum_eq_single (⟨g, hg⟩ : U)]
      · apply ite_eq_left
        change (b * g)⁻¹ ∈ P g j
        change g * y = b⁻¹ at hey
        rwa [mul_inv_rev, ← hey, inv_mul_cancel_left]
      · intro s _ hs
        apply ite_eq_right
        intro hy'
        apply hs
        exact Subtype.ext (he s.val ⟨s.property, _, hy', by
          change s.val * (b * s.val)⁻¹ = b⁻¹
          rw [mul_inv_rev, mul_inv_cancel_left]⟩)
      · simp
    rw [divergence, Finset.sum_sub_distrib, hout, Fintype.sum_prod_type_right]
    simp only [motions, hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_smul]
    linarith

theorem exists_flows [Countable Γ] (hΓ : ¬Paper1.IsAmenable Γ) :
    ∃ U : Finset Γ, (flows (motions U) (Fintype.card (U × Fin 2) + 1)).Nonempty := by
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let _ : ContinuousConstSMul Γ Γ := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨U, _, _, h⟩ := Paper1.corollary82_nonamenable hΓ (le_refl 2)
  obtain ⟨_, hp, _⟩ := h Γ (fun _ _ hx => mul_right_cancel (hx.trans (one_mul _).symm))
  exact ⟨U, flows_of_decomposition _ hp⟩

end Paper5.Flow

