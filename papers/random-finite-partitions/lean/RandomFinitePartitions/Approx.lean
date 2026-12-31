import RandomFinitePartitions.Bits
import Mathlib.MeasureTheory.Measure.Regular

/-! # §2.2. Approximate any finite-valued choice by finitely many fair bits -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open scoped unitInterval
open Topology

namespace Coins

theorem narrow (n : ℕ) {x y : I} (a : x ≠ 1) (b : y ≠ 1) (e : code n x = code n y) :
    dist x y < (1/2:ℝ)^n := by
  have u := (cell n x _).mp e
  have v := (cell n y _).mp rfl
  rw [point,ite_eq_right a,add_div] at u
  rw [point,ite_eq_right b,add_div] at v
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt,div_pow,one_pow]
  constructor <;> linarith

theorem separate {K L : Set I} (k : IsCompact K) (l : IsCompact L) (d : Disjoint K L) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ L, x ≠ 1 → y ≠ 1 → code n x ≠ code n y := by
  by_cases ne : (K ×ˢ L).Nonempty
  · obtain ⟨z,h,m⟩ := (k.prod l).exists_isMinOn ne (continuous_fst.dist continuous_snd).continuousOn
    have a : 0 < dist z.1 z.2 := dist_pos.mpr fun e =>
      Set.disjoint_left.mp d h.1 (e.symm ▸ h.2)
    have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    filter_upwards [tend.eventually (gt_mem_nhds a)] with n hn x hx y hy e f eq
    have p : dist z.1 z.2 ≤ dist x y := m (show (x,y) ∈ K ×ˢ L from ⟨hx,hy⟩)
    exact (lt_irrefl _) (p.trans_lt ((narrow _ e f eq).trans hn))
  exact Eventually.of_forall fun _ x hx y hy => (ne ⟨(x,y),hx,hy⟩).elim

theorem approximate {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : I → A} (m : Measurable f) {ε : ℝ} (p : 0 < ε) :
    ∃ g : I → A, Measurable g ∧ (∃ n, ∀ x y, code n x = code n y → g x = g y) ∧
      volume.real {u | g u ≠ f u} ≤ ε := by
  let F (i : A) := {u : I | f u = i}
  have pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have find (i : A) : ∃ K ⊆ F i, IsCompact K ∧
      volume.real (F i \ K) ≤ ε / (Fintype.card A:ℝ) := by
    have h : MeasurableSet (F i) := measurableSet_eq_fun m measurable_const
    obtain ⟨K,hk,b,g⟩ := h.exists_isCompact_sdiff_lt (measure_ne_top volume _)
      (ENNReal.ofReal_pos.mpr (div_pos p pos)).ne'
    exact ⟨K,hk,b,(ENNReal.toReal_lt_of_lt_ofReal g).le⟩
  choose K sub c mass using find
  have all : ∀ᶠ n : ℕ in atTop, ∀ i j : A, ∀ x ∈ K i, ∀ y ∈ K j,
      x ≠ 1 → y ≠ 1 → code n x = code n y → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => h
    have d : Disjoint (K i) (K j) := Set.disjoint_left.mpr fun x a b =>
      h ((show f x = i from sub i a).symm.trans (sub j b))
    exact (separate (c i) (c j) d).mono fun _ g x hx y hy a b e => (g x hx y hy a b e).elim
  obtain ⟨n,hn⟩ := all.exists
  have decode (j : ℕ) : ∃ i : A, ∀ x, x ≠ 1 → code n x = j → x ∈ K (f x) → i = f x := by
    by_cases h : ∃ x, x ≠ 1 ∧ code n x = j ∧ x ∈ K (f x)
    · obtain ⟨x,a,e,b⟩ := h
      exact ⟨f x,fun y g t k => hn _ _ x b y k a g (e.trans t.symm)⟩
    exact ⟨Classical.arbitrary A,fun y g t k => (h ⟨_,g,t,k⟩).elim⟩
  choose g hg using decode
  refine ⟨fun x => g (code n x),(measurable_of_countable g).comp (measurable_code _),
    ⟨n,fun _ _ e => congrArg g e⟩,?_⟩
  have inclusion : {x | g (code n x) ≠ f x} ≤ᵐ[volume] (⋃ i, F i \ K i) := by
    filter_upwards [almost] with x a bad
    exact mem_iUnion.mpr ⟨f x,rfl,fun k => bad (hg _ x a rfl k)⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inclusion)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => mass i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne',le_refl]

/-- Approximate each of the countably many coordinates with its own bit
budget. The union bound is for the two coordinates currently compared. -/
theorem draw {δ : ℝ} (d : 0 < δ) :
    ∃ g : I → Draw, Measurable g ∧
      (∀ t : Report, ∃ n, ∀ x y, code n x = code n y → g x t = g y t) ∧
      ∀ p q, volume.real (g ⁻¹' verdict p q) ≤ loss p q + 2*δ := by
  have inst (p : Report) : Nonempty ↥p.active := p.nonempty.to_subtype
  have : Nonempty Draw := ⟨fun p => Classical.choice (inst p)⟩
  obtain ⟨f,mf,hf⟩ := joint.choose.toMeasure.exists_measurable_map_eq
  have each (p : Report) : ∃ g : I → ↥p.active, Measurable g ∧
      (∃ n, ∀ x y, code n x = code n y → g x = g y) ∧
      volume.real {u | g u ≠ f u p} ≤ δ := by
    have : Nonempty ↥p.active := inst p
    exact approximate ((measurable_pi_apply p).comp mf) d
  choose g m n e using each
  refine ⟨fun u p => g p u,Measurable.of_eval m,n,?_⟩
  intro p q
  have bound : volume.real (f ⁻¹' verdict p q) ≤ loss p q := by
    have b := joint.choose_spec p q
    rw [← hf,measureReal_def,Measure.map_apply mf (clopen p q).isOpen.measurableSet] at b
    exact b
  let bad (r : Report) := {u | g r u ≠ f u r}
  have sub : (fun u p => g p u) ⁻¹' verdict p q ⊆
      (f ⁻¹' verdict p q) ∪ (bad p ∪ bad q) := by
    intro x neq
    by_cases a : g p x = f x p
    · by_cases b : g q x = f x q
      · apply Or.inl
        intro s
        apply neq
        change (g p x).val = (g q x).val
        rw [a,b]
        exact s
      exact Or.inr (Or.inr b)
    exact Or.inr (Or.inl a)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add bound ((measureReal_union_le _ _).trans (add_le_add (e p) (e q)))

end Coins
end RandomFinitePartitions.Coupling
