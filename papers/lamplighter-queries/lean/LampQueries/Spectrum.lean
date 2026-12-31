import LampQueries.Basis
import LampQueries.Variation

/-! # §2. Delete the constant and zero coefficients and normalize -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

variable {F : Finset W} {f : X → ℂ}

def support (F : Finset W) (b : Finset W → ℂ) : Finset Sample :=
  (F.powerset.subtype Finset.Nonempty).filter fun i => b i.val ≠ 0

theorem sum_support {β : Type} [AddCommMonoid β] (b : Finset W → ℂ)
    (g : Finset W → β) (hg : ∀ D, b D = 0 → g D = 0) :
    ∑ i ∈ support F b, g i.val = ∑ D ∈ F.powerset.erase ∅, g D := by
  have e : (support F b).image Subtype.val = (F.powerset.erase ∅).filter fun d => b d ≠ 0 := by
    ext d
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have a := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨i.property.ne_empty,mem_subtype.mp a.1⟩,a.2⟩
    intro h
    obtain ⟨u,hb⟩ := mem_filter.mp h
    obtain ⟨a,p⟩ := mem_erase.mp u
    exact mem_image.mpr ⟨⟨d,ne_empty_iff_nonempty.mp a⟩,
      mem_filter.mpr ⟨mem_subtype.mpr p,hb⟩,rfl⟩
  have eq : (∑ i ∈ support F b, g i.val) = ∑ d ∈ (support F b).image Subtype.val, g d :=
    (sum_image (Set.injOn_of_injective Subtype.val_injective)).symm
  rw [eq,e]
  exact sum_subset (filter_subset _ _) fun d hd out =>
    hg d (not_not.mp fun a => out (mem_filter.mpr ⟨hd,a⟩))

structure Spectrum (F : Finset W) (f : X → ℂ) where
  S : Finset Sample
  b : Sample → ℂ
  nz : ∀ i ∈ S, b i ≠ 0
  inside : ∀ i ∈ S, i.val ⊆ F
  repr : ∀ x, poly S Subtype.val b x = f x - mean f
  total : ∑ i ∈ S, ‖b i‖^2 = variance f
  v : 0.99 ≤ variance f

theorem spectrum {n : ℕ} (h : Test f n) (locality : Reads F f) : Nonempty (Spectrum F f) := by
  obtain ⟨b,e⟩ := expand locality
  have emp : (∅ : Finset W) ∈ F.powerset := mem_powerset.mpr (empty_subset _)
  have avg : mean f = b ∅ := by
    rw [e,average,sum_eq_single_of_mem ∅ emp]
    · simp
    exact fun i _ n => ite_eq_right n
  refine ⟨⟨support F b,fun i => b i.val,fun i hi => (mem_filter.mp hi).2,?_,?_,?_,h.large⟩⟩
  · exact fun i hi => mem_powerset.mp (mem_subtype.mp (mem_filter.mp hi).1)
  · intro x
    have a := sum_support (F := F) b (fun D => b D * χ D x) (fun D hd => by rw [hd,zero_mul])
    unfold poly
    rw [a,avg,e,poly,← sum_erase_add _ _ emp]
    simp [χ]
  have a := sum_support (F := F) b (fun D => ‖b D‖^2) (fun D hd => by simp [hd])
  rw [a,variance,avg]
  have sq : square f = 1 := by simp [square,h.unit]
  rw [e,pythagoras _ _ _ Function.injective_id,← sum_erase_add _ _ emp] at sq
  linarith

namespace Spectrum
variable (s : Spectrum F f)

include s in
theorem positive : 0 < variance f := by linarith [s.v]

def law : Law s.S where
  w i := ‖s.b i.val‖^2 / variance f
  pos i := div_pos (pow_pos (norm_pos_iff.mpr (s.nz i i.property)) _) s.positive
  total := by
    rw [← sum_div]
    have a : ∑ i : s.S, ‖s.b i.val‖^2 = variance f :=
      (sum_attach s.S (fun i => ‖s.b i‖^2)).trans s.total
    rw [a,div_self s.positive.ne']

theorem masses (A : Sample → Prop) :
    variance f * s.law.prob (fun i => A i.val) =
      ∑ i ∈ s.S, if A i then ‖s.b i‖^2 else 0 := by
  have pos := s.positive
  rw [Law.prob,Finset.mul_sum,← sum_attach s.S]
  refine sum_congr rfl fun i _ => ?_
  unfold law
  by_cases h : A i.val <;> simp [h]
  field_simp

end Spectrum
end LampQueries.Walsh
