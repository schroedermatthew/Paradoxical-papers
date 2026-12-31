import LampQueries.Parseval

/-! # §2. Expansion of every rule on a finite set of bits -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries

def Reads {α : Type} (F : Finset W) (f : X → α) :=
  ∀ x y, (∀ i ∈ F, x i = y i) → f x = f y

variable {F : Finset W} {α β : Type} {p : X → α}

theorem Reads.comp (h : Reads F p) (g : α → β) : Reads F (g ∘ p) :=
  fun x y e => congrArg g (h x y e)

theorem Reads.measurable [MeasurableSpace α] (h : Reads F p) : Measurable p := by
  let f := fun z : F → Bool => p fun i => if a : i ∈ F then z ⟨i,a⟩ else false
  have a : p = fun x => f (fun i => x i.val) := by
    funext x
    exact h _ _ fun i hi => by simp [hi]
  rw [a]
  exact (measurable_of_finite f).comp (show Measurable (fun x : X => fun i : F => x i.val) from
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)

namespace Walsh

theorem expand {f : X → ℂ} (locality : Reads F f) :
    ∃ b : Finset W → ℂ, f = poly F.powerset id b := by
  induction F using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => f (fun _ => false),?_⟩
    funext x
    simp [poly,χ]
    exact locality _ _ (by simp)
  | @insert i F hi ih =>
    let part := fun k x => f (Function.update x i k)
    have short (k) : Reads F (part k) := by
      intro x y e
      apply locality
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simp
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ne,e j h]
    let plus := fun x => (part false x + part true x)/2
    let minus := fun x => (part false x - part true x)/2
    have a : Reads F plus := fun x y e => by
      unfold plus; rw [short false _ _ e, short true _ _ e]
    have b : Reads F minus := fun x y e => by
      unfold minus; rw [short false _ _ e,short true _ _ e]
    obtain ⟨u,hu⟩ := ih a
    obtain ⟨v,hv⟩ := ih b
    let c := fun D : Finset W => if i ∈ D then v (D.erase i) else u D
    refine ⟨c,?_⟩
    funext x
    have eq : f x = plus x + minus x * bit (x i) := by
      have h : part (x i) x = f x := by simp [part]
      unfold plus minus
      cases e : x i <;> rw [e] at h <;> rw [h] <;> norm_num [bit] <;> ring
    rw [eq,hu,hv]
    unfold poly
    rw [sum_powerset_insert hi,sum_mul]
    congr 1
    · refine sum_congr rfl fun D hd => ?_
      have ne : i ∉ D := fun m => hi (mem_powerset.mp hd m)
      simp [c,ne]
    refine sum_congr rfl fun D hd => ?_
    have ne : i ∉ D := fun m => hi (mem_powerset.mp hd m)
    simp [c,χ,ne]
    ring

end Walsh
end LampQueries
