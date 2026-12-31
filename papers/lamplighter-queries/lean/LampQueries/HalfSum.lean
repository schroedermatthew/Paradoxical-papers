import LampQueries.Length
import LampQueries.Variation

/-! # §3. From half-sum total variation to the lamp estimates with side information -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law

variable {α β : Type} [Fintype α] (p : Law α)

/-- The two observations use the same underlying probability space.
The finite union contains every possible value of either one. -/
def tv (u v : α → β) :=
  (∑ b ∈ univ.image u ∪ univ.image v,
    |p.prob (fun i => b = u i) - p.prob (fun i => b = v i)|)/2

theorem event_sum (u : α → β) (T : Finset β) (all : ∀ i, u i ∈ T) (A : β → Prop) :
    (∑ b ∈ T, if A b then p.prob (fun i => b = u i) else 0) = p.prob (fun i => A (u i)) := by
  unfold prob
  let g := fun b i => if A b then if b = u i then p.w i else 0 else 0
  have e (b) : (if A b then ∑ i, if b = u i then p.w i else 0 else 0) = ∑ i, g b i := by
    by_cases a : A b <;> simp [a,g]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (u i) (all i)]
  · simp [g]
  exact fun j _ ne => by simp [g,ne]

theorem event_tv (u v : α → β) (A : β → Prop) :
    p.prob (fun i => A (u i)) - p.prob (fun i => A (v i)) ≤ p.tv u v := by
  let T := univ.image u ∪ univ.image v
  have a (i) : u i ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have b (i) : v i ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have eq := (p.event_sum u T a (fun _ => True)).trans (p.event_sum v T b (fun _ => True)).symm
  simp only [ite_true] at eq
  have h := excess T (fun j => p.prob (fun i => j = u i))
    (fun j => p.prob (fun i => j = v i)) A eq
  rw [p.event_sum _ _ a,p.event_sum _ _ b] at h
  unfold tv
  unfold T at h
  linarith

theorem lemma5_tv {n : ℕ} (hn : 2 ≤ n) (S : α → β) (g : α → W)
    (h : ∀ j : ℕ, j < n → ∀ r : ℕ, r < n →
      p.tv (pair S g) (pair S (fun i => lampMove j r * g i)) ≤ 1/4) :
    (n/2:ℝ)*Real.log (n/2) ≤ p.gain (pair S g) S ∧
      3*n*((n:ℝ)-1)/16 ≤ p.avg (fun i => (wordLength (g i):ℝ)) := by
  apply lemma5_wordLength hn
  intro j hj r hr A
  exact sub_le_iff_le_add'.mp <|
    (p.event_tv _ _ (fun z : β × W => A z.1 z.2)).trans (h j hj r hr)

end LampQueries.Law
