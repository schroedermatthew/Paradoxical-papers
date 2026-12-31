import LampQueries.Translate
import LampQueries.Length

/-! # §§2–3. Lemma 4 and the deterministic fixed-input and radius bounds -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries
namespace Walsh.Spectrum

variable {F : Finset W} {f : X → ℂ} (s : Spectrum F f) {n : ℕ}

theorem lemma4 (h : Test f n) :
    ∀ j : ℕ, j < n → ∀ r : ℕ, r < n →
      Nonempty (Law.Expansion s.law Subtype.val (lampMove j r)) := by
  intro j hj r hr
  let g := lampMove j r
  let T := s.S.image (push 1) ∪ s.S.image (push g)
  have a : s.S.image (push 1) ⊆ T := subset_union_left
  have c : s.S.image (push g) ⊆ T := subset_union_right
  refine ⟨⟨T,s.reindex 1,s.reindex g,variance f,s.v,s.scale 1 a,s.scale g c,
    (s.difference g a c).trans_le (h.close j hj r hr),?_,s.events g c⟩⟩
  intro A
  simpa only [one] using s.events 1 a A

theorem spectral (h : Test f n) : s.law.spectral n Subtype.val :=
  Law.spectral_of_expansion (s.lemma4 h)

end Walsh.Spectrum

theorem deterministic {F : Finset W} {f : X → ℂ} {n : ℕ} (hn : 2 ≤ n)
    (h : Test f n) (locality : Reads F f) :
    (n/2:ℝ)*Real.log (n/2) ≤ Real.log F.card ∧
      ∃ x ∈ F, 3*n*((n:ℝ)-1)/16 ≤ wordLength x := by
  obtain ⟨s⟩ := Walsh.spectrum h locality
  have v := s.spectral h
  refine ⟨v.fixed hn F (fun i => s.inside i.val i.property),?_⟩
  by_contra! no
  have bad := v.radius hn (3*n*((n:ℝ)-1)/16) (fun i x hx =>
    ⟨_,length_spec _,no x (s.inside i.val i.property hx)⟩)
  exact lt_irrefl _ bad

end LampQueries
