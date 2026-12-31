import Mathlib.NumberTheory.FrobeniusNumber
import Paper2.Eventual

/-!
A stack has finitely many tags at each point, numbered below a locally
constant height. A route is a finite expression in identities, simultaneous
one-edge moves, reversal, composition and disjoint tagged union. Composition
uses the intermediate numbering of tags. Only the endpoints are prescribed.
-/

noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I]

def stack (A : Set V) (k : ℕ) (x : V) := if x ∈ A then k else 0

theorem stack_lc {A : Set V} (h : IsClopen A) (k : ℕ) : IsLocallyConstant (stack A k) :=
  lc_if h (.const k) (.const 0)

omit [TopologicalSpace V] in
@[simp] theorem stack_zero (A : Set V) : stack A 0 = 0 := by
  ext x
  simp [stack]

omit [TopologicalSpace V] in
theorem stack_add (A : Set V) (k r : ℕ) :
    stack A (k+r) = stack A k + stack A r := by
  ext x
  by_cases h : x ∈ A <;> simp [stack,h]

inductive Route (G : Graph V I) : (V → ℕ) → (V → ℕ) → Prop where
  | refl {p} : IsLocallyConstant p → Route G p p
  | edge {w : V → I → ℕ} : G.Valid w → IsLocallyConstant w →
      Route G (fun x => if x ∈ G.left then ∑ i, w x i else 0)
        (fun x => if x ∈ G.left then 0 else ∑ i, w x i)
  | symm {p q} : Route G p q → Route G q p
  | trans {p q r} : Route G p q → Route G q r → Route G p r
  | add {p q r s} : Route G p q → Route G r s → Route G (p+r) (q+s)

variable {G : Graph V I} {p q r s : V → ℕ}

theorem Route.lc (h : G.Route p q) : IsLocallyConstant p ∧ IsLocallyConstant q := by
  induction h with
  | refl h => exact ⟨h,h⟩
  | edge _ h =>
    have u := h.comp fun a => ∑ i, a i
    exact ⟨lc_if G.left_clopen u (.const 0),lc_if G.left_clopen (.const 0) u⟩
  | symm _ h => exact h.symm
  | trans _ _ h g => exact ⟨h.1,g.2⟩
  | add _ _ h g => exact ⟨h.1.add g.1,h.2.add g.2⟩

/-- The signed crossing count telescopes at each intermediate tag. -/
theorem Route.crossings (h : G.Route p q) :
    ∃ w, G.Signed w ∧ ∀ x, (∑ i, w x i) =
      if x ∈ G.left then (p x : ℤ) - q x else (q x : ℤ) - p x := by
  induction h with
  | refl _ =>
    exact ⟨0,⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,.const 0⟩,by simp⟩
  | @edge w hw hl =>
    refine ⟨fun x i => w x i,⟨⟨?_,?_⟩,hl.comp (fun a i => (a i : ℤ))⟩,?_⟩
    · intro x i hx
      simp [hw.off _ _ hx]
    · intro x i hx
      simp [hw.symm _ _ hx]
    · intro x
      by_cases hx : x ∈ G.left <;> simp [hx]
  | symm _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨_,hw.neg,fun x => ?_⟩
    by_cases hx : x ∈ G.left <;> simp [he,hx]
  | trans _ _ ih ig =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨u,hu,hf⟩ := ig
    refine ⟨_,hw.add hu,fun x => ?_⟩
    by_cases hx : x ∈ G.left <;> simp [Finset.sum_add_distrib,he,hf,hx]
  | add _ _ ih ig =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨u,hu,hf⟩ := ig
    refine ⟨_,hw.add hu,fun x => ?_⟩
    by_cases hx : x ∈ G.left <;> simp [Finset.sum_add_distrib,he,hf,hx] <;> ring

def wordSpectrum (G : Graph V I) : AddSubmonoid ℕ where
  carrier := {k | G.Route (stack G.left k) (stack G.leftᶜ k)}
  zero_mem' := by simp only [Set.mem_ofPred_eq,stack_zero]; exact .refl (.const 0)
  add_mem' := by
    intro k l hk hl
    simp only [Set.mem_ofPred_eq,stack_add]
    exact Route.add hk hl

def ProperlyInfinite (G : Graph V I) (A : Set V) :=
  ∃ D, G.Route (stack A 1) (stack A 2 + D)

theorem clopen_le_word (G : Graph V I) : G.clopenSpectrum ≤ G.wordSpectrum := by
  rintro k ⟨w,hw,hl⟩
  change G.Route (stack G.left k) (stack G.leftᶜ k)
  have h := Route.edge hw.toValid hl
  unfold stack
  simpa [hw.total,ite_not] using h

theorem word_dvd [CompactSpace V] {d : ℕ} (hd : G.Regular d)
    {k : ℕ} (hk : k ∈ G.wordSpectrum) :
    Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ k := by
  change G.Route (stack G.left k) (stack G.leftᶜ k) at hk
  obtain ⟨w,hw,he⟩ := hk.crossings
  obtain ⟨A,hA⟩ := hw.bound
  obtain ⟨f,hf,hl,ht⟩ := shift (q := A) (r := 1) hd hw
    (fun x i => by simpa using (hA x i).1)
  have hu : A*d+k ∈ G.clopenSpectrum := by
    refine ⟨f,⟨hf,fun x => ?_⟩,hl⟩
    apply Int.ofNat_inj.mp
    rw [ht, he]
    by_cases hx : x ∈ G.left <;> simp [stack,hx]
  have hdv := Nat.setGcd_dvd_of_mem (show d ∈ (G.clopenSpectrum : Set ℕ) from G.degree_mem hd)
  simpa using Nat.dvd_sub (Nat.setGcd_dvd_of_mem
    (show A*d+k ∈ (G.clopenSpectrum : Set ℕ) from hu)) (dvd_mul_of_dvd_right hdv A)

end Paper2.Graph
