import Paper5.ColorCut

/-!
# Augmenting along residual paths (§14.2)

A route records the intermediate flows obtained by moving one unit.
First erase repeated vertices in the original residual graph.
On the resulting path each unit change still has capacity.
-/

noncomputable section
namespace Paper5.Cayley

open Set Relation
open scoped Classical

variable {Γ : Type*} [Group Γ] {S : Finset Γ} {C k : ℤ}
  {P : Set Γ} {f g h : Γ → Γ → ℤ}

/-- Finite modification supported on edges outside the holes. -/
def Modifies (S : Finset Γ) (P : Set Γ) (f g : Γ → Γ → ℤ) : Prop :=
  {e : Γ × Γ | g e.1 e.2 ≠ f e.1 e.2}.Finite ∧
    ∀ x s, g x s ≠ f x s → s ∈ S ∧ x ∉ P ∧ x * s ∉ P

theorem Modifies.refl (S : Finset Γ) (P : Set Γ) (f : Γ → Γ → ℤ) : Modifies S P f f :=
  ⟨by simp, by simp⟩

theorem Modifies.trans (a : Modifies S P f g) (b : Modifies S P g h) : Modifies S P f h := by
  constructor
  · apply (a.1.union b.1).subset
    intro e he
    by_cases he' : h e.1 e.2 = g e.1 e.2
    · exact .inl (fun ha => he (he'.trans ha))
    · exact .inr he'
  · intro x s hs
    by_cases h' : h x s = g x s
    · exact a.2 x s (fun ha => hs (h'.trans ha))
    · exact b.2 x s h'

theorem Crosses.modify (hcross : Crosses S C P f) (hm : Modifies S P f g) :
    Crosses S C P g := by
  intro v U hu hi hj hfinite
  apply hcross v U hu hi hj
  apply (hfinite.union hm.1).subset
  rintro ⟨x, s⟩ ⟨hx, hs, hy, hlt⟩
  by_cases he : g x s = f x s
  · exact .inl ⟨hx, hs, hy, he.symm ▸ hlt⟩
  · exact .inr he

def augment (f : Γ → Γ → ℤ) (x s a t : Γ) :=
  f a t + (if a = x ∧ t = s then 1 else 0) -
    (if a = x * s ∧ t = s⁻¹ then 1 else 0)

theorem augment_support {x s a t : Γ} (h : augment f x s a t ≠ f a t) :
    (a = x ∧ t = s) ∨ (a = x * s ∧ t = s⁻¹) := by
  by_contra he
  apply h
  simp [augment, not_or.mp he |>.1, not_or.mp he |>.2]

theorem augment_modifies (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (f : Γ → Γ → ℤ)
    {x s : Γ} (hs : s ∈ S) (hx : x ∉ P) (hy : x * s ∉ P) :
    Modifies S P f (augment f x s) := by
  constructor
  · apply ((finite_singleton (x * s, s⁻¹)).insert (x, s)).subset
    rintro ⟨a, t⟩ h
    rcases augment_support h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro a t h
    rcases augment_support h with ⟨ha, ht⟩ | ⟨ha, ht⟩
    · rw [ha, ht]
      exact ⟨hs, hx, hy⟩
    · rw [ha, ht, mul_inv_cancel_right]
      exact ⟨hsym s hs, hy, hx⟩

theorem augment_valid (hf : Valid S C f) {x s : Γ} (hs : s ∈ S) (hlt : f x s < C) :
    Valid S C (augment f x s) := by
  intro a t ht
  obtain ⟨hb, he⟩ := hf a t ht
  have h1 : (a * t = x ∧ t⁻¹ = s) ↔ (a = x * s ∧ t = s⁻¹) := by
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨h, h'⟩; simp [h, h']
  have h2 : (a * t = x * s ∧ t⁻¹ = s⁻¹) ↔ (a = x ∧ t = s) := by
    constructor
    · rintro ⟨ha, ht⟩
      have ht' : t = s := inv_injective ht
      rw [ht'] at ha
      exact ⟨mul_right_cancel ha, ht'⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  constructor
  · rw [abs_le] at hb ⊢
    have forward : a = x ∧ t = s → f a t < C := by rintro ⟨rfl, rfl⟩; exact hlt
    have backward : a = x * s ∧ t = s⁻¹ → -C < f a t := by
      rintro ⟨h, h'⟩
      rw [h, h', (hf x s hs).2]
      omega
    unfold augment
    split_ifs <;> grind
  · simp only [augment, he, h1, h2]
    ring

theorem augment_defect (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (k : ℤ) (f : Γ → Γ → ℤ)
    (x : Γ) {s : Γ} (hs : s ∈ S) (a : Γ) :
    defect S k (augment f x s) a = defect S k f a - (if a = x then 1 else 0) +
      (if a = x * s then 1 else 0) := by
  unfold defect divAt augment
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum (b u : Γ) (hu : u ∈ S) :
      (∑ t ∈ S, if a = b ∧ t = u then (1 : ℤ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, hu]
  rw [hsum x s hs, hsum _ _ (hsym s hs)]
  ring

/-- A sequence of admissible unit changes, carrying the moving endpoint. -/
inductive Routed (S : Finset Γ) (C : ℤ) (P : Set Γ) (f : Γ → Γ → ℤ) (v : Γ) :
    (Γ → Γ → ℤ) → Γ → Prop
  | start : Routed S C P f v f v
  | step {g : Γ → Γ → ℤ} {x s : Γ} : Routed S C P f v g x →
      s ∈ S → x ∉ P → x * s ∉ P → g x s < C →
      Routed S C P f v (augment g x s) (x * s)

namespace Routed

variable {v w : Γ}

theorem modifies (h : Routed S C P f v g w) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    Modifies S P f g := by
  induction h with
  | start => exact Modifies.refl _ _ _
  | step _ hs hx hy _ ih => exact ih.trans (augment_modifies hsym _ hs hx hy)

theorem valid (h : Routed S C P f v g w) (hf : Valid S C f) : Valid S C g := by
  induction h with
  | start => exact hf
  | step _ hs _ _ hlt ih => exact augment_valid ih hs hlt

theorem effect (h : Routed S C P f v g w) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (k : ℤ) (x : Γ) :
    defect S k g x = defect S k f x - (if x = v then 1 else 0) + (if x = w then 1 else 0) := by
  induction h with
  | start => ring
  | step _ hs _ _ _ ih =>
    rw [augment_defect hsym k _ _ hs, ih]
    ring

/-- A path in the original residual graph with no repeated vertex.
The set index records the vertices used so far. -/
inductive Simple (S : Finset Γ) (C : ℤ) (P : Set Γ) (f : Γ → Γ → ℤ) (v : Γ) :
    Γ → Set Γ → Prop
  | start : Simple S C P f v v {v}
  | step {x y : Γ} {U : Set Γ} : Simple S C P f v x U →
      FreeStep S C P f x y → y ∉ U → Simple S C P f v y (insert y U)

variable {U : Set Γ}

theorem Simple.endpoint (h : Simple S C P f v w U) : w ∈ U := by
  cases h <;> simp

theorem Simple.take_to (h : Simple S C P f v w U) {y : Γ} (hy : y ∈ U) :
    ∃ V, Simple S C P f v y V := by
  induction h with
  | start =>
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨_,.start⟩
  | step q e fresh ih =>
    rcases hy with rfl | old
    · exact ⟨_,.step q e fresh⟩
    exact ih old

/-- Delete loops before changing the flow, as in Lemma 16. -/
theorem erase_loops (h : FreePath S C P f v w) : ∃ V, Simple S C P f v w V := by
  induction h with
  | refl => exact ⟨_,.start⟩
  | @tail x y _ e ih =>
    obtain ⟨V,q⟩ := ih
    by_cases hy : y ∈ V
    · exact q.take_to hy
    exact ⟨_,.step q e hy⟩

/-- The next edge goes to a fresh vertex, so its original capacity is still available. -/
theorem Simple.route (h : Simple S C P f v w U) :
    ∃ g, Routed S C P f v g w ∧ ∀ a t, g a t ≠ f a t → a*t ∈ U := by
  induction h with
  | start => exact ⟨_,.start,fun _ _ hn => (hn rfl).elim⟩
  | @step x y V q e fresh ih =>
    obtain ⟨g,hg,used⟩ := ih
    obtain ⟨hx,hy,s,hs,rfl,cap⟩ := e
    have eq : g x s = f x s := by
      exact by_contra fun h => fresh (used _ s h)
    refine ⟨_,.step hg hs hx hy (eq.symm ▸ cap),?_⟩
    intro a t hn
    by_cases h' : g a t = f a t
    · rcases augment_support (x := x) (s := s) (a := a) (t := t) (f := g)
        (fun h => hn (h.trans h')) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl rfl
      · rw [mul_inv_cancel_right]
        exact .inr q.endpoint
    exact .inr (used _ _ h')

theorem of_path (h : FreePath S C P f v w) : ∃ g, Routed S C P f v g w := by
  obtain ⟨_,simple⟩ := erase_loops h
  obtain ⟨g,route,_⟩ := simple.route
  exact ⟨g,route⟩

end Routed

end Paper5.Cayley
