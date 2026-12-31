import Paper7.CoveredWalk
import Paper7.CoveredLaw

/-! # Paper 7, §12.3. Realizing the interior on rooted types

All n children and, at each positive depth, all n+1 parents
are actual internal neighbors. The reserved color distinguishes
the empty level even after projection to rooted types. -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Paper2.EdgeGame Classical Function Set MeasureTheory
open Paper7.Arrays.Example (Γ)
open scoped Paper7.TreeGame.Port
namespace Paper7.TreeGame.Covered
variable {n : ℕ}

/-- At depth k the signed height is -k. -/
structure Region (A : Set (X n)) where
  level : ℕ → Set (X n)
  root : (level 0).Nonempty
  covered : ∀ k, level k ⊆ A
  marker : ∀ k x, x ∈ level k → ((0 : Palette n) ∈ (star x).out ↔ k = 0)
  down : ∀ k x, x ∈ level k → ∀ i ∈ (star x).inc, turn i x ∈ level (k+1)
  up : ∀ k x, x ∈ level (k+1) → ∀ i ∈ (star x).out, turn i x ∈ level k

theorem outgoing (x : X n) : (star x).out.Nonempty :=
  Finset.card_pos.mp (by rw [(star x).sizeOut]; omega)

theorem full_pattern {w : List Bool} (h : w ≠ []) : pattern fullSlots w = [true] := by
  cases w with
  | nil => contradiction
  | cons b w => cases b <;> rfl

namespace Scheme
section
variable {ρ : Reservations} (P : Scheme n ρ)

theorem exterior (hn : 2 ≤ n) {x : Ω n ρ} {i : Palette n} (h : ¬P.inner x i) :
    i ∈ (P.label x).out := by
  have a : (P.label x).has i := by_contra fun e => h (.inr e)
  apply a.resolve_left
  intro hi
  obtain ⟨b,j,hj,rfl⟩ := (P.inc _ _ _).mp hi
  obtain ⟨y,hy,_⟩ := P.link_child hn x b j hj
  exact h (.inl ⟨y,.inl hy⟩)


variable [NeZero n]

theorem realize (hn : 2 ≤ n) (τ : Palette n → Second ℕ) :
    ∃ μ : Measure (Ω n ρ), IsProbabilityMeasure μ ∧
      ∃ A : Scene n τ (Ω n ρ) μ, (∀ x, star (A.pt x) = P.label x) ∧
        A.internal = P.inner ∧ A.move = P.go := by
  obtain ⟨μ,hm,hp⟩ := P.stationary hn
  obtain ⟨z,mz,hs,step,port⟩ := Network.joined_measurable P.label P.go
    (fun x i => ∃ y, P.Adj i x y) P.meas_label P.go_meas
    (fun i => (Bundle.graph _ (P.meas_adj i) (fun _ _ _ h k => Adj.unique h k)).1)
    (fun x i h => by
      have a := (P.travel i x).resolve_right fun e => e.1 h
      exact ⟨⟨_,a.symm⟩,P.inverse i x,a.opposite⟩)
    (fun i => againstFirst (τ i)) (fun i => causal_second _)
  have proj (x i) (h : P.inner x i) : z (P.go i x) = turn i (z x) := by
    rcases P.travel i x with a|a
    · exact (step _ _ ⟨_,a⟩).symm
    · rw [a.2,absent (by rw [hs]; exact h.resolve_left a.1)]
  have gate (x i) (h : ¬P.inner x i) : i ∈ (star (z x)).out ∧
      ∃ a, head i a (againstFirst (τ i) a) = turn i (z x) := by
    have ho := P.exterior hn h
    obtain ⟨a,ha⟩ := port x i (.inr ho) (fun e => h (.inl e))
    have hr : (P.label x).role i = false := decide_eq_false fun e => (P.label x).unique e ho
    rw [hr] at ha
    exact ⟨by rw [hs];exact ho,a,by rw [← ha];simp [atEnd,invol i _]⟩
  exact ⟨μ,hm,⟨z,mz,P.go,hp,P.inner,P.inner_meas,
    fun _ _ => P.closed,proj,fun _ _ => P.stay,gate⟩,hs,rfl,rfl⟩

end

variable (P : Scheme n fullSlots)

theorem marker (x : Ω n fullSlots) : (0 : Palette n) ∈ (P.label x).out ↔ (word x).length = 0 := by
  constructor
  · intro hi
    by_contra h
    have he : word x ≠ [] := by simpa using h
    have ht : 0 < heightLabel (pattern fullSlots (word x)) := by simp [full_pattern he,heightLabel]
    obtain ⟨k,_,hk⟩ := P.full _ _ ht _ hi
    exact Fin.succ_ne_zero _ hk.symm
  · intro h
    have he := List.length_eq_zero_iff.mp h
    exact P.reserve (pattern fullSlots (word x)) (off x) (by simp [he,pattern,heightLabel])

theorem child (hn : 2 ≤ n) {x : Ω n fullSlots} {i : Palette n} (hi : i ∈ (P.label x).inc) :
    P.inner x i ∧ (word (P.go i x)).length = (word x).length + 1 := by
  obtain ⟨b,j,hj,rfl⟩ := (P.inc _ _ _).mp hi
  obtain ⟨y,hy,eq⟩ := P.link_child hn x b j hj
  have a : P.Adj _ x y := .inl hy
  exact ⟨.inl ⟨_,a⟩,by rw [P.via a,eq,List.length_cons]⟩

theorem predecessor (hn : 2 ≤ n) {x : Ω n fullSlots} {i : Palette n} (hi : i ∈ (P.label x).out)
    {k : ℕ} (hx : (word x).length = k+1) :
    P.inner x i ∧ (word (P.go i x)).length = k := by
  have he : word x ≠ [] := by intro h; simp [h] at hx
  have ht : 0 < heightLabel (pattern fullSlots (word x)) := by simp [full_pattern he,heightLabel]
  obtain ⟨j,hj,rfl⟩ := P.full _ _ ht _ hi
  obtain ⟨y,hy,eq⟩ := P.link_parent hn x j hj
  have a : P.Adj _ x y := .inr hy
  exact ⟨.inl ⟨_,a⟩,by rw [P.via a,eq,List.length_tail,hx];omega⟩

end Scheme

/-- The entire system of levels projects into the range of f.
All exterior slots at the empty type are completed simultaneously. -/
theorem regions {n : ℕ} (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x) :
    Nonempty (Region (range f)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp,neutral,bound,divergence⟩ := terminal_field hn f hf hi S move
  have pos (x) : 0 ≤ div p x := by rw [divergence]; split <;> omega
  have scores (i : Palette n) : ∃ τ : Second ℕ,
      ∀ a, p i (head i a (againstFirst τ a)) ≤ 0 := (neutral i).2
  choose τ gate using scores
  let P : Scheme n fullSlots := ⟨Port.Cyclic.system n⟩
  obtain ⟨μ,hm,A,stars,internal,mv⟩ := P.realize hn τ
  let L := A.law p gate pos (A.integrable p hp bound)
  let R := fun k : ℕ => {x | ∃ y, L.Safe y ∧ (word y).length = k ∧ A.pt y = x}
  have step {y i k} (h : L.Safe y) (h₁ : P.inner y i)
      (h₂ : (word (P.go i y)).length = k) : turn i (A.pt y) ∈ R k := by
    have he : A.move i y = P.go i y := by rw [mv]
    exact ⟨P.go i y,by rw [← he]; exact h.reroot i,h₂,
      by rw [← he]; exact A.projects _ _ (by rw [internal]; exact h₁)⟩
  have up (k x) (hx : x ∈ R (k+1)) (i) (hi : i ∈ (star x).out) : turn i x ∈ R k := by
    obtain ⟨y,hy,he,rfl⟩ := hx
    rw [stars] at hi
    exact (P.predecessor hn hi he).elim (step hy)
  have descent (k) : (R k).Nonempty → (R 0).Nonempty := by
    induction k with
    | zero => exact id
    | succ k ih =>
      rintro ⟨x,hx⟩
      obtain ⟨i,hi⟩ := outgoing x
      exact ih ⟨_,up k x hx i hi⟩
  obtain ⟨y,hy⟩ := L.full
  refine ⟨⟨R,descent (word y).length ⟨_,y,hy,rfl,rfl⟩,?_,?_,?_,up⟩⟩
  · rintro k _ ⟨x,hx,_,rfl⟩
    have h : div p (A.pt x) = 0 := Int.cast_eq_zero.mp (hx []).1
    rw [divergence] at h
    by_contra e
    simp [e] at h
  · rintro k _ ⟨x,_,rfl,rfl⟩
    rw [stars,P.marker]
  · rintro k _ ⟨x,hx,rfl,rfl⟩ i hi
    rw [stars] at hi
    exact (P.child hn hi).elim (step hx)

end Paper7.TreeGame.Covered
