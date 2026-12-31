import Mathlib.Topology.Perfect
import Paper2.ValueCut
import Paper2.Splitting

/-!
# A splitting value on Cantor space (§10.1)

Enumerate triples consisting of a clopen and two proposed values. First
make the clopen a union of cells. If the requested values add to its
weight, realize that cut immediately. Later refinements preserve both
pieces, even in a monoid without cancellation.
-/
noncomputable section

open Classical TopologicalSpace Filter
namespace Paper2.ValueStage

variable {X Q : Type} [TopologicalSpace X] [AddCommMonoid Q]

theorem two_pieces [PerfectSpace X] [TotallySeparatedSpace X]
    (C : Set X) (hC : IsClopen C) (hc : C.Nonempty) :
    ∃ D : Set X, IsClopen D ∧ (C ∩ D).Nonempty ∧ (C \ D).Nonempty := by
  obtain ⟨y,hy⟩ := hc
  have ha := hC.2.preperfect y hy
  rw [accPt_iff_nhds] at ha
  obtain ⟨x,hx,hxy⟩ := ha Set.univ univ_mem
  obtain ⟨D,hd,hxD,hyD⟩ := exists_isClopen_of_totally_separated hxy
  exact ⟨D,hd,⟨x,hx.2,hxD⟩,y,hy,hyD⟩

namespace Stage

def Meets (s : Stage X Q) (r : Clopens X × Q × Q) : Prop :=
  s.Covers (r.1 : Set X) ∧
  (r.2.1 + r.2.2 = s.val r.1 → ∃ D : Set X, IsClopen D ∧
    s.Covers ((r.1 : Set X) ∩ D) ∧ s.Covers ((r.1 : Set X) \ D) ∧
    s.val ((r.1 : Set X) ∩ D) = r.2.1 ∧ s.val ((r.1 : Set X) \ D) = r.2.2)

theorem advance [PerfectSpace X] [TotallySeparatedSpace X]
    (hr : Refines Q) (hd : DivisibleCone Q)
    (hc : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0)
    (s : Stage X Q) (r : Clopens X × Q × Q) :
    ∃ t : Stage X Q, t.Extends s ∧ t.Meets r := by
  obtain ⟨u,hu,hU⟩ := s.extend_clopen hd r.1.isClopen
  by_cases he : r.2.1 + r.2.2 = u.val r.1
  · obtain ⟨t,ht,hw⟩ := u.split_exists hr hc two_pieces hU he
    refine ⟨t,?_,(ht _ hU).1,fun _ => hw⟩
    intro V hv
    obtain ⟨h₁,e₁⟩ := hu _ hv
    obtain ⟨h₂,e₂⟩ := ht _ h₁
    exact ⟨h₂,e₂.trans e₁⟩
  · exact ⟨u,hu,hU,fun e => (he e).elim⟩

variable (s : ℕ → Stage X Q)

def limit (U : Set X) : Q :=
  if h : ∃ n, (s n).Covers U then (s h.choose).val U else 0

theorem persists (hs : ∀ n, (s (n+1)).Extends (s n)) {n m : ℕ}
    (hnm : n ≤ m) {U : Set X} (hu : (s n).Covers U) :
    (s m).Covers U ∧ (s m).val U = (s n).val U := by
  induction hnm with
  | refl => exact ⟨hu,rfl⟩
  | @step m _ ih =>
    obtain ⟨hv,he⟩ := hs m U ih.1
    exact ⟨hv,he.trans ih.2⟩

theorem limit_eq (hs : ∀ n, (s (n+1)).Extends (s n)) {n : ℕ} {U : Set X}
    (hu : (s n).Covers U) : limit s U = (s n).val U := by
  have h : ∃ m, (s m).Covers U := ⟨n,hu⟩
  rw [limit, dite_eq_left h]
  exact (persists s hs (le_max_left h.choose n) h.choose_spec).2.symm.trans
    (persists s hs (le_max_right h.choose n) hu).2

theorem splitting_limit (hs : ∀ n, (s (n+1)).Extends (s n))
    (h : ∀ r, ∃ n, (s n).Meets r) (hc : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0) :
    Pairing.Splitting (limit s) := by
  have all (U : Set X) (hu : IsClopen U) : ∃ n, (s n).Covers U := by
    obtain ⟨n,hn⟩ := h (⟨U,hu⟩,0,0)
    exact ⟨n,hn.1⟩
  constructor
  · constructor
    · exact (limit_eq s hs (s 0).covers_empty).trans (s 0).val_empty
    · intro U V hu hv hd
      obtain ⟨n,hn⟩ := all U hu
      obtain ⟨m,hm⟩ := all V hv
      have h₁ := (persists s hs (le_max_left n m) hn).1
      have h₂ := (persists s hs (le_max_right n m) hm).1
      rw [limit_eq s hs h₁,limit_eq s hs h₂,
        limit_eq s hs ((s _).covers_union h₁ h₂)]
      exact (s _).val_union h₁ h₂ hd
  · intro U hu hn
    obtain ⟨n,hU⟩ := all U hu
    rw [limit_eq s hs hU]
    exact (s n).detects hc hU hn
  · intro U hu a b he
    obtain ⟨n,hU,hsplit⟩ := h (⟨U,hu⟩,a,b)
    obtain ⟨D,hd,h₁,h₂,e₁,e₂⟩ := hsplit (he.trans (limit_eq s hs hU))
    exact ⟨D,hd,(limit_eq s hs h₁).trans e₁,(limit_eq s hs h₂).trans e₂⟩

end Stage

/-- Realization on any Cantor space, with the prescribed nonzero total. -/
theorem realize (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] [PerfectSpace X] [Nonempty X] [Countable Q]
    (hr : Refines Q) (hd : DivisibleCone Q)
    (hc : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0) (q : Q) (hq : q ≠ 0) :
    ∃ μ : Set X → Q, Pairing.Splitting μ ∧ μ Set.univ = q := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨e,he⟩ := exists_surjective_nat (Clopens X × Q × Q)
  choose next hn hm using fun (s : Stage X Q) n => Stage.advance hr hd hc s (e n)
  let s : ℕ → Stage X Q := Nat.rec (Stage.single X q hq) (fun n u => next u n)
  have hs (n : ℕ) : (s (n+1)).Extends (s n) := hn (s n) n
  refine ⟨Stage.limit s, Stage.splitting_limit s hs ?_ hc, ?_⟩
  · intro r
    obtain ⟨n,rfl⟩ := he r
    exact ⟨n+1,hm (s n) n⟩
  · exact (Stage.limit_eq s hs (n := 0) (s 0).covers_univ).trans (Stage.single_val_univ X q hq)

end Paper2.ValueStage
