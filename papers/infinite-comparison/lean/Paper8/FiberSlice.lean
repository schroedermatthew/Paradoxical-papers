import Paper8.FiberImprove
import Mathlib.Data.Set.Card

/-! §8.4. A component of a finite table is specified by the cuts
which contain it. Assign one port per entry on that component if
possible. With d entries, d+1 search layers suffice for the assignment
near an unmatched source. Compare the finite table in Paper 5 §2.3. -/

open Set
open scoped Classical
noncomputable section
namespace Paper8.Fiber.Selection
variable {W V : Type} [TopologicalSpace V]

abbrev Table (W : Type) := W → Port → W → Port → Prop

namespace Table

def cut (t : Table W) (C : Set W) :=
  ∀ x i y j, t x i y j → (x ∈ C ↔ y ∈ C)

def region (t : Table W) (x : W) := {z | ∀ C, cut t C → x ∈ C → z ∈ C}

lemma same {t : Table W} {x i y j} (e : t x i y j) : region t x = region t y := by
  ext z
  exact ⟨fun a C h hy => a C h ((h x i y j e).mpr hy),
    fun a C h hx => a C h ((h x i y j e).mp hx)⟩

def works (t : Table W) (C : Set W) (p : W → Port) :=
  ∀ x ∈ C, ∀ i y j, t x i y j → p x = i ∨ p y = j

def assignment (t : Table W) (C : Set W) : W → Port :=
  if h : ∃ p, works t C p then h.choose else fun _ => 0

def pay (t : Table W) (x : W) := assignment t (region t x) x

theorem meets {t : Table W} {C : Set W} (h : cut t C) {p : W → Port} (hp : works t C p)
    {x i y j} (hx : x ∈ C) (e : t x i y j) : pay t x = i ∨ pay t y = j := by
  have hr : ∃ q, works t (region t x) q := ⟨p,fun z hz => hp z (hz C h hx)⟩
  unfold pay
  rw [← same e,assignment,dite_eq_left hr]
  exact hr.choose_spec x (fun _ _ a => a) _ _ _ e

private lemma level [Fintype W] (U : ℕ → Set W) (inc : ∀ d, U d ⊆ U (d+1)) :
    ∃ d < Fintype.card W + 1, U (d+1) ⊆ U d := by
  by_contra! bad
  have growth (n : ℕ) (le : n ≤ Fintype.card W + 1) : n ≤ (U n).ncard := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have strict : U n ⊂ U (n+1) := ⟨inc n,bad n le⟩
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (ncard_lt_ncard strict))
  have h := (growth _ le_rfl).trans (ncard_le_card (U _))
  rw [Nat.card_eq_fintype_card] at h
  omega

variable [Fintype W] {G : Graph V} {t : Table W}

theorem charged (f : W → V)
    (flip : ∀ {x i y j}, t x i y j → t y j x i)
    (proj : ∀ {x i y j}, t x i y j → G.edge (f x) i (f y) j)
    (M : Graph.State G) (hc : M.clean (Fintype.card W + 1))
    {x i y j} (hx : M.idle (f x)) (e : t x i y j) : pay t x = i ∨ pay t y = j := by
  let U (d : ℕ) := {z | M.ball d (f z)}
  obtain ⟨d,lt,stop⟩ := level U (fun _ _ h => M.ball_mono h)
  have along {x i y j} (h : x ∈ U d) (e : t x i y j) :
      y ∈ U d ∧ (M.uses (f x) i ∨ M.uses (f y) j) := by
    by_cases u : M.uses (f x) i
    · exact ⟨M.prev (M.ball_mono h) u (proj e),Or.inl u⟩
    have v : M.uses (f y) j := by
      by_contra n
      refine hc _ lt (f x) h i ⟨u,?_⟩
      rintro ⟨z,k,w,a⟩
      obtain ⟨rfl,rfl⟩ := G.unique w (proj e)
      exact n a
    exact ⟨stop (Or.inr ⟨j,v,f x,i,G.flip (proj e),h⟩),Or.inr v⟩
  have choosePort (z : W) : ∃ k, ∀ i, M.uses (f z) i → k = i := by
    by_cases a : M.idle (f z)
    · exact ⟨0,fun i u => (a ⟨i,u⟩).elim⟩
    obtain ⟨k,u⟩ := not_not.mp a
    exact ⟨k,fun _ v => M.single u v⟩
  choose p hp using choosePort
  have hcut : cut t (U d) := fun _ _ _ _ a =>
    ⟨fun h => (along h a).1,fun h => (along h (flip a)).1⟩
  have ok : works t (U d) p := fun _ h _ _ _ a =>
    (along h a).2.imp (hp _ _) (hp _ _)
  have start : x ∈ U d := by
    cases d with
    | zero => exact hx
    | succ => exact Or.inl hx
  exact meets hcut ok start e

end Table
end Paper8.Fiber.Selection
