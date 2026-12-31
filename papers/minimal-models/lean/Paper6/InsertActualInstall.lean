import Paper6.InsertActualPrescription

/-! # §7.1. Returning completed arrows to the multigraph

Only the interior of the exterior graph can change. Its loops cannot
change. In particular every incident slot of every protected vertex
still has its original value after replacing the arrows.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [TopologicalSpace X] [MulAction Γ X]
  {m ℓ : ℕ} {S : Finset Γ}

def install (f : Traversal Γ S m → ℤ) (a : Γ → Fin m → ℤ) : Traversal Γ S m → ℤ
  | .inl d => f (.inl d)
  | .inr (v,i,true) => a v i
  | .inr (v,i,false) => - a v i

variable {A : Graph Γ B m ℓ} {p : C(X,B)}
  {hp : ∀ (g : Γ) x, p (g • x) = g • p x}
  {hs : ∀ s ∈ S, s⁻¹ ∈ S} {H : Subgroup Γ} {inc : ∀ s ∈ S, s ∈ H}
  {stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H} {P : Set X}
  {C : ℕ → ℕ} {k h q : ℕ} {f : X → Traversal Γ S m → ℤ}
  {x : X} {a : Γ → Fin m → ℤ}

local notation "G" => A.network S hs H inc stay
local notation "U" => A.pullback p hp

namespace PartialI
variable {r : A.PartialI hs H inc stay p P C k h f}
  {cap : k + 1 ≤ C k} {large : q + 1 + h + ℓ + 2 ≤ m - ℓ - h}

local notation "T" => prescription hp r cap large

theorem installed_valid (ha : (T).Solves x a) :
    (G (p x)).valid (C k) (install (f x) a) := by
  have bound (v i) : |a v i| ≤ (C k : ℤ) := ha.1 v i
  rintro (⟨v,s⟩|⟨v,i,_|_⟩)
  · exact r.hf x (.inl (v,s))
  · exact ⟨(abs_neg _).trans_le (bound v i),(neg_neg _).symm⟩
  exact ⟨bound v i,rfl⟩

theorem preserved (ha : (T).Solves x a) (v : Γ) (i : Fin m)
    (no : i ∉ (U).available P (v⁻¹ • x)) : a v i = f x (.inr (v,i,true)) := by
  have eq := ha.2.1 v i no
  change a v i = f (v⁻¹ • x) (.inr (1,i,true)) at eq
  simpa only [r.at_shift,move,mul_one] using eq

theorem kept (ha : (T).Solves x a) (v : Γ) (i : Fin m)
    (touch : v⁻¹ • x ∈ P ∨ (A.endAt (p x) v i)⁻¹ • x ∈ P) :
    a v i = f x (.inr (v,i,true)) := by
  apply preserved ha
  intro hit
  obtain ⟨_,hv,_,hd⟩ := mem_filter.mp hit
  apply hd
  simpa only [endAt,mul_inv_rev,inv_inv,mul_smul,pullback,hp] using touch.resolve_left hv

theorem installed_loops (ha : (T).Solves x a) :
    ∀ e, (G (p x)).src e = (G (p x)).dst e → install (f x) a e = 0 := by
  have loop (v : Γ) (i : Fin m) (hv : v = A.endAt (p x) v i) : a v i = 0 := by
    refine (preserved ha v i ?_).trans (r.loops x (.inr (v,i,true)) hv)
    intro hit
    have ne := (mem_filter.mp hit).2.2.1
    apply ne
    change A.step i (p (v⁻¹ • x)) = 1
    rw [hp]
    change v = v * (A.step i (v⁻¹ • p x))⁻¹ at hv
    exact inv_eq_one.mp (mul_left_cancel (hv.symm.trans (mul_one v).symm))
  rintro (⟨v,s⟩|⟨v,i,_|_⟩) he
  · exact r.loops x (.inl (v,s)) he
  · exact (neg_eq_zero.mpr (loop v i he.symm))
  exact loop v i he

theorem installed_div (ha : (T).Solves x a) (v : Γ) :
    (G (p x)).divergence (install (f x) a) v = (k:ℤ)+1 := by
  have eq := ha.2.2 v
  rw [A.at_vertex hs H inc stay _ (installed_valid ha)]
  rw [A.pull_incoming p hp,hp] at eq
  change (∑ s : S, f (v⁻¹ • x) (.inl (1,s))) + _ = (k:ℤ)+1 at eq
  simp only [r.at_shift,move,mul_one] at eq
  exact eq


/-- Store the completed arrows together with the fixed coordinates. -/
def filled (ha : (T).Solves x a) : Field S m C k :=
  recordI k (fun e => (installed_valid ha e).1)

theorem legal_filled (ha : (T).Solves x a) :
    A.legalI hs H inc stay (p x) k (filled ha) :=
  A.record_legal hs H inc stay (installed_valid ha) (installed_loops ha) (installed_div ha)

theorem filled_fixed (ha : (T).Solves x a) (v : Γ) (s : S) :
    (filled ha v (.inl s)).val = f x (.inl (v,s)) := rfl

theorem filled_arrow (ha : (T).Solves x a) (v : Γ) (i : Fin m) :
    (filled ha v (.inr i)).val = a v i := rfl

end PartialI
end Paper6.Flow.Graph
