import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Paper 10: the components that are left after deleting a set (Section 1.1)

`del G A` is the graph `G - A`, and `comp G A x` is its component that contains the point `x` outside `A`. The set `oddComps G A`
consists of the finite components with an odd number of vertices.
-/

namespace Paper10

open Set Function

variable {X : Type*}

/-- The graph `G - A`: all edges with an end in `A` are removed. -/
def del (G : SimpleGraph X) (A : Set X) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ x ∉ A ∧ y ∉ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The component of `G - A` that contains the point `x ∉ A`. -/
def comp (G : SimpleGraph X) (A : Set X) (x : X) : Set X := {y | (del G A).Reachable x y}

/-- The finite components of `G - A`. -/
def finComps (G : SimpleGraph X) (A : Set X) : Set (Set X) := {K | ∃ x ∉ A, K = comp G A x ∧ K.Finite}

/-- The finite components of `G - A` with an odd number of vertices. -/
def oddComps (G : SimpleGraph X) (A : Set X) : Set (Set X) := {K | ∃ x ∉ A, K = comp G A x ∧ K.Finite ∧ Odd K.ncard}

variable {G : SimpleGraph X} {A K : Set X} {x y : X}

theorem mem_comp_self : x ∈ comp G A x := SimpleGraph.Reachable.refl x

theorem comp_eq_of_mem (h : y ∈ comp G A x) : comp G A y = comp G A x := by
  ext z; exact ⟨fun h' => SimpleGraph.Reachable.trans h h', fun h' => SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm h) h'⟩

/-- A component of `G - A` does not meet `A`. -/
theorem notMem_of_mem_comp (hx : x ∉ A) (h : y ∈ comp G A x) : y ∉ A := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih e.2.2

theorem oddComps_subset : oddComps G A ⊆ finComps G A := fun _ ⟨x, h1, h2, h3, _⟩ => ⟨x, h1, h2, h3⟩

theorem mem_finComps_iff (hK : K ∈ finComps G A) (hx : x ∈ K) : x ∉ A ∧ K = comp G A x := by
  obtain ⟨y, hy, rfl, -⟩ := hK
  exact ⟨notMem_of_mem_comp hy hx, (comp_eq_of_mem hx).symm⟩

theorem mem_oddComps_iff (hK : K ∈ oddComps G A) (hx : x ∈ K) : x ∉ A ∧ K = comp G A x :=
  mem_finComps_iff (oddComps_subset hK) hx

/-- All neighbors of a component of `G - A` outside this component belong to `A`. -/
theorem adj_comp (hx : x ∉ A) (h : y ∈ comp G A x) {z : X} (e : G.Adj y z) : z ∈ A ∨ z ∈ comp G A x := by
  by_cases hz : z ∈ A
  · exact .inl hz
  · exact .inr (SimpleGraph.Reachable.trans h (SimpleGraph.Adj.reachable ⟨e, notMem_of_mem_comp hx h, hz⟩))

theorem comp_subset_of_closed (hx : x ∈ K) (hK : ∀ y ∈ K, ∀ z, G.Adj y z → z ∉ A → z ∈ K) : comp G A x ⊆ K := by
  rintro y ⟨p⟩
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (hK _ hx _ e.1 e.2.2)

theorem sUnion_oddComps : ⋃₀ oddComps G A = {x | x ∉ A ∧ (comp G A x).Finite ∧ Odd (comp G A x).ncard} := by
  ext x
  constructor
  · rintro ⟨K, hK, hx⟩
    obtain ⟨h1, rfl⟩ := mem_oddComps_iff hK hx
    obtain ⟨-, -, -, h2⟩ := hK
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨x, h1, rfl, h2⟩, mem_comp_self⟩

/-- A finite set with an odd number of points that is a union of components of `G - A` contains an odd component. -/
theorem exists_odd_comp {L : Set X} (hL : L.Finite) (hodd : Odd L.ncard) (hcl : ∀ x ∈ L, comp G A x ⊆ L) :
    ∃ x ∈ L, Odd (comp G A x).ncard := by
  induction hn : L.ncard using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    obtain ⟨x, hx⟩ : L.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hodd
    by_cases h1 : Odd (comp G A x).ncard
    · exact ⟨x, hx, h1⟩
    have h2 : (comp G A x).Finite := hL.subset (hcl x hx)
    have h3 : (L \ comp G A x).ncard + (comp G A x).ncard = L.ncard := ncard_sdiff_add_ncard_of_subset (hcl x hx) hL
    have h4 : 0 < (comp G A x).ncard := (ncard_pos h2).2 ⟨x, mem_comp_self⟩
    have h5 : Odd (L \ comp G A x).ncard := by
      rw [Nat.not_odd_iff_even] at h1
      rw [Nat.odd_iff] at hodd ⊢
      rw [Nat.even_iff] at h1
      omega
    obtain ⟨y, hy, h6⟩ := ih _ (by omega) (hL.subset sdiff_subset) h5 (fun y hy z hz => ⟨hcl y hy.1 hz, fun h7 => hy.2 (by
      rw [← comp_eq_of_mem h7, comp_eq_of_mem hz]; exact mem_comp_self)⟩) rfl
    exact ⟨y, hy.1, h6⟩

theorem del_empty : del G (∅ : Set X) = G := by
  ext x y; simp [del]

theorem comp_empty (x : X) : comp G ∅ x = {y | G.Reachable x y} := by rw [comp, del_empty]

/-- A component of `G - B` is contained in a component of `G - A` if `A ⊆ B`. -/
theorem comp_subset_comp {B : Set X} (hAB : A ⊆ B) (x : X) : comp G B x ⊆ comp G A x := fun _ h =>
  SimpleGraph.Reachable.mono (G := del G B) (G' := del G A)
    (fun _ _ (e : (del G B).Adj _ _) => ⟨e.1, fun h' => e.2.1 (hAB h'), fun h' => e.2.2 (hAB h')⟩) h

/-- A finite set that consists of pairs of partners has an even number of elements. -/
theorem even_ncard_of_invol {F : Set X} (hF : F.Finite) {m : X → X} (h1 : ∀ v ∈ F, m v ∈ F) (h2 : ∀ v ∈ F, m v ≠ v)
    (h3 : ∀ v, m (m v) = v) : Even F.ncard := by
  classical
  have h : ∑ _v ∈ hF.toFinset, (1 : ZMod 2) = 0 := Finset.sum_involution (fun v _ => m v) (fun _ _ => by decide)
    (fun v hv _ => h2 v (hF.mem_toFinset.1 hv)) (fun v hv => hF.mem_toFinset.2 (h1 v (hF.mem_toFinset.1 hv))) fun v _ => h3 v
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at h
  rwa [ncard_eq_toFinset_card F hF]

end Paper10
