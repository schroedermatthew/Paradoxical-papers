import SparseErrors.Reserve
import SparseErrors.WindowMatch
import SparseErrors.Packing

/-! # A single window supplies receiving slots for all spoiled points -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable {D : Finset G} (u : Approximation X D) (S : Finset G) (k : ℕ)

/-- Closure under the tests implies closure under their group. -/
def GeneratesOn (S : Finset G) (X : Type) [MulAction G X] : Prop :=
  ∀ A : Set X, (∀ g ∈ S, MapsTo (g • ·) A A) → ∀ g : G, MapsTo (g • ·) A A

theorem spoiled_count (F : Finset G) (x : X) :
    visits (spoiled u S k) F (· • x) ≤ 2*k * visits (errors u.rel S) (D*F) (· • x) := by
  apply class_visits u
  intro g
  rw [part_edge]
  by_cases bad : g • x ∈ spoiled u S k
  · exact (Finset.card_filter_le _ _).trans bad
  have empty : part u (spoiled u S k) (g • x) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨b,h⟩ := (mem_part _ _ _ _).mp hy
    exact bad ((spoiled_iff u S k ((mem_block _ _ _).mp b)).mpr h)
  rw [empty,Finset.card_empty]
  exact Nat.zero_le _

/-- If a good cell is too small to reserve anything, it has empty
boundary. Its whole orbit therefore consists of good points. -/
theorem enough_size (gen : GeneratesOn S X) {x : X} (good : x ∉ spoiled u S k)
    (touch : ∃ a : G, a • x ∈ spoiled u S k) : 2*k ≤ (block u x).card := by
  by_contra! small
  have zero : (edge S u x).card = 0 := by
    by_contra ne
    apply good
    exact small.le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne))
  have stable : ∀ g ∈ S, MapsTo (fun y : X => g • y) (↑(block u x) : Set X) (↑(block u x) : Set X) := by
    intro g hg y hy
    have r := (mem_block u x y).mp hy
    by_contra miss
    have m : y ∈ edge S u x := Finset.mem_filter.mpr
      ⟨hy,g,hg,fun t => miss ((mem_block _ _ _).mpr (u.eqv.trans r t))⟩
    exact (Finset.card_pos.mpr ⟨y,m⟩).ne' zero
  obtain ⟨a,bad⟩ := touch
  have r := gen _ stable a ((mem_block u x x).mpr (u.eqv.refl _))
  exact good ((spoiled_iff u S k ((mem_block _ _ _).mp r)).mpr bad)

theorem reserve_count (gen : GeneratesOn S X) (hk : 0 < k) (R : Set X)
    (size : ∀ y ∉ spoiled u S k, (part u R y).card = (block u y).card / (2*k))
    (F : Finset G) (x : X) (touch : ∃ a : G, a • x ∈ spoiled u S k) :
    visits (spoiled u S k)ᶜ F (· • x) ≤ 4*k * visits R (D*F) (· • x) := by
  apply class_visits u
  intro g
  by_cases bad : g • x ∈ spoiled u S k
  · have empty : part u (spoiled u S k)ᶜ (g • x) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨b,h⟩ := (mem_part _ _ _ _).mp hy
      exact h ((spoiled_iff u S k ((mem_block _ _ _).mp b)).mp bad)
    rw [empty,Finset.card_empty]
    exact Nat.zero_le _
  have hi := enough_size u S k gen bad (by
    obtain ⟨a,h⟩ := touch
    exact ⟨a*g⁻¹,by simpa [mul_smul]⟩)
  have less (A : Set X) : (part u A (g • x)).card ≤ (block u (g • x)).card :=
    Finset.card_filter_le ..
  refine (less _).trans ?_
  rw [size _ bad]
  have hn : 0 < 2*k := by omega
  have low := Nat.div_pos hi hn
  exact (Nat.lt_mul_div_succ _ hn).le.trans (by
    rw [show 4*k = 2*k*2 by omega,Nat.mul_assoc (2*k) 2]
    exact Nat.mul_le_mul_left _ (by omega))

def budget (k : ℕ) := 2 * (8*k+1) * (2*k)

theorem budget_pos (hk : 0 < k) : 0 < budget k :=
  Nat.mul_pos (by omega) (by omega)

theorem supply {B : ℕ → Finset G} (f : LeftFolner B)
    (gen : GeneratesOn S X) (hk : 0 < k) (R : Set X)
    (size : ∀ y ∉ spoiled u S k, (part u R y).card = (block u y).card / (2*k))
    {L : Finset G} {m : X → X → ℝ}
    (t : IsTransfer L (errors u.rel S) univ (budget k) m) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ x, 2*visits (spoiled u S k) F (· • x) ≤ visits R F (· • x) := by
  let T := insert 1 (L*(D*D))
  obtain ⟨U,ne,lt⟩ := comparison_amenable f T (Finset.mem_insert_self ..) 1 zero_lt_one
  have small : (L*(D*(D*U))).card ≤ 2*U.card := by
    rw [← mul_assoc,← mul_assoc]
    have sub : (L*D*D)*U ⊆ T * U := by
      rw [mul_assoc L D D]
      intro v hv
      obtain ⟨q,hq,b,hb,rfl⟩ := Finset.mem_mul.mp hv
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_insert_of_mem hq,_,hb,rfl⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have sub : U ⊆ D*U := fun z hz => Finset.mem_mul.mpr ⟨1,u.one,_,hz,one_mul _⟩
  refine ⟨D*U,ne.mono sub,?_⟩
  intro x
  let C := spoiled u S k
  let v (A : Set X) (P : Finset G) := visits A P (· • x)
  have low : (8*k+1)*v C (D*U) ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by omega)
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (spoiled_count u S k (D*U) x)).trans ?_
    rw [← Nat.mul_assoc]
    have less (A : Set X) (F : Finset G) : visits A F (· • x) ≤ F.card := Finset.card_filter_le ..
    exact (lemma3 t (D*(D*U)) x).trans ((less _ _).trans small)
  by_cases touch : ∃ a : G, a • x ∈ C
  swap
  · have e : v C (D*U) = 0 := by
      unfold v visits
      rw [Finset.filter_false_of_mem (fun g _ h => touch ⟨g,h⟩),Finset.card_empty]
    change 2*v C (D*U) ≤ _
    rw [e,mul_zero]
    exact Nat.zero_le _
  have hi : U.card ≤ v C (D*U) + 4*k * v R (D*U) := by
    have eq : v C U + v Cᶜ U = U.card := by
      unfold v visits
      convert Finset.card_filter_add_card_filter_not (s := U) (fun g => g • x ∈ C) using 1
      congr 2
      ext g
      simp
    rw [← eq]
    exact Nat.add_le_add (Finset.card_le_card (Finset.monotone_filter_left _ sub))
      (reserve_count u S k gen hk R size U x touch)
  have cmp := low.trans hi
  rw [Nat.add_mul,one_mul,Nat.add_comm] at cmp
  have h := Nat.le_of_add_le_add_left cmp
  rw [show 8*k = 4*k*2 by omega,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

end SparseErrors.Tiles
