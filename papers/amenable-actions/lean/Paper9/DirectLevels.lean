import Paper9.Binary
import Paper9.PrimaryTower

/-! Section 5.1. Number the trivial subgroup by zero and each cyclic
level by the exponent of its order. A replacement of a generator by a
multiple of a lower-level element still generates the whole level. -/

open Set
noncomputable section
namespace Paper9

structure PrueferLevels (G : Type) [CommGroup G] where
  p : ℕ
  prime : p.Prime
  u : ℕ → G
  ord : ∀ n, orderOf (u n) = p^(n+1)
  root : ∀ n, (u (n+1))^p = u n
  cover : ∀ x, ∃ n, x ∈ Subgroup.zpowers (u n)

namespace PrueferLevels

variable {G : Type} [CommGroup G] (T : PrueferLevels G)

def H : ℕ → Subgroup G
  | 0 => ⊥
  | n+1 => Subgroup.zpowers (T.u n)

lemma mono : Monotone T.H := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact bot_le
  · exact Tower.cyclic_mono T.root (Nat.le_succ n)

lemma finite (n : ℕ) : Finite (T.H n) := by
  cases n with
  | zero => rw [H]; infer_instance
  | succ n => exact (Tower.finite_level T.prime T.ord n).finite_zpowers

lemma size (n : ℕ) : Nat.card (T.H n) = T.p^n := by
  cases n with
  | zero => simp [H]
  | succ n => exact (Nat.card_zpowers _).trans (T.ord n)

lemma covers (g : G) : ∃ k, g ∈ T.H k := by
  obtain ⟨n,hn⟩ := T.cover g
  exact ⟨n+1,hn⟩

open scoped Classical in
def index (g : G) := Nat.find (T.covers g)

lemma mem_index (g : G) : g ∈ T.H (T.index g) := by
  classical
  exact Nat.find_spec (T.covers g)

lemma index_le {j : ℕ} {g : G} (h : g ∈ T.H j) : T.index g ≤ j := by
  classical
  exact Nat.find_min' (T.covers g) h

/-- If g has first level k and h lies below it, then any subgroup
containing h⁻¹g already contains the full cyclic group at level k. -/
lemma generates {g h : G} {j : ℕ} (hj : j < T.index g) (hh : h ∈ T.H j)
    {L : Subgroup G} (hm : h⁻¹*g ∈ L) : T.H (T.index g) ≤ L := by
  cases e : T.index g with
  | zero => exact bot_le
  | succ k =>
    have hlow : j ≤ k := by omega
    have hn : h⁻¹*g ∉ T.H k := by
      intro he
      have hg : g ∈ T.H k := by
        simpa using (T.H k).mul_mem (T.mono hlow hh) he
      have := T.index_le hg
      omega
    have hearly (i : ℕ) (hi : i < k) : T.u i ∈ T.H k :=
      T.mono (show i+1 ≤ k from hi) (Subgroup.mem_zpowers _)
    obtain ⟨n,hmem⟩ := T.cover (h⁻¹*g)
    exact Subgroup.zpowers_le.mpr (Tower.recover T.prime T.ord T.root hearly hn hm hmem)

lemma cyclic_index (g : G) : T.H (T.index g) = Subgroup.zpowers g := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (T.mem_index g))
  rcases Nat.eq_zero_or_pos (T.index g) with he|he
  · rw [he,H]
    exact bot_le
  · exact T.generates he ((T.H 0).one_mem) (by simp)

/-- The condition used by the shift test examines only the indicated
finite set of coordinates. -/
def flat (x : G → Bool) (j : ℕ) : Prop :=
  ∀ a ∈ T.H j, ∀ b ∈ T.H j, x a = x b

lemma flat_mono {x : G → Bool} {i j : ℕ} (e : i ≤ j) (h : T.flat x j) : T.flat x i :=
  fun a ha b hb => h a (T.mono e ha) b (T.mono e hb)

lemma flat_shift {x : G → Bool} {j : ℕ} {g : G} (hg : g ∈ T.H j) (h : T.flat x j) :
    T.flat (binaryShift g x) j := fun _ ha _ hb =>
  h _ ((T.H j).mul_mem ((T.H j).inv_mem hg) ha) _ ((T.H j).mul_mem ((T.H j).inv_mem hg) hb)

lemma flat_clopen (j : ℕ) : IsClopen {x | T.flat x j} := by
  let : Finite (T.H j) := T.finite j
  have he : {x | T.flat x j} =
      ⋂ a : T.H j, ⋂ b : T.H j, {x : G → Bool | x a = x b} := by
    ext x
    simp only [mem_ofPred_eq,flat,mem_iInter,Subtype.forall]
  rw [he]
  refine isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b => ?_
  exact (isClopen_discrete {v : Bool × Bool | v.1 = v.2}).preimage
    (f := fun x : G → Bool => (x a,x b)) ((continuous_apply (a:G)).prodMk (continuous_apply (b:G)))

/-- §5.1. Every proper subgroup is exactly one cyclic level.
Find the first level that is not contained in the subgroup. -/
theorem proper_subgroup (L : Subgroup G) (h : L ≠ ⊤) :
    ∃! k, L = T.H k := by
  classical
  have miss : ∃ n, ¬ T.H n ≤ L := by
    by_contra! hall
    apply h
    exact top_unique fun x _ => hall _ (T.mem_index x)
  have hn := Nat.find_spec miss
  cases e : Nat.find miss with
  | zero =>
    rw [e,H] at hn
    exact (hn bot_le).elim
  | succ k =>
    have low : T.H k ≤ L := by
      exact of_not_not (Nat.find_min miss (show k < Nat.find miss by omega))
    have high : L ≤ T.H k := by
      intro x hx
      have le : T.index x ≤ k := by
        by_contra! gt
        apply hn
        rw [e]
        exact (T.mono gt).trans ((T.cyclic_index x).le.trans (Subgroup.zpowers_le.mpr hx))
      exact T.mono le (T.mem_index x)
    have eq := le_antisymm high low
    refine ⟨k,eq,fun j hj => ?_⟩
    apply Nat.pow_right_injective T.prime.two_le
    change T.p^j = T.p^k
    change L = T.H j at hj
    rw [← T.size, ← T.size, ← hj, ← eq]

end PrueferLevels
end Paper9
