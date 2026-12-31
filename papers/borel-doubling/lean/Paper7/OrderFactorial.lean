import Paper7.OrderContract
import Paper7.OrderActions

/-! # Paper 7, §8.4. Simultaneously compatible finite partitions

Each larger factorial row is a concatenation of rows from the previous
stage. For each k the k-division is obtained by cutting a sufficiently late
factorial row. All later stages give the identical ordered k-division.
-/

noncomputable section
open Classical Function
namespace Paper7.Ordering
open Pairing

variable {X I : Type*} [MeasurableSpace X] {R : X → X → Prop}

/-- Divisions indexed by all positive sizes with exact compatibility of
the orders and a separate uniform diameter bound at each size. -/
structure Compatible (R : X → X → Prop) where
  lists : ∀ k : ℕ, 0 < k → Rows X k
  diameter : ∀ k hk, ∃ d, Diameter R d (lists k hk)
  cut : ∀ k m hk hm (hd : k ∣ m), (lists m hm).cut hk hd = lists k hk

namespace Ladder

abbrev size (n : ℕ) := (n+1).factorial

def Level (R : X → X → Prop) (n : ℕ) :=
  {L : Rows X (size n) // ∃ d, Diameter R d L}

def start (R : X → X → Prop) : Level R 0 :=
  ⟨{ pos := fun _ => ⟨0,by decide⟩
     row := fun x _ => x
     index := by
       intro i
       have hi : (⟨0,by decide⟩ : Fin (size 0)) = i := Subsingleton.elim (α := Fin 1) _ _
       simp [hi]
     entry := fun _ => measurable_id
     self := fun _ => rfl
     position := fun _ _ => Subsingleton.elim (α := Fin 1) _ _
     same := fun _ _ => rfl },
   0,fun _ _ _ => Steps.stay _⟩

theorem divides {a b : ℕ} (hle : a ≤ b) : size a ∣ size b :=
  Nat.factorial_dvd_factorial (Nat.succ_le_succ hle)

variable [Fintype I] (F : Forest I X) (hr : BorelChoice F.rank)
  (hg : ∀ i x, Steps R 1 x (F.g i x))

include hr hg in
theorem extend (n : ℕ) (L : Level R n) :
    ∃ M : Level R (n+1),
      M.val.cut (Nat.factorial_pos _) (divides (Nat.le_succ n)) = L.val := by
  obtain ⟨d,hd⟩ := L.property
  obtain ⟨M,he,hm⟩ := Contract.enlarge L.val F (m := n+2) (Nat.factorial_pos _) (by omega)
    hr hd hg
  exact ⟨⟨M,_,hm⟩,he⟩

def stage : ∀ n, Level R n
  | 0 => start R
  | n+1 => (extend F hr hg n (stage n)).choose

theorem cut_stage (n : ℕ) :
    (stage F hr hg (n+1)).val.cut (Nat.factorial_pos _) (divides (Nat.le_succ n)) =
      (stage F hr hg n).val := (extend F hr hg n _).choose_spec

/-- The resulting k-cut is independent of how far up we go in the tower. -/
theorem stable (k : ℕ) (hk : 0 < k) (a b : ℕ) (ha : k ∣ size a) (hab : a ≤ b) :
    (stage F hr hg b).val.cut hk (ha.trans (divides hab)) =
      (stage F hr hg a).val.cut hk ha := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have he := Rows.cut_cut (stage F hr hg (b+1)).val hk (Nat.factorial_pos (b+1))
      (ha.trans (divides hb)) (divides (Nat.le_succ b))
    rw [cut_stage] at he
    exact he.symm.trans ih

def result : Compatible R where
  lists k hk := (stage F hr hg k).val.cut hk (Nat.dvd_factorial hk (Nat.le_succ k))
  diameter k hk := by
    obtain ⟨d,hd⟩ := (stage F hr hg k).property
    exact ⟨d,Rows.cut_diameter _ hk _ hd⟩
  cut k m hk hm hd := by
    rw [Rows.cut_cut]
    exact stable F hr hg k hk k m (Nat.dvd_factorial hk (Nat.le_succ k))
      (Nat.le_of_dvd hm hd)

end Ladder

/-- Equal positions in all rows give Borel equivalent parts of the space. -/
theorem Rows.exchange {k d : ℕ} (L : Rows X k) (h : Diameter R d L) (i j : Fin k) :
    ∃ σ : X ≃ᵐ X, (∀ x, Steps R d x (σ x)) ∧
      Set.BijOn σ {x | L.pos x = i} {x | L.pos x = j} := by
  let σ := L.permute (Equiv.swap i j)
  have ps (x : X) : L.pos (σ x) = Equiv.swap i j (L.pos x) := L.position _ _
  refine ⟨σ,?_,?_,σ.injective.injOn,?_⟩
  · intro x
    have he := h x (L.pos x) (Equiv.swap i j (L.pos x))
    rw [L.self] at he
    exact he
  · intro x hx
    change L.pos x = i at hx
    change L.pos (σ x) = j
    rw [ps,hx,Equiv.swap_apply_left]
  · intro x hx
    change L.pos x = j at hx
    refine ⟨σ.symm x,?_,σ.apply_symm_apply x⟩
    have he := ps (σ.symm x)
    rw [σ.apply_symm_apply,hx] at he
    exact (Equiv.swap i j).injective (he.symm.trans (Equiv.swap_apply_left i j).symm)

section Action

variable {G Y J : Type} [Group G] [MulAction G Y] [MeasurableSpace Y]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
  [BorelSpace Y] [ContinuousConstSMul G Y]

theorem compatible_divisions [Fintype J] (s : J → G)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G Y) :
    Nonempty (Compatible (Generator s (X := Y))) := by
  obtain ⟨_,h⟩ := Flow.surplus_packs no
  obtain ⟨F,hr,hf⟩ := forest_of_packing s hgen (fun u => (continuous_const_smul u).measurable) h
  exact ⟨Ladder.result F hr hf⟩

theorem compatible_finite (no : ¬ Flow.HasProbability G Y) :
    ∃ (m : ℕ) (s : Fin m × Bool → G), (∀ i, ∃ j, s j = (s i)⁻¹) ∧
      Nonempty (Compatible (Generator s (X := Y))) := by
  obtain ⟨_,h⟩ := Flow.surplus_packs no
  obtain ⟨m,s,F,hs,hr,hf⟩ := forest_finite_moves (fun u => (continuous_const_smul u).measurable) h
  exact ⟨m,s,hs,⟨Ladder.result F hr hf⟩⟩

end Action
end Paper7.Ordering
