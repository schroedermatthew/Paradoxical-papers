import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Paper 7, §9.3. Traversing a finite set connected in the square

A parity bit at each visit pays for the extra edge at an odd-to-even join.
The two adjacent bounds telescope, so a jump of two positions costs at most
five tree edges. All lengths below are measured in the original graph.
-/

noncomputable section
open Classical

namespace Paper7.Ordering

variable {X : Type*}

/-- At most n steps, allowing both directions of each edge. -/
inductive Steps (R : X → X → Prop) : ℕ → X → X → Prop
  | stay (x) : Steps R 0 x x
  | edge {x y} : R x y → Steps R 1 x y
  | rev {x y n} : Steps R n x y → Steps R n y x
  | join {x y z m n k} : Steps R m x y → Steps R n y z → m+n ≤ k → Steps R k x z

variable {R : X → X → Prop} {x y z : X} {m n : ℕ}

theorem Steps.weaken (h : Steps R m x y) (hmn : m ≤ n) : Steps R n x y :=
  h.join (.stay _) (by omega)

theorem Steps.mono {S : X → X → Prop} (h : Steps R m x y)
    (hh : ∀ x y, R x y → Steps S 1 x y) : Steps S m x y := by
  induction h with
  | stay _ => exact .stay _
  | edge h => exact hh _ _ h
  | rev _ ih => exact ih.rev
  | join _ _ h a b => exact a.join b h

/-- Connectivity expressed by propagation of any predicate along square edges. -/
def Connected (R : X → X → Prop) (S : Finset X) : Prop :=
  ∀ P : X → Prop, (∀ u ∈ S, ∀ v ∈ S, Steps R 2 u v → P u → P v) →
    ∀ u ∈ S, ∀ v ∈ S, P u → P v

/-- A tree rooted at x on the indicated finite set. Joining attaches a child
at the root, retaining the previously attached children. -/
inductive Tree (R : X → X → Prop) : X → Finset X → Prop
  | leaf (x : X) : Tree R x {x}
  | attach {x y : X} {S T : Finset X} : Tree R x S → Tree R y T → Disjoint S T →
      Steps R 2 x y → Tree R x (S ∪ T)

variable {S T : Finset X}

theorem Tree.root (h : Tree R x S) : x ∈ S := by
  induction h with
  | leaf => simp
  | attach _ _ _ _ ih _ => exact Finset.mem_union_left _ ih

/-- Add a new leaf at an arbitrary existing vertex. -/
theorem Tree.grow (h : Tree R x S) (hy : y ∈ S) (hz : z ∉ S) (e : Steps R 2 y z) :
    Tree R x (insert z S) := by
  induction h with
  | leaf x =>
    obtain rfl := Finset.mem_singleton.mp hy
    simpa [Finset.pair_comm] using Tree.attach (Tree.leaf y) (Tree.leaf z) (by simpa [eq_comm] using hz) e
  | @attach x w S T h₁ h₂ dis ew ih₁ ih₂ =>
    rw [Finset.mem_union] at hy hz
    rcases hy with hy | hy
    · rw [← Finset.insert_union]
      exact Tree.attach (ih₁ hy (fun h => hz (.inl h))) h₂
        (Finset.disjoint_insert_left.mpr ⟨fun h => hz (.inr h),dis⟩) ew
    · rw [← Finset.union_insert]
      exact Tree.attach h₁ (ih₂ hy (fun h => hz (.inr h)))
        (Finset.disjoint_insert_right.mpr ⟨fun h => hz (.inl h),dis⟩) ew

theorem Connected.spanning (h : Connected R S) (hx : x ∈ S) : Tree R x S := by
  let F := S.powerset.filter (Tree R x)
  have ne : F.Nonempty :=
    ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
      Tree.leaf x⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image F Finset.card ne
  obtain ⟨sub,htr⟩ := Finset.mem_filter.mp hT
  have hs := Finset.mem_powerset.mp sub
  have close : ∀ u ∈ S, ∀ v ∈ S, Steps R 2 u v → u ∈ T → v ∈ T := by
    intro u _ v hv e hu
    by_contra hn
    have mem : insert v T ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hs), htr.grow hu hn e⟩
    have hh := hmax _ mem
    rw [Finset.card_insert_of_notMem hn] at hh
    omega
  have eq : S = T := Finset.Subset.antisymm (fun _ hv =>
    h (· ∈ T) close x hx _ hv htr.root) hs
  exact eq.symm ▸ htr

/-- The bit is true at odd depth. The two end costs telescope at joins. -/
def Jump (R : X → X → Prop) (p q : X × Bool) :=
  Steps R (4 + 2*p.2.toNat - 2*q.2.toNat) p.1 q.1

structure Tour (R : X → X → Prop) (x : X) (S : Finset X) (b : Bool)
    (l : List (X × Bool)) : Prop where
  nonempty : l ≠ []
  covers : (l.map Prod.fst).toFinset = S
  unique : (l.map Prod.fst).Nodup
  chain : l.IsChain (Jump R)
  start : ∀ p ∈ l.head?, p.2.toNat ≤ b.toNat ∧
    Steps R (2*b.toNat - 2*p.2.toNat) x p.1
  finish : ∀ p ∈ l.getLast?, b.toNat ≤ p.2.toNat ∧
    Steps R (2*p.2.toNat - 2*b.toNat) p.1 x

private theorem merge {l r : List (X × Bool)} (a : Tour R x S false l)
    (b : Tour R y T true r) (hd : Disjoint S T) (e : Steps R 2 x y) :
    (l.map Prod.fst ++ r.map Prod.fst).Nodup ∧ (l ++ r).IsChain (Jump R) := by
  refine ⟨a.unique.append b.unique ?_, a.chain.append b.chain ?_⟩
  · intro z hz hz'
    rw [← a.covers, ← b.covers] at hd
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hz')
  · intro p hp q hq
    obtain ⟨_,h₁⟩ := a.finish p hp
    obtain ⟨_,h₂⟩ := b.start q hq
    have := Bool.toNat_le q.2
    simp only [Bool.toNat_false, Bool.toNat_true] at h₁ h₂
    exact (h₁.join e le_rfl).join h₂ (by omega)

theorem Tree.tour (h : Tree R x S) (b : Bool) : ∃ l, Tour R x S b l := by
  induction h generalizing b with
  | leaf x =>
    refine ⟨[(x,b)], by constructor <;> simp [Steps.stay]⟩
  | @attach x y S T h₁ h₂ hd e ih₁ ih₂ =>
    cases b with
    | false =>
      obtain ⟨l,a⟩ := ih₁ false
      obtain ⟨r,b⟩ := ih₂ true
      obtain ⟨hu,hc⟩ := merge a b hd e
      refine ⟨l ++ r, by simp [a.nonempty], by simp [a.covers,b.covers],
        by rwa [List.map_append], hc, ?_, ?_⟩
      · simpa [List.head?_append, List.head?_eq_some_head a.nonempty] using a.start
      · intro p hp
        rw [List.getLast?_append,List.getLast?_eq_some_getLast b.nonempty] at hp
        have h' : p ∈ r.getLast? := by rw [List.getLast?_eq_some_getLast b.nonempty]; exact hp
        obtain ⟨hle,hstep⟩ := b.finish p h'
        simp only [Bool.toNat_true] at hle hstep
        exact ⟨Nat.zero_le _,hstep.join e.rev (by simp; omega)⟩
    | true =>
      obtain ⟨l,a⟩ := ih₂ false
      obtain ⟨r,b⟩ := ih₁ true
      obtain ⟨hu,hc⟩ := merge a b hd.symm e.rev
      refine ⟨l ++ r, by simp [a.nonempty], by simp [a.covers,b.covers,Finset.union_comm],
        by rwa [List.map_append], hc, ?_, ?_⟩
      · intro p hp
        rw [List.head?_append,List.head?_eq_some_head a.nonempty] at hp
        have h' : p ∈ l.head? := by rw [List.head?_eq_some_head a.nonempty]; exact hp
        obtain ⟨hle,hstep⟩ := a.start p h'
        simp only [Bool.toNat_false] at hle hstep
        exact ⟨Bool.toNat_le _, e.join hstep (by simp; omega)⟩
      · simpa [List.getLast?_append,List.getLast?_eq_some_getLast b.nonempty] using b.finish

/-- Ordered list with the two bounds needed for cutting and closing cycles. -/
structure Ordered (R : X → X → Prop) (l : List X) : Prop where
  unique : l.Nodup
  one : ∀ i (h : i+1 < l.length), Steps R 6 l[i] l[i+1]
  two : ∀ i (h : i+2 < l.length), Steps R 10 l[i] l[i+2]

theorem Connected.order (h : Connected R S) : ∃ l, l.toFinset = S ∧ Ordered R l := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨[], rfl, by constructor <;> simp⟩
  obtain ⟨l,t⟩ := (h.spanning hx).tour false
  refine ⟨l.map Prod.fst, t.covers, t.unique, ?_, ?_⟩
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    have := Bool.toNat_le l[i].2
    exact (t.chain.getElem i hi).weaken (by omega)
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    have ha := t.chain.getElem i (by omega)
    have hb := t.chain.getElem (i+1) hi
    have := Bool.toNat_le l[i].2
    have := Bool.toNat_le l[i+1].2
    have := Bool.toNat_le l[i+2].2
    exact Steps.join ha hb (by omega)

end Paper7.Ordering
