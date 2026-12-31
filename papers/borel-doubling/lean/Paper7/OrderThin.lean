import Mathlib.Order.SuccPred.Nat
import Paper7.OrderTour

/-!
# Paper 7, §10.1. Traversing a finite attached tree

Subdivide each edge once, then use the square traversal of §9.3 on just
the original vertices. Each pair of subdivision steps costs at most one
original step. The first entry is the root, the last is adjacent or equal.
-/

noncomputable section
open Classical
namespace Paper7.Ordering
variable {X : Type*} {R : X → X → Prop}

theorem Steps.zero_eq {x y : X} (h : Steps R 0 x y) : x = y := by
  generalize he : 0 = n at h
  induction h with
  | stay => rfl
  | edge => omega
  | rev _ ih => exact (ih he).symm
  | join _ _ h a b => exact (a (by omega)).trans (b (by omega))

namespace Subdivision

abbrev Point (X : Type*) := X × X × Bool
def old (x : X) : Point X := (x,x,false)
def Link (R : X → X → Prop) (p q : Point X) :=
  ∃ x y, R x y ∧ (p = old x ∨ p = old y) ∧ q = (x,y,true)
def Cost (R : X → X → Prop) (x : X) (n : ℕ) (p : Point X) :=
  ∃ a d, Steps R d x a ∧ (a = p.1 ∨ (p.2.2 = true ∧ a = p.2.1)) ∧
    2*d + p.2.2.toNat ≤ n

theorem Cost.increase {x : X} {p : Point X} {n m : ℕ}
    (h : Cost R x n p) (hle : n ≤ m) : Cost R x m p := by
  obtain ⟨a,d,ha,he,hd⟩ := h
  exact ⟨a,d,ha,he,hd.trans hle⟩

theorem transit {p q : Point X} {m} (h : Steps (Link R) m p q) (x : X) :
    (∀ n, Cost R x n p → Cost R x (n+m) q) ∧
    (∀ n, Cost R x n q → Cost R x (n+m) p) := by
  induction h with
  | stay => exact ⟨fun _ h => h,fun _ h => h⟩
  | edge e =>
    obtain ⟨u,v,he,ho,rfl⟩ := e
    constructor
    · rintro n ⟨a,d,h,ha,hd⟩
      refine ⟨a,d,h,?_,by simp; omega⟩
      rcases ho with rfl | rfl <;> simp [old] at ha ⊢ <;> simp [ha]
    · rintro n ⟨a,d,h,ha,hd⟩
      simp only [Bool.toNat_true] at hd
      simp only [true_and] at ha
      rcases ho with rfl | rfl
      · refine ⟨u,d+1,?_,Or.inl rfl,by simp [old]; omega⟩
        rcases ha with rfl | rfl
        · exact h.weaken (by omega)
        · exact h.join (Steps.edge he).rev le_rfl
      · refine ⟨v,d+1,?_,Or.inl rfl,by simp [old]; omega⟩
        rcases ha with rfl | rfl
        · exact h.join (Steps.edge he) le_rfl
        · exact h.weaken (by omega)
  | rev _ ih => exact ih.symm
  | join _ _ h a b =>
    exact ⟨fun n hn => (b.1 _ (a.1 _ hn)).increase (by omega),
      fun n hn => (a.2 _ (b.2 _ hn)).increase (by omega)⟩

theorem half {x y : X} {n} (h : Steps (Link R) (2*n) (old x) (old y)) :
    Steps R n x y := by
  obtain ⟨a,d,ha,he,hd⟩ := (transit h x).1 0 ⟨x,0,.stay _,Or.inl rfl,le_rfl⟩
  simp [old] at he hd
  exact he ▸ ha.weaken (by omega)

theorem twice {x y : X} (h : R x y) : Steps (Link R) 2 (old x) (old y) :=
  (Steps.edge (R := Link R) (y := (x,y,true)) ⟨x,y,h,Or.inl rfl,rfl⟩).join
    (Steps.edge ⟨x,y,h,Or.inr rfl,rfl⟩).rev le_rfl

end Subdivision

structure Attached (R : X → X → Prop) (x : X) (l : List X) : Prop where
  unique : l.Nodup
  start : l.head? = some x
  chain : l.IsChain (Steps R 3)
  finish : ∀ p ∈ l.getLast?, Steps R 1 p x

open Subdivision in
theorem attached {x : X} {S : Finset X} (hx : x ∈ S)
    (hc : ∀ P : X → Prop, P x → (∀ y z, z ∈ S → R y z → P y → P z) → ∀ z ∈ S, P z) :
    ∃ l, l.toFinset = S ∧ Attached R x l := by
  let _ : DecidableEq (Point X) := fun a b => propDecidable (a = b)
  let A := S.image old
  let F := A.powerset.filter (Tree (Link R) (old x))
  have ne : F.Nonempty :=
    ⟨{old x},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hx)),Tree.leaf _⟩⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image F Finset.card ne
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hT
  have sub := Finset.mem_powerset.mp hs
  have hall : ∀ z ∈ S, old z ∈ T := by
    refine hc (fun z => old z ∈ T) ht.root ?_
    intro y z hz h hy
    by_contra hn
    have mem : insert (old z) T ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_image_of_mem _ hz) sub),
        ht.grow hy hn (twice h)⟩
    have := hm _ mem
    rw [Finset.card_insert_of_notMem hn] at this
    omega
  obtain ⟨u,hu⟩ := ht.tour false
  let f := fun p : Point X × Bool => p.1.1
  have old_mem (p) (hp : p ∈ u) : old (f p) = p.1 := by
    have hm := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [hu.covers] at hm
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp (sub hm)
    change old p.1.1 = _
    rw [← hz]
    rfl
  have eq : (u.map f).map old = u.map Prod.fst := by
    rw [List.map_map]
    exact List.map_congr_left old_mem
  refine ⟨u.map f,?_,?_,?_,?_,?_⟩
  · ext z
    have hz : old z ∈ T ↔ z ∈ S := by
      refine ⟨fun h => ?_,hall _⟩
      obtain ⟨w,hw,e⟩ := Finset.mem_image.mp (sub h)
      exact (show w = z from congrArg Prod.fst e) ▸ hw
    rw [← hz,← hu.covers,← eq]
    simp [old]
  · exact List.Nodup.of_map old (eq.symm ▸ hu.unique)
  · have hp := (hu.start _ (show u.head hu.nonempty ∈ u.head? from List.head?_eq_some_head hu.nonempty)).2
    simp only [Bool.toNat_false,mul_zero,Nat.zero_sub] at hp
    rw [List.head?_map,List.head?_eq_some_head hu.nonempty]
    exact congrArg some (congrArg Prod.fst hp.zero_eq.symm)
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    apply half
    rw [old_mem _ (List.getElem_mem (by omega)),old_mem _ (List.getElem_mem hi)]
    have := Bool.toNat_le u[i].2
    exact (hu.chain.getElem i hi).weaken (by omega)
  · intro p hp
    rw [List.getLast?_map,List.getLast?_eq_some_getLast hu.nonempty] at hp
    have hlast : u.getLast hu.nonempty ∈ u.getLast? := List.getLast?_eq_some_getLast hu.nonempty
    obtain rfl : f (u.getLast hu.nonempty) = p := Option.some.inj hp
    apply half
    rw [old_mem _ (List.getLast_mem hu.nonempty)]
    have := Bool.toNat_le (u.getLast hu.nonempty).2
    exact (hu.finish _ hlast).2.weaken (by omega)

end Paper7.Ordering
