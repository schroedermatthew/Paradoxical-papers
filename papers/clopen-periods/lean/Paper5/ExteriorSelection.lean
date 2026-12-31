import Paper5.ExteriorRose

/-! # Selecting the exterior generators (§13.3)

The singleton case of the spare-boundary estimate leaves at most
one prescribed incident edge. Take the initial segment in generator order.
Any omitted eligible generator comes after every chosen generator.
-/

noncomputable section
namespace Paper5.Exterior
open Classical Finset Cayley

variable {G : Type} [Group G] {k : ℕ} {d : Basis G k}

def early (i : Fin (k+1)) : Index k := ⟨i.val,by omega⟩
theorem early_inj : Function.Injective (early (k := k)) :=
  fun _ _ h => Fin.ext (congrArg (fun t : Index k => t.val) h)

def lead (k : ℕ) : Finset (Index k) := univ.image early
def GoodPick (E : Finset (Index k)) (n : ℕ) (P : Finset (Index k)) : Prop :=
  P ⊆ E ∧ P.card = n ∧ k ≤ (lead k ∩ P).card

def pick (E : Finset (Index k)) (n : ℕ) : Finset (Index k) :=
  (E.sort.take n).toFinset

theorem pick_before {E : Finset (Index k)} {n : ℕ} {i j : Index k}
    (hi : i ∈ pick E n) (hj : j ∈ E) (hn : j ∉ pick E n) : i ≤ j := by
  have h := E.pairwise_sort (· ≤ ·)
  rw [← List.take_append_drop n (E.sort (· ≤ ·))] at h
  have hm : j ∈ E.sort.drop n := by
    have he : j ∈ E.sort := (E.mem_sort (· ≤ ·)).mpr hj
    rw [← List.take_append_drop n (E.sort (· ≤ ·)),List.mem_append] at he
    exact he.resolve_left (fun h => hn (List.mem_toFinset.mpr h))
  exact (List.pairwise_append.mp h).2.2 _ (List.mem_toFinset.mp hi) _ hm

theorem picked {E : Finset (Index k)} {n : ℕ} (h : (univ \ E).card ≤ 1)
    (a : k ≤ n) (b : n ≤ k+2) : GoodPick E n (pick E n) := by
  have e : k+2 ≤ E.card := by
    have t := card_le_card_sdiff_add_card (s := (univ : Finset (Index k))) (t := E)
    simp only [card_univ,Fintype.card_fin,Index] at t
    omega
  have f : k ≤ (lead k ∩ E).card := by
    have l : (lead k).card = k+1 := by
      rw [lead,card_image_of_injective _ early_inj,card_univ,Fintype.card_fin]
    have q := card_sdiff_add_card_inter (lead k) E
    have r := card_le_card (show lead k \ E ⊆ univ \ E from
      fun i h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩)
    omega
  have card : (pick E n).card = n := by
    rw [pick,List.toFinset_card_of_nodup (E.sort_nodup (· ≤ ·)).take,
      List.length_take,length_sort,min_eq_left (b.trans e)]
  refine ⟨fun i hi => (E.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)),card,?_⟩
  by_cases sub : pick E n ⊆ lead k
  · rwa [inter_eq_right.mpr sub,card]
  obtain ⟨i,hi,hn⟩ := not_subset.mp sub
  apply f.trans
  apply card_le_card
  intro j hj
  obtain ⟨hl,he⟩ := mem_inter.mp hj
  refine mem_inter.mpr ⟨hl,?_⟩
  by_contra hm
  have le := pick_before hi he hm
  obtain ⟨t,_,rfl⟩ := mem_image.mp hl
  exact hn (mem_image.mpr ⟨⟨i.val,lt_of_le_of_lt le t.isLt⟩,mem_univ _,Fin.ext rfl⟩)

structure Input (d : Basis G k) where
  P : Set G
  h : G → G → ℤ
  hk : 2 ≤ k
  good : Good d.S 1 (2*((k:ℝ)+3)-7/2) P
  valid : Valid d.S 1 h
  binary : ∀ x i, h x (d.pos i) = 0 ∨ h x (d.pos i) = 1
  fixed : ∀ x ∈ P, divAt d.S h x = (k : ℤ)
  zero : ∀ x ∉ P, ∀ s ∈ d.S, x*s ∉ P → h x s = 0

namespace Input
variable (u : Input d)

def b (x : G) := (k : ℤ) - divAt d.S u.h x
def eligible (x : G) := univ.filter fun i => x*d.pos i ∉ u.P
def selected (x : G) := if x ∈ u.P then ∅ else pick (u.eligible x) ((u.b x).toNat+1)

theorem one {x} (hx : x ∉ u.P) : (arcs d.S {x} u.P).card ≤ 1 := by
  have h := u.good {x} (by simp [hx])
  have ub := edges_le d.S {x} (({x} : Finset G) : Set G)ᶜ
  simp only [spareBoundary,boundary,card_singleton,Nat.cast_one,mul_one,one_mul,edges,
    d.card,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at h ub
  by_contra! t
  have low : (2:ℝ) ≤ ((arcs d.S {x} u.P).card : ℝ) := by exact_mod_cast t
  linarith

theorem unique {x} (hx : x ∉ u.P) {s t : G} (hs : s ∈ d.S) (ht : t ∈ d.S)
    (a : x*s ∈ u.P) (b : x*t ∈ u.P) : s = t :=
  congrArg Prod.snd (card_le_one.mp (u.one hx) (x,s)
    ((mem_arcs _ _ _ _ _).mpr ⟨⟨mem_singleton_self _,hs⟩,a⟩) (x,t)
    ((mem_arcs _ _ _ _ _).mpr ⟨⟨mem_singleton_self _,ht⟩,b⟩))

theorem room {x} (hx : x ∉ u.P) : k-1 ≤ u.b x ∧ u.b x ≤ k+1 := by
  have t : |divAt d.S u.h x| ≤ 1 := by
    by_cases h : ∃ s ∈ d.S, x*s ∈ u.P
    · obtain ⟨s,hs,a⟩ := h
      rw [divAt,sum_eq_single_of_mem s hs]
      · exact (u.valid _ _ hs).1
      · exact fun j hj ne => u.zero x hx _ hj (fun t => ne (u.unique hx hj hs t a))
    · push Not at h
      rw [divAt,sum_eq_zero (fun s hs => u.zero _ hx s hs (h s hs))]
      simp
  obtain ⟨l,r⟩ := abs_le.mp t
  unfold b
  omega

theorem spec {x} (hx : x ∉ u.P) :
    GoodPick (u.eligible x) ((u.b x).toNat+1) (u.selected x) := by
  rw [selected,ite_eq_right hx]
  have h := u.room hx
  apply picked _ (by omega) (by omega)
  rw [card_le_one]
  intro i hi j hj
  have a : x*d.pos i ∈ u.P := by simpa [eligible] using hi
  have b : x*d.pos j ∈ u.P := by simpa [eligible] using hj
  exact (Prod.mk.inj (d.injective (u.unique hx (d.mem (i,true)) (d.mem (j,true)) a b))).1

theorem nonempty (x) : (u.selected x).Nonempty ↔ x ∉ u.P := by
  constructor
  · intro e h
    simp [selected,h] at e
  intro h
  rw [← card_pos,(u.spec h).2.1]
  omega

theorem enough (x : G) (h : x ∉ u.P) : 2 ≤ (u.selected x).card := by
  rw [(u.spec h).2.1]
  have := u.room h
  have := u.hk
  omega

theorem endpoints {x i} (hi : i ∈ u.selected x) : x ∉ u.P ∧ x*d.pos i ∉ u.P := by
  have h := (u.nonempty x).mp ⟨i,hi⟩
  exact ⟨h,(mem_filter.mp ((u.spec h).1 hi)).2⟩

end Input

/-- §13.4 counts the actual selected generators in the first k+1. -/
theorem selected_overlap (u w : Input d) {x : G} (hu : x ∉ u.P) (hw : x ∉ w.P) :
    k-1 ≤ ((lead k ∩ u.selected x) ∩ (lead k ∩ w.selected x)).card := by
  have cu := (u.spec hu).2.2
  have cw := (w.spec hw).2.2
  have hun : (lead k ∩ u.selected x) ∪ (lead k ∩ w.selected x) ⊆ lead k :=
    union_subset inter_subset_left inter_subset_left
  have cb : (lead k).card ≤ k+1 := by
    unfold lead
    exact card_image_le.trans (by simp)
  have c := (card_le_card hun).trans cb
  have e := card_union_add_card_inter (lead k ∩ u.selected x) (lead k ∩ w.selected x)
  omega

end Paper5.Exterior
