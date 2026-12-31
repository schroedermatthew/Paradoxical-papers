import Paper7.FineCutArray

/-! # Paper 7 §11.1. Decorated array stars

A tag names an alphabet symbol and a bundle index. There are at most n
arrows in either direction on an edge, so these indices may be taken
in Fin n. Distinct tags at one end use distinct pairs. An adjacent
vertex sees the same indices in the opposite direction. On a simple
edge the sole index may always be named zero. A loop pairs tags locally.
-/

noncomputable section
open Paper2.Rooted Paper7.Threshold Paper7.Ranks Set Function Classical
open Paper7.Arrays.Example (Alphabet)
namespace Paper7.TreeGame.Fine.Decor
variable {n : ℕ}

abbrev Slot (n : ℕ) := Alphabet n × Fin n

structure Label (n : ℕ) where
  src : Fin n ↪ Slot n
  dst : Fin (n+1) ↪ Slot n
  loops : ∀ k, (0,k) ∈ range src ↔ (0,k) ∈ range dst

instance : Finite (Label n) := Finite.of_injective (fun s : Label n => (s.src,s.dst)) (by
  rintro ⟨a,b,_⟩ ⟨c,d,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl)

instance : TopologicalSpace (Label n) := ⊥
instance : DiscreteTopology (Label n) := ⟨rfl⟩
instance : MeasurableSpace (Label n) := ⊤
instance : MeasurableSingletonClass (Label n) := ⟨fun _ => trivial⟩
instance : BorelSpace (Label n) := ⟨borel_eq_top_of_discrete.symm⟩

def Opp (s : Label n) (c : Palette n) (t : Label n) : Prop :=
  (∀ k, (c.succ,k) ∈ range s.src ↔ (c.succ,k) ∈ range t.dst) ∧
  (∀ k, (c.succ,k) ∈ range s.dst ↔ (c.succ,k) ∈ range t.src)

theorem Opp.flip {s t : Label n} {c} (h : Opp s c t) : Opp t c s :=
  ⟨fun i => (h.2 i).symm,fun i => (h.1 i).symm⟩

def rules (n : ℕ) : Rules (Palette n) (Label n × Bool) (4*n+1) where
  has _ _ := True
  side := Prod.snd
  allowed s c t := Opp s.1 c t.1
  bound s := by
    simpa only [Palette,Nat.card_fin] using Set.ncard_le_card {c : Palette n | True}

theorem fits {s t : Label n} {c} {b r : Bool} (e : Opp s c t) (h : r ≠ b) :
    (rules n).Fits (s,b) c (t,r) := ⟨trivial,trivial,h,e,e.flip⟩

def fill (c a : Palette n) (p : Fin n → Prop) : Fin n ↪ Slot n where
  toFun k := (if p k then c.succ else a.succ,k)
  inj' _ _ h := congrArg Prod.snd h

theorem fill_apply (c a : Palette n) (p : Fin n → Prop) (k) :
    fill c a p k = (if p k then c.succ else a.succ,k) := rfl

theorem fill_iff (c a : Palette n) (h : a ≠ c) (p : Fin n → Prop) (k) :
    (c.succ,k) ∈ range (fill c a p) ↔ p k := by
  simp only [mem_range,fill_apply,Prod.mk.injEq]
  simp [h]

theorem fill_ne (c a b : Palette n) (hb : b ≠ c) (ha : b ≠ a) (p : Fin n → Prop) (k) :
    (fill c a p k).1 ≠ b.succ := by
  simp only [fill_apply]
  split <;> simp [Ne.symm hb,Ne.symm ha]

variable [NeZero n]

def fillOut (c a b : Palette n) (hb : b ≠ c) (ha : b ≠ a) (p : Fin n → Prop) :
    Fin (n+1) ↪ Slot n where
  toFun := Fin.cases (b.succ,0) (fill c a p)
  inj' := by
    intro i j h
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp only
      [Fin.cases_zero,Fin.cases_succ] at h
    · rfl
    · exact False.elim (fill_ne _ _ _ hb ha _ _ (congrArg Prod.fst h.symm))
    · exact False.elim (fill_ne _ _ _ hb ha _ _ (congrArg Prod.fst h))
    · exact congrArg Fin.succ ((fill _ _ _).injective h)

theorem out_iff (c a b : Palette n) (hb : b ≠ c) (ha : b ≠ a) (h : a ≠ c)
    (p : Fin n → Prop) (k) :
    (c.succ,k) ∈ range (fillOut c a b hb ha p) ↔ p k := by
  rw [← fill_iff c a h p k]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.cases with
    | zero =>
      change (b.succ,(0:Fin n)) = (c.succ,k) at hi
      simp [hb] at hi
    | succ j => exact ⟨j,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.succ,hi⟩

/-- Copy both bundles on the specified color. Put all remaining tags
on two other colors. They need not be simple. -/
theorem completion (s : Label n) (c : Palette n) : ∃ t : Label n, Opp s c t := by
  have hn := NeZero.ne n
  obtain ⟨A,B,hA,hB,d,u,v,_⟩ := select_pools 0 0 {c} (a := 1) (b := 1) (by simp; omega)
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hA
  obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hB
  simp only [Finset.disjoint_singleton_left,Finset.mem_singleton] at d u v
  let p := fun k => (c.succ,k) ∈ range s.src
  let q := fun k => (c.succ,k) ∈ range s.dst
  have loops (k) : (0,k) ∈ range (fill c a q) ↔
      (0,k) ∈ range (fillOut c a b (Ne.symm v) (Ne.symm d) p) := by
    constructor
    · rintro ⟨j,hj⟩
      have h := congrArg Prod.fst hj
      simp only [fill_apply] at h
      split at h <;> simp at h
    · rintro ⟨j,hj⟩
      induction j using Fin.cases with
      | zero =>
        change (b.succ,(0:Fin n)) = (0,k) at hj
        simp at hj
      | succ j =>
        change fill c a p j = (0,k) at hj
        rw [fill_apply] at hj
        split at hj <;> simp at hj
  exact ⟨⟨_,_,loops⟩, fun k => (out_iff c a b (Ne.symm v) (Ne.symm d) (Ne.symm u) p k).symm,
    fun k => (fill_iff c a (Ne.symm u) q k).symm⟩

theorem extend (n : ℕ) [NeZero n] : (rules n).Extendible := by
  rintro ⟨s,b⟩ c _
  obtain ⟨t,h⟩ := completion s c
  exact ⟨(t,!b),fits h (by simp)⟩

def slots {m} (a : Fin m ↪ Palette n) : Fin m ↪ Slot n where
  toFun i := ((a i).succ,0)
  inj' _ _ h := a.injective (Fin.succ_injective _ (congrArg Prod.fst h))

theorem slots_apply {m} (a : Fin m ↪ Palette n) (j) :
    slots a j = ((a j).succ,0) := rfl

def central (s : Star n) : Label n where
  src := slots (sorted Star.inc Star.sizeIn s)
  dst := slots (sorted Star.out Star.sizeOut s)
  loops := by simp [mem_range,slots_apply]

theorem incoming (s : Star n) (c : Palette n) (k : Fin n) :
    (c.succ,k) ∈ range (central s).src ↔ c ∈ s.inc ∧ 0 = k := by
  simp only [central,slots_apply,mem_range,Prod.mk.injEq,Fin.succ_inj,
    exists_and_right]
  change (c ∈ range (sorted Star.inc Star.sizeIn s) ∧ _) ↔ _
  rw [range_sorted,Finset.mem_coe]

theorem outgoing (s : Star n) (c : Palette n) (k : Fin n) :
    (c.succ,k) ∈ range (central s).dst ↔ c ∈ s.out ∧ 0 = k := by
  simp only [central,slots_apply,mem_range,Prod.mk.injEq,Fin.succ_inj,
    exists_and_right]
  change (c ∈ range (sorted Star.out Star.sizeOut s) ∧ _) ↔ _
  rw [range_sorted,Finset.mem_coe]

def In (s : Label n) (c : Palette n) :=
  (∀ k, (c.succ,k) ∈ range s.src ↔ 0 = k) ∧ (∀ k, (c.succ,k) ∉ range s.dst)
def Out (s : Label n) (c : Palette n) :=
  (∀ k, (c.succ,k) ∈ range s.dst ↔ 0 = k) ∧ (∀ k, (c.succ,k) ∉ range s.src)

theorem cenIn {s : Star n} {c} (h : c ∈ s.inc) : In (central s) c := by
  simp only [In,incoming,outgoing,h,show c ∉ s.out from s.unique h]; simp
theorem cenOut {s : Star n} {c} (h : c ∈ s.out) : Out (central s) c := by
  simp only [Out,incoming,outgoing,h,show c ∉ s.inc from fun e => s.unique e h]; simp

def kinds (n : ℕ) [NeZero n] : (rules n).Kinds (Palette n) where
  tag c := c
  src c := {s | Out s.1 c ∧ s.2 = false}
  tgt c := {s | In s.1 c ∧ s.2 = true}
  src_exists c := by
    obtain ⟨s,h⟩ := (endpoints c).1
    exact ⟨(central s,false),cenOut h,rfl⟩
  tgt_exists c := by
    obtain ⟨s,h⟩ := (endpoints c).2
    exact ⟨(central s,true),cenIn h,rfl⟩
  compatible c s t hs ht := by
    refine fits ⟨fun k => ?_,fun k => ?_⟩ (by rw [ht.2,hs.2]; decide)
    · exact iff_of_false (hs.1.2 k) (ht.1.2 k)
    · exact (hs.1.1 k).trans (ht.1.1 k).symm
  side _ _ h := h.2

end Paper7.TreeGame.Fine.Decor
