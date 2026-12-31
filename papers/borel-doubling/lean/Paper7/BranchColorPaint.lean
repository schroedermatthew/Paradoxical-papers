import Paper7.BranchColorBase

/-!
# Paper 7, §13.2. Assigning full stars in the finite branches

Use the two consecutive blocks of 2n colors after the reserved color zero.
Child positions are in color order. Put the first n positions into the
incoming part if the parent edge points outwards, and the first n−1 if it
points inwards. In both cases the other positions point outwards.
-/

noncomputable section
open Paper7.Threshold Function Set Classical

namespace Paper7.TreeGame.Garden

variable {n : ℕ}

def ink (n d : ℕ) (i : Fin (2*n)) : Palette n :=
  ⟨i.val + 1 + (if d % 2 = 0 then 0 else 2*n),by split <;> omega⟩

theorem ink_strict (d : ℕ) : StrictMono (ink n d) := by
  intro i j hij
  exact Nat.add_lt_add_right (Nat.add_lt_add_right hij _) _

theorem ink_ne_zero (d : ℕ) (i : Fin (2*n)) : ink n d i ≠ 0 := by
  intro h
  have e := congrArg Fin.val h
  simp only [ink,Fin.val_zero] at e
  omega

theorem ink_sep (d : ℕ) (i j : Fin (2*n)) : ink n d i ≠ ink n (d+1) j := by
  intro h
  have e := congrArg Fin.val h
  simp only [ink] at e
  split_ifs at e <;> omega

theorem ink_cover (c : Palette n) (hc : c ≠ 0) :
    c ∈ range (ink n 0) ∨ c ∈ range (ink n 1) := by
  have pos : c.val ≠ 0 := fun h => hc (Fin.ext h)
  by_cases h : c.val ≤ 2*n
  · exact .inl ⟨⟨c.val-1,by omega⟩,Fin.ext (by simp [ink]; omega)⟩
  · exact .inr ⟨⟨c.val-(2*n+1),by omega⟩,Fin.ext (by simp [ink]; omega)⟩

def pool (n d : ℕ) := Finset.univ.image (ink n d)

theorem pool_size (n d : ℕ) : (pool n d).card = 2*n := by
  rw [pool,Finset.card_image_of_injective _ (ink_strict d).injective]
  simp

theorem pool_mem (d : ℕ) (i : Palette n) : i ∈ pool n d ↔ i ∈ range (ink n d) := by
  simp [pool,mem_range]

/-- Select the initial segment in child order. -/
theorem initial_pool (d k : ℕ) (hk : k ≤ 2*n) :
    ∃ A : Finset (Palette n), A ⊆ pool n d ∧ A.card = k ∧
      ∀ i, ink n d i ∈ A ↔ i.val < k := by
  let f : Fin k → Palette n := fun i => ink n d (i.castLE hk)
  have hf : Injective f := by
    intro i j e
    have h : i.castLE hk = j.castLE hk := (ink_strict d).injective e
    exact Fin.ext (congrArg (fun z : Fin (2*n) => z.val) h)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (pool_mem _ _).mpr ⟨j.castLE hk,rfl⟩
  · rw [Finset.card_image_of_injective _ hf]
    simp
  · intro i
    constructor
    · intro hi
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp hi
      have h : j.castLE hk = i := (ink_strict d).injective e
      rw [← h]
      exact j.isLt
    · intro hi
      exact Finset.mem_image.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩

theorem star_exists (hn : 2 ≤ n) (d : ℕ) (c : Palette n) (r : Bool) :
    ∃ t : Star n, c ∉ range (ink n d) →
      t.has c ∧ t.role c = r ∧ (∀ i, t.has i ↔ i = c ∨ i ∈ range (ink n d)) ∧
      ∀ i, ink n d i ∈ t.inc ↔ i.val < (if r then n-1 else n) := by
  by_cases h : c ∈ range (ink n d)
  · let : NeZero n := ⟨by omega⟩
    obtain ⟨s,_⟩ := (endpoints c).1
    exact ⟨s,fun e => (e h).elim⟩
  have hc : c ∉ pool n d := mt (pool_mem _ _).mp h
  let k := if r then n-1 else n
  obtain ⟨A,hA,card,first⟩ := initial_pool d k (n := n) (by unfold k; split <;> omega)
  let B := pool n d \ A
  have cb : B.card = 2*n-k := by
    unfold B
    rw [Finset.card_sdiff_of_subset hA,pool_size,card]
  have sep : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 hx
  have ca : c ∉ A := fun e => hc (hA e)
  have cn : c ∉ B := fun e => hc (Finset.mem_sdiff.mp e).1
  have cover (i) : i ∈ A ∨ i ∈ B ↔ i ∈ range (ink n d) := by
    rw [← pool_mem]
    exact ⟨fun e => e.elim (fun ha => hA ha) (fun hb => (Finset.mem_sdiff.mp hb).1),
      fun hi => or_iff_not_imp_left.mpr fun ha => Finset.mem_sdiff.mpr ⟨hi,ha⟩⟩
  cases r
  · simp only [k,Bool.false_eq_true,ite_false] at card cb first
    refine ⟨⟨A,insert c B,card,by rw [Finset.card_insert_of_notMem cn,cb]; omega,
      Finset.disjoint_insert_right.mpr ⟨ca,sep⟩⟩,fun _ =>
        ⟨.inr (Finset.mem_insert_self _ _),decide_eq_false ca,?_,first⟩⟩
    intro i
    change i ∈ A ∨ i ∈ insert c B ↔ _
    rw [Finset.mem_insert,← cover]
    tauto
  · simp only [k,ite_true] at card cb first
    refine ⟨⟨insert c A,B,by rw [Finset.card_insert_of_notMem ca,card]; omega,
      by omega,Finset.disjoint_insert_left.mpr ⟨cn,sep⟩⟩,fun _ =>
        ⟨.inl (Finset.mem_insert_self _ _),decide_eq_true (Finset.mem_insert_self _ _),?_,?_⟩⟩
    · intro i
      change i ∈ insert c A ∨ i ∈ B ↔ _
      rw [Finset.mem_insert,← cover,or_assoc]
    · intro i
      have ne : ink n d i ≠ c := fun e => h ⟨i,e⟩
      change ink n d i ∈ insert c A ↔ i.val < n-1
      rw [Finset.mem_insert,or_iff_right ne,first]

end Paper7.TreeGame.Garden
