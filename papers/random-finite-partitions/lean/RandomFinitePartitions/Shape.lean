import RandomFinitePartitions.Waiting

/-! # §3. Encode each finite optimization problem by two finite sets of pairs

The address of a point is its first occurrence in the listing at a fixed
representative. A shape records tested pairs and allowed entries. There are
only countably many shapes, so we may choose a solution for each shape.
-/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

variable (D : Listing E)

def first (a : X) (i : ℕ) := ∀ j, j < i → D.atIndex a j ≠ D.atIndex a i

def idx (a z : X) : ℕ := if h : E.r a z then Nat.find (D.locate h) else 0

theorem at_idx {a z : X} (h : E.r a z) : D.atIndex a (idx D a z) = z := by
  rw [idx,dite_eq_left h]
  exact Nat.find_spec (D.locate h)

theorem first_idx {a z : X} (h : E.r a z) : first D a (idx D a z) := by
  intro j l eq
  rw [idx,dite_eq_left h] at l
  exact Nat.find_min (D.locate h) l (eq.trans (at_idx D h))

theorem first_unique {a : X} {i j : ℕ} (u : first D a i) (v : first D a j)
    (e : D.atIndex a i = D.atIndex a j) : i = j :=
  le_antisymm (le_of_not_gt fun h => u _ h e.symm) (le_of_not_gt fun h => v _ h e)

theorem idx_at {a : X} {i : ℕ} (h : first D a i) : idx D a (D.atIndex a i) = i :=
  first_unique D (first_idx D (D.related _ _)) h (at_idx D (D.related _ _))

theorem measurable_rel [StandardBorelSpace X] (D : Listing E) :
    Measurable fun s : X × X => E.r s.1 s.2 := by
  have e (s : X × X) : E.r s.1 s.2 ↔ ∃ i, D.atIndex s.1 i = s.2 :=
    ⟨D.locate,fun ⟨i,h⟩ => h ▸ D.related s.1 i⟩
  simp_rw [e]
  exact Measurable.exists fun i => ((D.borel i).comp measurable_fst).eq measurable_snd

theorem measurable_idx [StandardBorelSpace X] : Measurable fun s : X × X => idx D s.1 s.2 := by
  have ex (s : X × X) : ∃ n, E.r s.1 s.2 → D.atIndex s.1 n = s.2 :=
    ⟨idx D s.1 s.2,at_idx D⟩
  have eq (s : X × X) : idx D s.1 s.2 = Nat.find (ex s) := by
    apply le_antisymm _ (Nat.find_min' _ (at_idx D))
    unfold idx
    split
    · rename_i h
      exact Nat.find_min' _ (Nat.find_spec (ex s) h)
    exact Nat.zero_le _
  simp_rw [eq]
  exact measurable_find ex fun n => ((measurable_rel D).imp
    (((D.borel n).comp measurable_fst).eq measurable_snd)).setOf

variable (J : Random E Ω) (B : Geometry E)

def entries (n : ℕ) (inside : Bool) (s : Ω × X) : Set (ℕ × ℕ) :=
  {p | first D s.2 p.1 ∧ first D s.2 p.2 ∧
    (J.part s.1).r s.2 (D.atIndex s.2 p.1) ∧
    D.atIndex s.2 p.2 ∈ B.W n (D.atIndex s.2 p.1) ∧
    (inside = true → (J.part s.1).r s.2 (D.atIndex s.2 p.2))}

theorem finite (n : ℕ) (inside : Bool) (s : Ω × X) :
    (entries D J B n inside s).Finite := by
  let C := {x | (J.part s.1).r s.2 x}
  have c : C.Finite := (J.part s.1).fin s.2
  have t : (⋃ x ∈ C, B.W n x).Finite := c.biUnion fun x _ => B.finite n x
  let f (p : ℕ × ℕ) := (D.atIndex s.2 p.1,D.atIndex s.2 p.2)
  apply Set.Finite.of_injOn (f := f) _ _ (c.prod t)
  · intro p hp
    exact ⟨hp.2.2.1,mem_iUnion₂.mpr ⟨_,hp.2.2.1,hp.2.2.2.1⟩⟩
  · intro p hp q hq e
    exact Prod.ext (first_unique D hp.1 hq.1 (congrArg Prod.fst e))
      (first_unique D hp.2.1 hq.2.1 (congrArg Prod.snd e))

def shape (n : ℕ) (inside : Bool) (s : Ω × X) :=
  (finite D J B n inside s).toFinset

theorem mem_shape (n : ℕ) (inside : Bool) (s : Ω × X) (i j : ℕ) :
    (i,j) ∈ shape D J B n inside s ↔ (i,j) ∈ entries D J B n inside s :=
  Set.Finite.mem_toFinset _

theorem shape_measurable [StandardBorelSpace X] (n : ℕ) (inside : Bool) :
    Measurable (shape D J B n inside) := by
  have v (i) : Measurable fun z : Ω × X => D.atIndex z.2 i :=
    (D.borel i).comp measurable_snd
  have f (i) : Measurable fun z : Ω × X => first D z.2 i :=
    Measurable.forall fun j => measurable_const.imp (((v j).eq (v i)).not)
  have c (i) : Measurable fun z : Ω × X => (J.part z.1).r z.2 (D.atIndex z.2 i) :=
    J.test.comp (measurable_fst.prodMk (measurable_snd.prodMk (v i)))
  have m (p : ℕ × ℕ) : Measurable fun z : Ω × X => p ∈ entries D J B n inside z :=
    (f _).and ((f _).and ((c _).and (((B.borel n).comp ((v _).prodMk (v _))).and
      (measurable_const.imp (c _)))))
  apply measurable_to_countable'
  intro F
  change MeasurableSet {z | shape D J B n inside z = F}
  have e (z) : shape D J B n inside z = F ↔
      ∀ p : ℕ × ℕ, p ∈ entries D J B n inside z ↔ p ∈ F := by
    rw [Finset.ext_iff]
    exact forall_congr' fun p => iff_congr (mem_shape D J B n inside z p.1 p.2) Iff.rfl
  simp_rw [e]
  exact (Measurable.forall fun p => (m p).iff measurable_const).setOf

abbrev Code := Finset (ℕ × ℕ) × Finset (ℕ × ℕ)

def code (r S : ℕ) (s : Ω × X) : Code :=
  (shape D J B r true s,shape D J B S false s)

theorem measurable_code [StandardBorelSpace X] (r S : ℕ) :
    Measurable (code D J B r S) :=
  (shape_measurable _ _ _ _ _).prodMk (shape_measurable _ _ _ _ _)

end RandomFinitePartitions.Fixed
