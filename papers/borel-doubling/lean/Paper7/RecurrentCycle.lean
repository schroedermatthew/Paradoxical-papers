import Paper7.Recurrent
import Paper7.MarkDomain

/-! # Paper 7 §6.2. A finite table following a stabilizer

Follow a reduced stabilizer word until the first repeated vertex.
The finite table already gives a direction on this finite path ending
on a cycle. Retain the actual signed slot, even at loops and at
parallel edges. Finitely many basic open tests suffice to encode
the table. No measurable selection of a stabilizer is necessary.
-/

noncomputable section
open Set Function Classical Paper7.MarksGame.Table
namespace Paper7.Recurrent.Direction
variable {n : ℕ}

def go (a : Z n → Slot) (x : Z n) : Z n := step (a x) • x

theorem undo (a : Slot) (x : Z n) : step (rev a) • step a • x = x := by
  simp only [step,edge_rev,inv_inv,smul_inv_smul]

theorem rev_ne (a : Slot) : a ≠ rev a := by
  obtain ⟨i,_|_⟩ := a <;> simp [rev]

def Along (a : Z n → Slot) (s : Set (Z n)) (x : Z n) : Prop :=
  go a x ∈ s ∧ a (go a x) ≠ rev (a x)

def FiniteTable (a : Z n → Slot) (x : Z n) : Prop :=
  ∃ s : Set (Z n), s.Finite ∧ x ∈ s ∧ ∀ y ∈ s, Along a s y

theorem back {a : Z n → Slot} {x : Z n} (e : a (go a x) = rev (a x)) :
    go a (go a x) = x := by
  change step (a (go a x)) • go a x = x
  rw [e]
  exact undo _ _

theorem Along.change {s t : Set (Z n)} {a b : Z n → Slot} {x : Z n}
    (h : Along a s x) (hx : x ∈ s) (eq : EqOn a b s) (sub : s ⊆ t) : Along b t x := by
  have e : go b x = go a x := by rw [go,go,eq hx]
  rw [Along,e,← eq h.1,← eq hx]
  exact ⟨sub h.1,h.2⟩

theorem close {a : Z n → Slot} {s : Set (Z n)} {x : Z n}
    (prev : ∀ z ∈ s, z ≠ x → Along a s z)
    (mem : go a x ∈ s) : ∀ z ∈ s, Along a s z := by
  intro z hz
  by_cases e : z = x
  · subst z
    refine ⟨mem,?_⟩
    intro h
    by_cases eq : go a x = x
    · rw [eq] at h
      exact rev_ne _ h
    have p := (prev _ mem eq).2
    rw [back h,h,rev_invol _] at p
    exact p rfl
  exact prev z hz e

private theorem follow (x : Z n) (w : Word) (i : Slot) (a : Z n → Slot)
    (red : FreeGroup.IsReduced (i::w)) (s : Set (Z n)) (fin : s.Finite) (root : x ∈ s)
    (y : Z n) (hy : y ∈ s) (p : a y = i)
    (prev : ∀ z ∈ s, z ≠ y → Along a s z)
    (ret : (FreeGroup.mk (i::w))⁻¹ • y = x) : ∃ b, FiniteTable b x := by
  induction w generalizing i a s y
  all_goals
    by_cases h : go a y ∈ s
    · exact ⟨a,s,fin,root,close prev h⟩
    have decomp (u : Word) : FreeGroup.mk (i::u) = edge (a y) * FreeGroup.mk u := by rw [p]; rfl
    rw [decomp,mul_inv_rev,mul_smul] at ret
  · rw [← FreeGroup.one_eq_mk,inv_one,one_smul] at ret
    exact (h (show step (a y) • y ∈ s from ret.symm ▸ root)).elim
  · rename_i j w ih
    let u := go a y
    let b := Function.update a u j
    have bu : b u = j := Function.update_self ..
    have same : EqOn a b s := fun z hz =>
      (Function.update_of_ne (show z ≠ u from fun e => h (show u ∈ s from e ▸ hz)) _ _).symm
    obtain ⟨diff,tail⟩ := FreeGroup.isReduced_cons_cons.mp red
    have fresh : Along b (insert u s) y := by
      have move : go b y = u := by rw [go,← same hy];rfl
      rw [Along,move,bu,← same hy,p]
      refine ⟨mem_insert _ _,?_⟩
      rintro rfl
      have eq := diff rfl
      cases k : i.2 <;> simp [rev,k] at eq
    refine ih j b tail (insert u s) (fin.insert u) (mem_insert_of_mem _ root)
      u (mem_insert _ _) bu ?_ ret
    intro z hz ne
    have old := (mem_insert_iff.mp hz).resolve_left ne
    by_cases e : z = y
    · exact e.symm ▸ fresh
    exact (prev z old e).change old same (subset_insert _ _)

theorem table {x : Z n} (hx : x ∉ freePart n) : ∃ a, FiniteTable a x := by
  change ¬∀ g : Γ, g ≠ 1 → g • x ≠ x at hx
  push Not at hx
  obtain ⟨g,ne,hg⟩ := hx
  have red := FreeGroup.isReduced_toWord (x := g⁻¹)
  have ret : (FreeGroup.mk (g⁻¹).toWord)⁻¹ • x = x := by
    rw [FreeGroup.mk_toWord,inv_inv,hg]
  cases e : (g⁻¹).toWord with
  | nil => exact (inv_ne_one.mpr ne (FreeGroup.toWord_eq_nil_iff.mp e)).elim
  | cons i w =>
    rw [e] at red ret
    refine follow x w i (fun _ => i) red {x} (finite_singleton _)
      rfl x rfl rfl ?_ ret
    exact fun z hz ne => ne (mem_singleton_iff.mp hz) |>.elim

theorem coded {x : Z n} (hx : x ∉ freePart n) :
    ∃ t : Tests (Z n) Slot, FiniteTable (run t) x := by
  obtain ⟨a,s,fin,h,ok⟩ := table hx
  obtain ⟨t,eq⟩ := test_match a fin
  exact ⟨t,s,fin,h,fun y hy => (ok y hy).change hy eq Subset.rfl⟩

end Paper7.Recurrent.Direction