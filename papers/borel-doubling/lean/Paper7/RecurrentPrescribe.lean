import Paper7.RecurrentSingle

/-! # Paper 7 §5.1. A prescribed edge at level zero

A local choice of a compatible neighbor for each signed slot suffices
for extension on the free tree. Use this to realize any admissible
base star, including either orientation or a blank at a specified slot.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

/-- Grow a tree with arbitrary symmetric local edge tests. Choices are
only made on unretracted edges. In a cancellation the required test
is the reverse of the test used on the last edge of the reduced word. -/
theorem grow {A : Type} (R : A → Slot → A → Prop)
    (sym : ∀ u a v, R u a v → R v (rev a) u)
    (total : ∀ u a, ∃ v, R u a v) (u₀ : A) :
    ∃ x : Γ → A, x 1 = u₀ ∧ ∀ v a, R (x v) a (x (v * edge a)) := by
  choose f step using total
  let x (v : Γ) := v.toWord.foldl f u₀
  have append (w : Word) (a : Slot) :
      R (w.foldl f u₀) a ((w ++ [a]).foldl f u₀) := by
    rw [List.foldl_append]
    exact step _ _
  refine ⟨x,by simp [x],?_⟩
  intro v a
  have e : (v * edge a).toWord =
      if v.toWord.getLast? = some (rev a) then v.toWord.dropLast
      else v.toWord ++ [a] := by
    obtain ⟨c,b⟩ := a
    rw [edge,FreeGroup.toWord_mul_mk_eq,List.concat_eq_append]
    rfl
  unfold x
  rw [e]
  split
  · rename_i h
    have back := sym _ _ _ (append v.toWord.dropLast (rev a))
    rwa [List.dropLast_append_getLast? _ h,rev_invol a] at back
  · exact append _ _

namespace Base
variable {n : ℕ}

def Admissible (n : ℕ) (u : Star) : Prop := counts n 0 u ∧ fits (plan n 0) u ∧
  ∀ a ∈ u.out, rev a ∉ u.inc

def optional (P : Prop) (a : Slot) : Finset Slot := if P then {a} else ∅

theorem optional_mem (P : Prop) (a b : Slot) : b ∈ optional P a ↔ P ∧ b = a := by
  by_cases h : P <;> simp [optional,h]

theorem optional_size (P : Prop) (a : Slot) : (optional P a).card ≤ 1 := by
  by_cases h : P <;> simp [optional,h]

/-- An arbitrary edge status may be prescribed, including a blank.
The rest of the slots contain enough space for all other incidences. -/
theorem prescribe (hn : 2 ≤ n) (a : Slot) (ha : a ∈ (plan n 0).slots)
    (P Q : Prop) (sep : P → ¬ Q) :
    ∃ u : Star, Admissible n u ∧ (a ∈ u.out ↔ P) ∧ (rev a ∈ u.inc ↔ Q) := by
  let S := (plan n 0).slots.erase a
  have hs : S.card = 2 * (4*n+1) - 1 := by
    rw [Finset.card_erase_of_mem ha,slot_count,plan_zero]
    rfl
  let p := optional P a
  let q := optional Q a
  have hp : p.card ≤ 1 := optional_size _ _
  have hq : q.card ≤ 1 := optional_size _ _
  obtain ⟨O,ho,hO⟩ := Finset.exists_subset_card_eq (s := S)
    (show n+1 - p.card ≤ S.card by omega)
  obtain ⟨I,hi,hI⟩ := Finset.exists_subset_card_eq (s := S \ O)
    (show n - q.card ≤ (S \ O).card by rw [Finset.card_sdiff_of_subset ho]; omega)
  have o {b} (h : b ∈ O) := Finset.mem_erase.mp (ho h)
  have i {b} (h : b ∈ I) := Finset.mem_erase.mp (Finset.mem_sdiff.mp (hi h)).1
  have ds : Disjoint O p := by
    refine Finset.disjoint_left.mpr fun b hb h => (o hb).1 ((optional_mem P a b).mp h).2
  have dt : Disjoint I q := by
    refine Finset.disjoint_left.mpr fun b hb h => (i hb).1 ((optional_mem Q a b).mp h).2
  have mem {b} : rev b ∈ (I ∪ q).image rev ↔ b ∈ I ∪ q :=
    by simp only [Finset.mem_image,rev_invol.injective.eq_iff,exists_eq_right]
  refine ⟨⟨O ∪ p,(I ∪ q).image rev,false⟩,⟨?_,⟨?_,?_⟩,?_⟩,?_,?_⟩
  · simp only [counts,ite_true,Finset.card_image_of_injective _ rev_invol.injective,
      Finset.card_union_of_disjoint ds,Finset.card_union_of_disjoint dt]
    omega
  · intro b hb
    rcases Finset.mem_union.mp hb with h|h
    · exact (o h).2
    · exact ((optional_mem P a b).mp h).2.symm ▸ ha
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    apply rev_mem.mpr
    rcases Finset.mem_union.mp hc with h|h
    · exact (i h).2
    · exact ((optional_mem Q a c).mp h).2.symm ▸ ha
  · intro b hb h
    rcases Finset.mem_union.mp hb with e|e <;>
      rcases Finset.mem_union.mp (mem.mp h) with d|d
    · exact (Finset.mem_sdiff.mp (hi d)).2 e
    · exact (o e).1 ((optional_mem _ _ _).mp d).2
    · exact (i d).1 ((optional_mem _ _ _).mp e).2
    · exact sep ((optional_mem _ _ _).mp e).1 ((optional_mem _ _ _).mp d).1
  · have : a ∉ O := fun h => (o h).1 rfl
    simp [this,p,optional_mem]
  · have : a ∉ I := fun h => (i h).1 rfl
    simp only [mem,Finset.mem_union,this,false_or,q,optional_mem,and_true]

abbrev Local (n : ℕ) := {u : Star // Admissible n u}

def compatible (u : Local n) (a : Slot) (v : Local n) : Prop :=
  (a ∈ u.val.out ↔ a ∈ v.val.inc) ∧ (rev a ∈ u.val.inc ↔ rev a ∈ v.val.out)

theorem reverse (u : Local n) (a : Slot) (v : Local n) (h : compatible u a v) :
    compatible v (rev a) u := by
  rw [compatible,rev_invol a]
  exact ⟨h.2.symm,h.1.symm⟩

theorem neighbor (hn : 2 ≤ n) (u : Local n) (a : Slot) : ∃ v, compatible u a v := by
  by_cases h : a ∈ (plan n 0).slots
  · obtain ⟨v,hv,ho,hi⟩ := prescribe hn (rev a) (rev_mem.mpr h)
      (rev a ∈ u.val.inc) (a ∈ u.val.out)
      (fun e d => u.property.2.2 a d e)
    rw [rev_invol a] at hi
    exact ⟨⟨v,hv⟩,hi.symm,ho.symm⟩
  · have absent := fun {b : Slot} (nmem : b ∉ (plan n 0).slots) =>
      iff_of_false (fun e => nmem (u.property.2.1.1 e)) (fun e => nmem (u.property.2.1.2 e))
    exact ⟨u,absent h,(absent (mt rev_mem.mp h)).symm⟩

theorem realize (hn : 2 ≤ n) {u : Star} (hu : Admissible n u) :
    ∃ x : Z n, x.val (1,0) = u := by
  obtain ⟨x,root,ok⟩ := grow compatible reverse (neighbor hn) ⟨u,hu⟩
  let z : Raw := fun p => (x p.1).val
  have hz : Through n (plan n) 1 z := by
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    exact ⟨fun v => (x v).property.1,fun v => (x v).property.2.1,
      fun v => (x v).property.2.2,fun v a => (ok v a).1,
      fun _ h => (Nat.lt_irrefl _ h).elim⟩
  obtain ⟨y,seen⟩ := extend_all hn hz
  refine ⟨y,?_⟩
  have e := seen [] (by simp [Before]) 0 (by decide)
  rw [← FreeGroup.one_eq_mk] at e
  exact e.trans (congrArg Subtype.val root)

theorem edge_status (hn : 2 ≤ n) (a : Slot) (ha : a ∈ (plan n 0).slots)
    (P Q : Prop) (sep : P → ¬ Q) :
    ∃ x : Z n, (a ∈ (x.val (1,0)).out ↔ P) ∧ (rev a ∈ (x.val (1,0)).inc ↔ Q) := by
  obtain ⟨u,hu,ho,hi⟩ := prescribe hn _ ha _ _ sep
  obtain ⟨x,hx⟩ := realize hn hu
  exact ⟨x,by rw [hx]; exact ho,by rw [hx]; exact hi⟩

end Base
end Paper7.Recurrent