import Paper2.GameTable
import Paper2.Growth

/-! Finite star alphabets for the diagonal and layered games. -/

noncomputable section
open Classical
namespace Paper2.EdgeGame
variable {β : Type*} {d : ℕ}

/-- §6.1. The kind records which two levels the edge joins, its color and its
full vector. The value at the missing forward position at a terminal is zero. -/
abbrev Kind (d : ℕ) (β : Type*) := Option (Bool × ℕ × Fin (d+1) × (β → ℕ))

def X (m j : ℕ) (c : Fin (d+1)) (v : β → ℕ) : Kind d β :=
  if j = m then none else some (false,j,c,v)

def Y (j : ℕ) (c : Fin (d+1)) (v : β → ℕ) : Kind d β :=
  some (true,j,c,v)

def replace (a : Fin d) (f g : Fin d → Kind d β) (i : Fin d) :=
  if i = a then g i else f i

theorem sum_replace (v : Kind d β → ℕ) (a : Fin d) (f g : Fin d → Kind d β) :
    (∑ i, v (replace a f g i)) = (∑ i ∈ Finset.univ.erase a, v (f i)) + v (g a) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [replace,(Finset.mem_erase.mp hi).1]
  · simp [replace]

end Paper2.EdgeGame

namespace Paper2.Rooted
open EdgeGame
variable {β : Type} {d m : ℕ} {w : β → ℕ}

structure Row (d : ℕ) (w : β → ℕ) where
  color : Fin d → Fin (d+1)
  vector : Fin d → β → ℕ
  distinct : Function.Injective color
  sum : ∑ i, vector i = w

namespace Row

theorem bound (R : Row d w) (j : Fin d) (b : β) : R.vector j b ≤ w b := by
  have h := congrFun R.sum b
  rw [Finset.sum_apply] at h
  rw [← h]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (R.vector i b)) (Finset.mem_univ j)

instance [Finite β] : Finite (Row d w) := by
  let f : Row d w → (Fin d → Fin (d+1)) × (Fin d → ∀ b, Fin (w b + 1)) :=
    fun R => (R.color,fun j b => ⟨R.vector j b,Nat.lt_succ_of_le (R.bound j b)⟩)
  apply Finite.of_injective f
  intro R T h
  have h₁ : R.color = T.color := congrArg Prod.fst h
  have h₂ : R.vector = T.vector := funext fun i => funext fun b =>
    congrArg (fun p => (p.2 i b).val) h
  cases R
  cases T
  congr

def initial (d : ℕ) (w : β → ℕ) (i : Fin d) : Row d w where
  color := Fin.castSucc
  vector j := if i = j then w else 0
  distinct := Fin.castSucc_injective _
  sum := by simp

instance : TopologicalSpace (Row d w) := ⊥
instance : DiscreteTopology (Row d w) := ⟨rfl⟩
instance : MeasurableSpace (Row d w) := ⊤
instance : BorelSpace (Row d w) := ⟨borel_eq_top_of_discrete.symm⟩

end Row

namespace Rows

def diagonal (d : ℕ) (w : β → ℕ) :
    Menu (Bool × Row d w) (Fin (d+1) × (β → ℕ)) (Fin (d+1)) d where
  side := Prod.fst
  entry s i := (s.2.color i,s.2.vector i)
  live _ := True
  color := Prod.fst
  showColor s := s.2.color
  distinct s := s.2.distinct
  agrees _ _ _ := rfl
  reciprocal s i _ := ⟨(!s.1,s.2),i,by simp,rfl⟩

theorem diagonal_total (x : (diagonal d w).rules.Full) :
    ∑ i, (diagonal d w).load Prod.snd x i = w := by
  rw [(diagonal d w).total Prod.snd (fun _ _ => trivial)]
  exact ((diagonal d w).state x).2.sum

/-- The first target, sources at levels j, and targets one level later. -/
structure Stage (d m : ℕ) where
  index : Option (Bool × Fin m × Fin d)

namespace Stage
instance : Finite (Stage d m) :=
  Finite.of_injective index fun ⟨_⟩ ⟨_⟩ e => by congr
instance : TopologicalSpace (Stage d m) := ⊥
instance : DiscreteTopology (Stage d m) := ⟨rfl⟩
instance : MeasurableSpace (Stage d m) := ⊤
instance : BorelSpace (Stage d m) := ⟨borel_eq_top_of_discrete.symm⟩

def side (a : Stage d m) : Bool :=
  match a.index with
  | none => true
  | some (r,_,_) => r

def entry (a : Stage d m) (R : Row d w) : Fin d → Kind d β :=
  match a.index with
  | none => fun i => X m 0 (R.color i) (R.vector i)
  | some (false,j,l) => replace l (fun i => X m j (R.color i) (R.vector i))
      (fun i => Y j (R.color i) (R.vector i))
  | some (true,j,l) => replace l (fun i => Y j (R.color i) (R.vector i))
      (fun i => X m (j.val+1) (R.color i) (R.vector i))

def kindColor (k : Kind d β) : Fin (d+1) :=
  match k with
  | none => 0
  | some (_,_,c,_) => c

theorem agrees (a : Stage d m) (R : Row d w) (i : Fin d) :
    a.entry R i ≠ none → kindColor (a.entry R i) = R.color i := by
  rcases a with ⟨_|⟨_|_,j,l⟩⟩ <;>
    simp only [entry,replace,X,Y] <;> split_ifs <;> simp [kindColor]

theorem other (hd : 2 ≤ d) (i : Fin d) : ∃ j : Fin d, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,hd⟩,fun e => Nat.one_ne_zero ((congrArg Fin.val e).trans h)⟩
  · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩

theorem reciprocal (hd : 2 ≤ d) (hm : 0 < m) (a : Stage d m)
    (R : Row d w) (i : Fin d) (hi : a.entry R i ≠ none) :
    ∃ b : Stage d m, b.side ≠ a.side ∧ b.entry R i = a.entry R i := by
  obtain ⟨l,hl⟩ := other hd i
  rcases a with ⟨_|⟨_|_,⟨j,hj⟩,u⟩⟩
  · refine ⟨⟨some (false,⟨0,hm⟩,l)⟩,by simp [side],?_⟩
    simp [entry,replace,hl.symm]
  · by_cases hiu : i = u
    · refine ⟨⟨some (true,⟨j,hj⟩,l)⟩,by simp [side],?_⟩
      simp [entry,replace,ite_eq_left hiu,ite_eq_right hl.symm]
    · cases j with
      | zero =>
        refine ⟨⟨none⟩,by simp [side],?_⟩
        simp [entry,replace,hiu]
      | succ j =>
        refine ⟨⟨some (true,⟨j,by omega⟩,i)⟩,by simp [side],?_⟩
        simp [entry,replace,hiu]
  · by_cases hiu : i = u
    · have hj' : j + 1 < m := by
        have hne : j + 1 ≠ m := by
          intro e
          exact hi (by simp [entry,replace,hiu,X,e])
        omega
      refine ⟨⟨some (false,⟨j+1,hj'⟩,l)⟩,by simp [side],?_⟩
      simp [entry,replace,ite_eq_left hiu,ite_eq_right hl.symm]
    · refine ⟨⟨some (false,⟨j,hj⟩,i)⟩,by simp [side],?_⟩
      simp [entry,replace,hiu]

end Stage

def layered (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m) :
    Menu (Stage d m × Row d w) (Kind d β) (Fin (d+1)) d where
  side s := s.1.side
  entry s := s.1.entry s.2
  live k := k ≠ none
  color := Stage.kindColor
  showColor s := s.2.color
  distinct s := s.2.distinct
  agrees s := s.1.agrees s.2
  reciprocal s i h := by
    obtain ⟨b,hb,he⟩ := Stage.reciprocal hd hm s.1 s.2 i h
    exact ⟨(b,s.2),i,hb,he⟩

theorem first_live (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (R : Row d w) (i : Fin d) :
    (layered w hd hm).live ((layered w hd hm).entry (⟨none⟩,R) i) := by
  simp [layered,Stage.entry,X,hm.ne]

theorem source_live (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (R : Row d w) (j : Fin m) (a i : Fin d) :
    (layered w hd hm).live ((layered w hd hm).entry (⟨some (false,j,a)⟩,R) i) := by
  simp [layered,Stage.entry,X,Y,replace,j.isLt.ne]
  split <;> simp

theorem target_live (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (R : Row d w) (j : Fin m) (a i : Fin d) (hia : i ≠ a) :
    (layered w hd hm).live ((layered w hd hm).entry (⟨some (true,j,a)⟩,R) i) := by
  simp [layered,Stage.entry,Y,replace,hia]

end Rows
end Paper2.Rooted
