import Mathlib.Algebra.Order.Ring.Int
import Paper7.VariableCriterion
import Paper7.VariablePartition

/-!
# Paper 7, §10.2. A variable-length witness with unbounded position

Translate the even integers forward by two. On the odd integers move two
units away from the origin. The two outward rays start at 1 and -1. At
stage k the even list containing zero starts at -2k and has 2k+2 entries,
whereas the lists on odd integers have k+2 entries. Thus the weak test
holds even though the position of zero is unbounded in these partitions.
-/

noncomputable section
open Set Function Filter Multiplicative

namespace Paper7.Lists.Mixed

abbrev G := Multiplicative ℤ

local instance : MulAction G ℤ where
  smul g x := g.toAdd + x
  one_smul x := zero_add x
  mul_smul g h x := add_assoc g.toAdd h.toAdd x

def S : Finset G := {ofAdd 2,ofAdd (-2)}

def left (x : ℤ) := x % 2 = 1 ∧ x < 0

open Classical in
def next (x : ℤ) := if left x then x-2 else x+2

def len (k : ℕ) (x : ℤ) : ℕ := if x % 2 = 0 then 2*k+2 else k+2

def phase (k : ℕ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x/2 + k else if x < 0 then -(x/2)-1 else x/2

def pos (k : ℕ) (x : ℤ) := (phase k x % (len k x : ℤ)).toNat

theorem data (k : ℕ) (x : ℤ) :
    len k (next x) = len k x ∧ phase k (next x) = phase k x + 1 := by
  unfold next left len phase
  split_ifs <;> omega

theorem size (k : ℕ) (x : ℤ) : k < len k x := by
  unfold len
  split <;> omega

theorem small (k : ℕ) (x : ℤ) : pos k x < len k x := by
  have := size k x
  have := Int.emod_lt_of_pos (phase k x) (show 0 < (len k x : ℤ) by omega)
  unfold pos
  omega

theorem advance (k : ℕ) (x : ℤ) :
    pos k (next x) = (pos k x + 1) % len k x := by
  obtain ⟨hl,hp⟩ := data k x
  have := size k x
  have hn := Int.emod_nonneg (phase k x) (show (len k x : ℤ) ≠ 0 by omega)
  have ha : phase k (next x) % (len k (next x) : ℤ) =
      (phase k x % (len k x : ℤ) + 1) % (len k x : ℤ) := by
    rw [hl,hp,Int.emod_add_emod]
  unfold pos
  rw [ha]
  have he : phase k x % (len k x : ℤ) + 1 =
      (((phase k x % (len k x : ℤ)).toNat + 1 : ℕ) : ℤ) := by omega
  rw [he,← Int.natCast_emod,Int.toNat_natCast]

theorem first (k : ℕ) : pos k 1 = 0 ∧ pos k (-1) = 0 := by
  norm_num [pos,phase]

theorem previous (k : ℕ) (x : ℤ) (hx : pos k x ≠ 0) :
    ∃ y, pos k y + 1 < len k y ∧ next y = x := by
  have h1 : x ≠ 1 := fun e => hx (e.symm ▸ (first k).1)
  have h2 : x ≠ -1 := fun e => hx (e.symm ▸ (first k).2)
  classical
  let y := if left x then x+2 else x-2
  have he : next y = x := by
    unfold y next left
    split_ifs <;> omega
  refine ⟨y,?_,he⟩
  by_contra! h
  have := small k y
  exact hx (by rw [← he,advance,show pos k y + 1 = len k y by omega,Nat.mod_self])

def lists (k : ℕ) : Variable (Allowed (X := ℤ) S) k where
  next := next
  pos := pos k
  len := len k
  borel := measurable_of_countable _
  measurable_pos := measurable_of_countable _
  measurable_len := measurable_of_countable _
  long x := (size k x).le
  small := small k
  step x _ := by
    unfold next
    split
    · exact ⟨ofAdd (-2),by simp [S],by change -2 + x = x-2; omega⟩
    · exact ⟨ofAdd 2,by simp [S],add_comm _ _⟩
  same x _ := (data k x).1
  rise x h := by rw [advance,Nat.mod_eq_of_lt h]
  inj x y _ _ e := by
    unfold next left at e
    split_ifs at e <;> omega
  prev := previous k

theorem stable_at (x : ℤ) :
    ∀ᶠ k in atTop, (lists k).pos x + 1 < (lists k).len x ∧ (lists k).next x = next x := by
  filter_upwards [eventually_gt_atTop x.natAbs] with k hk
  change pos k x + 1 < len k x ∧ next x = next x
  have h : 0 ≤ phase k x ∧ phase k x + 1 < (len k x : ℤ) := by
    unfold phase len
    split_ifs <;> omega
  unfold pos
  rw [Int.emod_eq_of_lt h.1 (by omega)]
  omega

theorem stable : Variable.Stabilizes lists := fun x => ⟨next x,stable_at x⟩

theorem frequent : ∀ x : ℤ, ∃ g : G, ∃ᶠ k in atTop, (lists k).pos (g • x) = 0 := by
  intro x
  refine ⟨ofAdd (1-x),?_⟩
  have e : ofAdd (1-x) • x = (1 : ℤ) := sub_add_cancel 1 x
  rw [e]
  exact (Eventually.of_forall (fun k => (first k).1)).frequently

theorem zero_position (k : ℕ) : (lists k).pos 0 = k := by
  change pos k 0 = k
  simp only [pos,phase,len,Int.zero_emod,ite_true,Int.zero_ediv,zero_add]
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem unbounded : ¬ ∃ n, ∀ k, (lists k).pos 0 ≤ n := by
  rintro ⟨n,hn⟩
  have h := hn (n+1)
  rw [zero_position] at h
  omega

/-- Within each positive stage there really are lists of different sizes. -/
theorem different_lengths (k : ℕ) (hk : 0 < k) :
    (lists k).len 1 < (lists k).len 0 := by
  change len k 1 < len k 0
  norm_num [len]
  omega

/-- The weak proof uses only the two translations already occurring
as steps of the lists. -/
theorem compression :
    ∃ w : ℤ → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      (∀ x, w x ∈ S) ∧ Injective (fun x => w x • x) ∧
      ∀ x, ∃ g : G, g • x ∉ range (fun y => w y • y) :=
  Variable.compression (S := S) (fun _ => measurable_of_countable _)
    (fun _ _ h => h) stable frequent

/-- The even line remains doubly infinite in the limit. In particular
the argument via finite predecessor chains does not apply to this witness. -/
theorem infinite_past (j : ℕ) : (0 : ℤ) ∈ range next^[j] := by
  refine ⟨-2 * (j : ℤ),?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have e : next (-2 * ((j+1 : ℕ) : ℤ)) = -2 * (j : ℤ) := by
      unfold next left
      split <;> omega
    rw [iterate_succ_apply,e,ih]

theorem no_limiting_rays :
    ¬ ∃ r : Rays (Allowed (X := ℤ) S), r.next = next := by
  rintro ⟨r,hr⟩
  have h (x : ℤ) (i : ℕ) : r.height (next^[i] x) = r.height x + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',← hr,r.rise,hr,ih,Nat.add_assoc]
  obtain ⟨x,hx⟩ := infinite_past (r.height 0 + 1)
  have he := h x (r.height 0 + 1)
  rw [hx] at he
  omega

end Paper7.Lists.Mixed
