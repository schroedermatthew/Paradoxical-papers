import Paper7.FineCutDecorGame

/-! # Paper 7 §11.1. Decorating every legal array

Use the input tag itself as a bundle index except on singleton
bundles, which always have index zero. The inverse dispatch transports
the chosen slot to its output tag. This works also for loops.
-/

noncomputable section
open Paper7.Threshold Paper7.Ranks Set Function
open Paper7.Arrays.Example (Alphabet T Γ step step_mul_self)
namespace Paper7.TreeGame.Fine.Decor.Encode
variable {n : ℕ} [NeZero n]

def fiber (y : T n) (a : Alphabet n) :=
  Finset.univ.filter fun j : Fin n => (y.val 1 j).1 = a

def slot (y : T n) (i : Fin n) : Slot n :=
  ((y.val 1 i).1, if (fiber y (y.val 1 i).1).card = 1 then 0 else i)

def input (y : T n) : Fin n ↪ Slot n where
  toFun := slot y
  inj' := by
    intro i j h
    have e : (y.val 1 i).1 = (y.val 1 j).1 := by
      exact congrArg (fun x : Slot n => x.1) h
    have a := congrArg Prod.snd h
    simp only [slot,e] at a
    split at a
    · rename_i hs
      exact Finset.card_le_one.mp hs.le i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    · exact a

def forward (n : ℕ) : T n × Fin n ≃ T n × Fin (n+1) :=
  Equiv.ofBijective _ (Arrays.bijective (n := n) (step n))

theorem forward_apply (y : T n) (i : Fin n) :
    forward n (y,i) = (step n (input y i).1 • y,(y.val 1 i).2) := rfl

def backward (y : T n) (j : Fin (n+1)) := (forward n).symm (y,j)
def port (y : T n) (j : Fin (n+1)) := input (backward y j).1 (backward y j).2

theorem start (y : T n) (j : Fin (n+1)) :
    (backward y j).1 = stepOf (port y j) • y := by
  have h : stepOf (port y j) • (backward y j).1 = y :=
    congrArg Prod.fst ((forward n).apply_symm_apply (y,j))
  conv => rhs; arg 2; rw [← h]
  rw [← mul_smul,stepOf,step_mul_self,one_smul]

def output (y : T n) : Fin (n+1) ↪ Slot n where
  toFun := port y
  inj' := by
    intro i j h
    have e : (backward y i).1 = (backward y j).1 := by rw [start,start,h]
    have a : input (backward y i).1 (backward y i).2 =
        input (backward y j).1 (backward y j).2 := h
    rw [e] at a
    have he : backward y i = backward y j := Prod.ext e ((input _).injective a)
    exact congrArg Prod.snd ((forward n).symm.injective he)

theorem carried (y : T n) (i : Fin n) :
    output (stepOf (input y i) • y) (y.val 1 i).2 = input y i := by
  have e : backward (stepOf (input y i) • y) (y.val 1 i).2 = (y,i) :=
    (forward n).symm_apply_apply (y,i)
  change port _ _ = _
  rw [port,e]

theorem compatible (y : T n) (a : Slot n) :
    a ∈ range (input y) ↔ a ∈ range (output (stepOf a • y)) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,carried y i⟩
  · rintro ⟨j,hj⟩
    have e := start (stepOf a • y) j
    change port _ _ = _ at hj
    rw [hj,← mul_smul,stepOf,step_mul_self,one_smul] at e
    unfold port stepOf at hj
    rw [e] at hj
    exact ⟨_,hj⟩

def decorate (y : T n) : Label n where
  src := input y
  dst := output y
  loops k := by
    have a := compatible y (0,k)
    rw [show stepOf ((0 : Alphabet n),k) = 1 by rfl,one_smul] at a
    exact a

theorem opp (y : T n) (i : Palette n) :
    Opp (decorate y) i (decorate (Array.shift i y)) := by
  refine ⟨fun k => compatible y (i.succ,k),fun k => ?_⟩
  have h : (i.succ,k) ∈ range (input (Array.shift i y)) ↔
      (i.succ,k) ∈ range (output (Array.shift i (Array.shift i y))) :=
    compatible (Array.shift i y) (i.succ,k)
  rw [Array.twice] at h
  exact h.symm

theorem one {y : T n} {i : Palette n} (h : Array.count i y = 1) (k : Fin n) :
    (i.succ,k) ∈ range (input y) ↔ 0 = k := by
  have a (j : Fin n) (e : (y.val 1 j).1 = i.succ) : input y j = (i.succ,0) := by
    change slot _ _ = _
    rw [slot,e,ite_eq_left (show (fiber y i.succ).card = 1 from h)]
  constructor
  · rintro ⟨j,hj⟩
    have he := a j (congrArg Prod.fst hj)
    exact congrArg Prod.snd (he.symm.trans hj)
  · rintro rfl
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (fiber y i.succ).card by
      change 0 < Array.count i y
      omega)
    exact ⟨j,a j (Finset.mem_filter.mp hj).2⟩

theorem none {y : T n} {i : Palette n} (h : Array.count i y = 0) (k : Fin n) :
    (i.succ,k) ∉ range (input y) := by
  rintro ⟨j,hj⟩
  have e : fiber y i.succ = ∅ := Finset.card_eq_zero.mp h
  have a : j ∈ fiber y i.succ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,congrArg Prod.fst hj⟩
  rw [e] at a
  exact Finset.notMem_empty j a

theorem incident {y : T n} {i : Palette n} (h : Array.changeAt i y = -1) :
    In (decorate y) i ∧ Out (decorate (Array.shift i y)) i := by
  have a : Array.count i y = 1 ∧ Array.count i (Array.shift i y) = 0 := by
    unfold Array.changeAt at h
    split_ifs at h; omega
  exact ⟨⟨one a.1,fun k hz => none a.2 k (((opp y i).2 k).mp hz)⟩,
    fun k => ((opp y i).1 k).symm.trans (one a.1 k),none a.2⟩

end Paper7.TreeGame.Fine.Decor.Encode
