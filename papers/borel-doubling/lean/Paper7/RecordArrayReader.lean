import Paper7.PortStar
import Paper7.TreeRadius

/-!
# Paper 7, §12.5. The continuous parent reader on the array space

An inverse arrow from the root along color c is detected at coordinate
σ_c by an input whose forward label is σ_c. Use the least such color
other than the reserved color zero. When none exists, stay at the root.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper7.Ranks
open Paper7.Arrays.Example (Γ T Alphabet)
open Function Set Classical

namespace Paper7.TreeGame.ArrayReader

variable {n : ℕ}

def table (y : T n) (c : Palette n) (i : Fin n) : Alphabet n :=
  (y.val (generator c) i).1

def outgoing (y : T n) := Finset.univ.filter fun c : Palette n =>
  ∃ i : Fin n, table y c i = c.succ

theorem outgoing_iff (y : T n) (c : Palette n) :
    c ∈ outgoing y ↔ ∃ (i : Fin n) (j : Fin (n+1)), y.val (generator c) i = (c.succ,j) := by
  simp only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,_,Prod.ext h rfl⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,congrArg Prod.fst h⟩

theorem table_cont : Continuous (table (n := n)) := by
  refine continuous_pi fun c => continuous_pi fun i => ?_
  have h : Continuous (fun y : T n => y.val) := continuous_subtypeVal
  exact ((continuous_apply i).comp ((continuous_apply (generator c)).comp h)).fst

theorem local_outgoing : IsLocallyConstant (outgoing (n := n)) :=
  ((IsLocallyConstant.iff_continuous _).mpr table_cont).comp fun u =>
    Finset.univ.filter fun c : Palette n => ∃ i : Fin n, u c i = c.succ

/-- The outgoing colors of the inverse array map agree exactly with the
outgoing colors used by the tree reader. -/
theorem outgoing_phi (x : X n) : outgoing (phi x) = (star x).out := by
  ext c
  have inv : (generator c)⁻¹ = generator c :=
    inv_eq_of_mul_eq_one_right (Arrays.Example.step_mul_self n c.succ)
  simp only [outgoing,Finset.mem_filter,Finset.mem_univ,true_and]
  change (∃ i, (incList ((generator c)⁻¹ • x) i).succ = c.succ) ↔ _
  simp only [inv,generator_turn,Fin.succ_inj]
  change c ∈ range (incList (turn c x)) ↔ _
  rw [incList,range_sorted,linked,Finset.mem_coe]

def choose (A : Finset (Palette n)) : Γ n :=
  if h : (A.erase 0).Nonempty then generator ((A.erase 0).min' h) else 1

def parent (y : T n) : T n := choose (outgoing y) • y

theorem cont : Continuous (parent (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply (continuous_const_smul (choose (outgoing y)) : Continuous (fun z : T n =>
    choose (outgoing y) • z)).continuousAt.congr
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp local_outgoing y] with z hz
  change choose (outgoing y) • z = choose (outgoing z) • z
  rw [hz]

theorem moves (y : T n) : ∃ g : Γ n, g • y = parent y := ⟨_,rfl⟩

theorem step (y : T n) : parent y = y ∨
    ∃ c : Palette n, c ≠ 0 ∧ c ∈ outgoing y ∧ move n c y = parent y := by
  unfold parent choose
  split
  · rename_i h
    have e := Finset.mem_erase.mp (Finset.min'_mem _ h)
    exact .inr ⟨_,e.1,e.2,rfl⟩
  · exact .inl (one_smul _ _)

theorem parent_phi [NeZero n] (x : X n) :
    parent (phi x) = phi (Port.Reader.parent x) := by
  rw [parent,outgoing_phi,choose,dite_eq_left (Port.Reader.available (star x)),
    Port.Reader.parent,phi_turn]
  rfl

theorem iterate_phi [NeZero n] (x : X n) (r : ℕ) :
    parent^[r] (phi x) = phi (Port.Reader.parent^[r] x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply',iterate_succ_apply',ih,parent_phi]

end Paper7.TreeGame.ArrayReader
