import Mathlib.GroupTheory.ArchimedeanDensely
import Paper7.AutoSectionTen

/-!
# Paper 7, §10. Examples on the integer line and finite spaces

For the translation action on the integers, fix the negative integers and
shift the nonnegative ones up by one. The omitted point is zero. Apply all
four implications to this concrete compression.
-/

noncomputable section
open Classical Function Set Multiplicative

namespace Paper7.Auto.Line

abbrev Z := Multiplicative ℤ

def step (b : Bool) : Z := ofAdd (if b then 1 else -1)

theorem symmetric (b : Bool) : ∃ c, step c = (step b)⁻¹ := by
  cases b
  · exact ⟨true,by decide⟩
  · exact ⟨false,by decide⟩

theorem generates (g : Z) : ∃ l : List Bool, (l.map step).prod = g := by
  obtain ⟨z,rfl⟩ := ofAdd.surjective g
  cases z with
  | ofNat n =>
    refine ⟨List.replicate n true,?_⟩
    apply toAdd.injective
    simp [step]
  | negSucc n =>
    refine ⟨List.replicate (n+1) false,?_⟩
    apply toAdd.injective
    simp [step,Int.negSucc_eq]

def move (x : Z) : Z := if x.toAdd < 0 then 1 else ofAdd 1

theorem formula (x : Z) : (move x • x).toAdd =
    if x.toAdd < 0 then x.toAdd else 1 + x.toAdd := by
  change (move x * x).toAdd = _
  unfold move
  split <;> simp

theorem compression : FiniteCompression Z Z := by
  refine ⟨move,?_,fun _ => MeasurableSet.of_discrete,?_,?_⟩
  · refine ((Set.finite_singleton (ofAdd (1 : ℤ))).insert 1).subset ?_
    rintro _ ⟨x,rfl⟩
    unfold move
    split <;> simp
  · intro x y h
    have he : (move x • x).toAdd = (move y • y).toAdd := congrArg toAdd h
    rw [formula,formula] at he
    apply toAdd.injective
    split_ifs at he <;> omega
  · intro x
    refine ⟨x⁻¹,?_⟩
    rintro ⟨y,hy⟩
    have he : (move y • y).toAdd = (x⁻¹ * x).toAdd := congrArg toAdd hy
    rw [formula] at he
    simp only [inv_mul_cancel,toAdd_one] at he
    split_ifs at he <;> omega

theorem all_four : Omissions step Z ∧ RayPartition step Z ∧
    TransverseOrbits step Z ∧ ListLimit step Z := by
  have h := section10 (X := Z) step symmetric generates (fun _ => measurable_of_countable _)
  have hr := h.2.2.2.mp compression
  exact ⟨h.1.mpr hr,hr,h.2.1.mp hr,(rays_iff_listLimit.mp hr)⟩

/-- A finite nonempty space cannot satisfy (3). -/
theorem finite_obstruction {G X I : Type} [Group G] [MulAction G X]
    [MeasurableSpace X] [Finite X] [Nonempty X] (s : I → G) :
    ¬ TransverseOrbits s X := by
  rintro ⟨_,F,_,hi,_,_⟩
  exact hi (Classical.arbitrary X) (Set.toFinite _)

end Paper7.Auto.Line

