import Paper2.Avoidance
import Paper2.Graph

/-! Paired partitions for §§4 and 10.1. The argument permits cells of zero
value. We separately record which pieces are empty. -/
noncomputable section
open Classical TopologicalSpace
namespace Paper2.Pairing
open Avoidance

variable {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {μ : Set X → Q} {ν : Set Y → Q}

def Comparable (μ : Set X → Q) (ν : Set Y → Q) (A : Set X) (B : Set Y) :=
  μ A = ν B ∧ (A.Nonempty ↔ B.Nonempty)

def CanSplit (μ : Set X → Q) (ν : Set Y → Q) :=
  ∀ A B U, IsClopen A → IsClopen B → IsClopen U → Comparable μ ν A B →
    ∃ W : Set Y, IsClopen W ∧ Comparable μ ν (A ∩ U) (B ∩ W) ∧
      Comparable μ ν (A \ U) (B \ W)

structure Stage (μ : Set X → Q) (ν : Set Y → Q) where
  I : Type
  [finite : Fintype I]
  p : X → I
  q : Y → I
  hp : IsLocallyConstant p
  hq : IsLocallyConstant q
  cells : ∀ i, Comparable μ ν {x | p x = i} {y | q y = i}

attribute [instance] Stage.finite

namespace Stage
variable (s : Stage μ ν)

def flip : Stage ν μ :=
  ⟨s.I,s.q,s.p,s.hq,s.hp,fun i => ⟨(s.cells i).1.symm,(s.cells i).2.symm⟩⟩

def Related (x : X) (y : Y) := s.p x = s.q y

def Refines (t : Stage μ ν) := ∀ x y, s.Related x y → t.Related x y

def Resolves (U : Set X) := ∃ W : Set Y, IsClopen W ∧ ∀ x y, s.Related x y → (x ∈ U ↔ y ∈ W)

theorem refine_left (h : CanSplit μ ν) {U : Set X} (hu : IsClopen U) :
    ∃ t : Stage μ ν, t.Refines s ∧ t.Resolves U := by
  choose W hw hc hd using fun i => h _ _ _ (s.hp.isClopen_fiber i)
    (s.hq.isClopen_fiber i) hu (s.cells i)
  let v : Y → Bool := fun y => decide (y ∈ W (s.q y))
  have hv : IsLocallyConstant v := by
    have h₀ : IsLocallyConstant fun y i => decide (y ∈ W i) := by
      apply locallyConstant_pi
      intro i
      simpa [decide_eq_true_eq] using
        (lc_if (hw i) (IsLocallyConstant.const true) (IsLocallyConstant.const false))
    exact h₀.comp₂ s.hq fun a i => a i
  let u : X → Bool := fun x => decide (x ∈ U)
  have hlu : IsLocallyConstant u := by
    simpa [u] using (lc_if hu (IsLocallyConstant.const true) (IsLocallyConstant.const false))
  let p := fun x => (s.p x, u x)
  let q := fun y => (s.q y, v y)
  have he (a : s.I × Bool) : Comparable μ ν {x | p x = a} {y | q y = a} := by
    rcases a with ⟨i,_ | _⟩
    · have e : {y | q y = (i,false)} = {y | s.q y = i} \ W i := by
        ext y
        by_cases hy : s.q y = i <;> simp [q,v,hy]
      rw [e]
      rw [show {x | p x = (i,false)} = {x | s.p x = i} \ U by ext; simp [p,u]]
      exact hd i
    · have e : {y | q y = (i,true)} = {y | s.q y = i} ∩ W i := by
        ext y
        by_cases hy : s.q y = i <;> simp [q,v,hy]
      rw [e]
      simpa [p,u,Set.ofPred_and] using hc i
  let t : Stage μ ν := ⟨s.I × Bool,p,q,s.hp.comp₂ hlu Prod.mk,s.hq.comp₂ hv Prod.mk,he⟩
  refine ⟨t,fun x y hy => congrArg Prod.fst hy,{y | v y = true},hv.isClopen_fiber true,?_⟩
  intro x y hxy
  have e : u x = v y := congrArg Prod.snd hxy
  change x ∈ U ↔ v y = true
  rw [← e]
  simp [u]

theorem refine_both (h : CanSplit μ ν) (g : CanSplit ν μ)
    {U : Set X} {W : Set Y} (hu : IsClopen U) (hw : IsClopen W) :
    ∃ t : Stage μ ν, t.Refines s ∧ t.Resolves U ∧ t.flip.Resolves W := by
  obtain ⟨r,hr,A,ha,he⟩ := s.refine_left h hu
  obtain ⟨t,ht,hw'⟩ := r.flip.refine_left g hw
  have lt : t.flip.Refines r := fun x y e => (ht y x (Eq.symm e)).symm
  exact ⟨t.flip,fun x y e => hr x y (lt x y e),⟨A,ha,fun x y e => he x y (lt x y e)⟩,hw'⟩

theorem matched [AddCommMonoid Q] (hμ : ClopenValue μ) (hν : ClopenValue ν)
    {U : Set X} {W : Set Y} (hu : IsClopen U) (hw : IsClopen W)
    (he : ∀ x y, s.Related x y → (x ∈ U ↔ y ∈ W)) : μ U = ν W := by
  rw [hμ.split s.hp hu,hν.split s.hq hw]
  apply Finset.sum_congr rfl
  intro i _
  let A := {x | s.p x = i}
  let B := {y | s.q y = i}
  by_cases h : (U ∩ A).Nonempty
  · obtain ⟨x,hx,hxi⟩ := h
    have ex : A.Nonempty := ⟨x,hxi⟩
    obtain ⟨y,hyi⟩ := (s.cells i).2.mp ex
    have hy := (he _ _ (Eq.trans hxi hyi.symm)).mp hx
    have ha : A ⊆ U := fun z hz => (he _ _ (Eq.trans hz hyi.symm)).mpr hy
    have hb : B ⊆ W := fun z hz => (he _ _ (Eq.trans hxi (Eq.symm hz))).mp hx
    rw [Set.inter_eq_self_of_subset_right ha,Set.inter_eq_self_of_subset_right hb]
    exact (s.cells i).1
  · have h' : ¬ (W ∩ B).Nonempty := by
      rintro ⟨y,hy,hi⟩
      have ey : B.Nonempty := ⟨y,hi⟩
      obtain ⟨x,hx⟩ := (s.cells i).2.mpr ey
      exact h ⟨x,(he _ _ (hx.trans (Eq.symm hi))).mpr hy,hx⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.not_nonempty_iff_eq_empty.mp h',
      hμ.empty,hν.empty]

end Stage
end Paper2.Pairing
