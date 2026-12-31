import Paper6.Base
import Paper6.RepairModels
import Paper6.LiftActualModels

/-! # Theorems A and B, with no input besides nonamenability and countability

Use the common base in both cases. Its product periods are used in
Case I. Its decreasing approximations and finite changes are used in
Case II. Both constructions give the whole diagram of Theorem B. -/

namespace Paper6
open Paper1 Paper5 TopologicalSpace

variable {Γ : Type} [Group Γ] [Countable Γ]

theorem models (na : ¬IsAmenable Γ) : FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : Infinite Γ := Reduction.infinite na
  obtain ⟨H,W,t,c,m,z,a,s,B,S,_,cases,_,cl,dec,lim,cant,hf,mi,noH,none,amen,inf,hp,all⟩ :=
    Base.base na
  rcases cases with ⟨f,i,e⟩ | ⟨_,_,T,common⟩
  · exact Lift.caseII H B S cl dec lim cant hf mi none amen inf
      (fun n => (all n).2.2.2.2) f i e noH
  · let _ : IsCantor B := cant
    let _ : MulAction.IsMinimal Γ B := mi
    exact Repair.Data.caseI hf common noH none amen inf hp

/-- Theorem B. One free minimal Cantor model for each subset of the
positive integers, with the stated periods, common Borel action,
singleton fibers, deletion maps and fiber products. -/
theorem theoremB (na : ¬IsAmenable Γ) : FamilyModels Γ := (models na).1

/-- Theorem A. One Borel action with all the required Cantor topologies. -/
theorem theoremA (na : ¬IsAmenable Γ) : Simultaneous Γ := (models na).2

end Paper6
