import Paper7.PatchLocalGraph

/-! # Paper 7, §11.1. Disjoint translates carrying the prescribed array labels -/

noncomputable section
open Classical Function Set
open Paper7.Arrows (Rule)
open Paper7.TreeGame (X)
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.Patch
variable {n : ℕ}

namespace Local
variable (y : T n) (F : Finset (Γ n))

structure Charts where
  U : Set (X n)
  s : Γ n → Γ n
  opened : IsOpen U
  disjoint : ∀ g ∈ vertices y F, ∀ h ∈ vertices y F,
    ∀ x ∈ U, ∀ z ∈ U, s g • x = s h • z → g = h

namespace Charts
variable {y F} (D : Charts y F)

def patch (g : Γ n) : Set (X n) := {p | (D.s g)⁻¹ • p ∈ D.U}

def W : Set (X n) := ⋃ g : F, D.patch g.val

theorem patch_borel (g) : MeasurableSet (D.patch g) :=
  (continuous_const_smul ((D.s g)⁻¹)).measurable D.opened.measurableSet

theorem W_borel : MeasurableSet D.W := MeasurableSet.iUnion fun _ => D.patch_borel _

theorem put {g x} (hg : g ∈ F) (hx : x ∈ D.U) : D.s g • x ∈ D.W :=
  mem_iUnion.mpr ⟨⟨g,hg⟩,by change (D.s g)⁻¹ • D.s g • x ∈ D.U; rwa [inv_smul_smul]⟩

theorem get {p} (h : p ∈ D.W) : ∃ g ∈ F, ∃ x ∈ D.U, D.s g • x = p := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp h
  exact ⟨g.val,g.property,_,hg,smul_inv_smul _ p⟩

def code (p : X n) : Option ↥(vertices y F) :=
  if h : ∃ g : vertices y F, p ∈ D.patch g.val then some h.choose else none

theorem code_some {p} (g : vertices y F) :
    D.code p = some g ↔ p ∈ D.patch g.val := by
  unfold code
  split
  · rename_i h
    have hx : p ∈ D.patch h.choose.val := h.choose_spec
    constructor
    · intro e
      rwa [← Option.some.inj e]
    · intro hg
      exact congrArg some (Subtype.ext (D.disjoint _ h.choose.property _ g.property
        _ hx _ hg ((smul_inv_smul _ p).trans (smul_inv_smul _ p).symm)))
  · rename_i h
    exact ⟨by simp,fun hg => (h ⟨g,hg⟩).elim⟩

theorem decode {g x} (hg : g ∈ vertices y F) (hx : x ∈ D.U) :
    D.code (D.s g • x) = some ⟨g,hg⟩ := by
  apply (D.code_some _).mpr
  change (D.s g)⁻¹ • D.s g • x ∈ D.U
  rwa [inv_smul_smul]

theorem code_borel : Pairing.BorelChoice D.code := by
  intro o
  cases o with
  | some g =>
    rw [show {p | D.code p = some g} = D.patch g.val from Set.ext (fun _ => D.code_some g)]
    exact D.patch_borel _
  | none =>
    have h : {p | D.code p = none} = (⋃ g : vertices y F, D.patch g.val)ᶜ := by
      ext p
      simp only [mem_compl_iff,mem_iUnion,mem_ofPred_eq,code]
      split <;> simp_all
    rw [h]
    exact (MeasurableSet.iUnion fun _ => D.patch_borel _).compl

def color (a : X n × Fin n) :=
  match D.code a.1 with
  | none => (0 : Alphabet n)
  | some g => (y.val g.val a.2).1

theorem color_at {g x} (hg : g ∈ vertices y F) (hx : x ∈ D.U) (j : Fin n) :
    D.color (D.s g • x,j) = (y.val g j).1 := by
  simp only [color,D.decode hg hx]

theorem color_borel : Measurable D.color :=
  Ordering.measurable_switch (a := fun z : X n × Fin n => D.code z.1)
    (fun o => (D.code_borel o).preimage measurable_fst)
    (fun o z => match o with | none => (0 : Alphabet n) | some g => (y.val g.val z.2).1)
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some g => exact (measurable_of_finite (fun i => (y.val g.val i).1)).comp measurable_snd)

end Charts
end Local
end Paper7.Patch
