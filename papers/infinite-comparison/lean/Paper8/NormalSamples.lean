import Mathlib.Logic.Equiv.Fintype
import Paper8.ExampleNormal
import Paper8.LabelsExpansion
import Paper8.LabelsDefs
import Paper8.ExampleCounting
import Paper8.TowerTags

/-! §10.2. From Følner sets to finite samples on the normal subgroup. -/
open scoped Classical Pointwise
open Finset Paper8

namespace Paper8.NormalSamples

/-- Extend left multiplication on the part of the Følner set that stays inside. -/
theorem sample_of_leftFolner {G : Type} [Group G] (h : LeftFolner G) : Sample.Approx G := by
  classical
  intro L ε he
  let T := insert (1 : G) L
  obtain ⟨E, hE, ht⟩ := h T (mem_insert_self _ _) ε he
  have sub : E ⊆ T * E := fun x hx => mem_mul.mpr ⟨1,mem_insert_self _ _,x,hx,one_mul _⟩
  refine ⟨E,inferInstance,hE.to_subtype,Subtype.val,?_⟩
  intro g hg
  let A := {x : E // g * x.val ∈ E}
  let f : A → E := Subtype.val
  let k : A → E := fun x => ⟨g*x.val.val,x.property⟩
  have hk : Function.Injective k := fun _ _ eq =>
    Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val eq)))
  obtain ⟨e, eq⟩ := Equiv.Perm.exists_extending_pair f k Subtype.val_injective hk
  let bad := univ.filter (fun x : E => g * x.val ≠ (e x).val)
  have count : (∑ x : E, Sample.err (g * x.val) (e x).val) = (bad.card : ℝ) := by
    calc
      _ = ∑ i : E, (if g * i.val ≠ (e i).val then (1:ℝ) else 0) := by
        refine sum_congr rfl (fun i _ => ?_)
        by_cases h' : g * i.val = (e i).val <;> simp [Sample.err,h']
      _ = _ := by rw [sum_boole]
  have le : bad.card ≤ ((T * E) \ E).card := by
    apply card_le_card_of_injOn (fun x : E => g * x.val)
    · intro x hx
      refine mem_sdiff.mpr ⟨mem_mul.mpr ⟨g,mem_insert_of_mem hg,x.val,x.property,rfl⟩,?_⟩
      intro hit
      exact (mem_filter.mp hx).2 (congrArg Subtype.val (eq ⟨x,hit⟩)).symm
    · exact fun _ _ _ _ same => Subtype.ext (mul_left_cancel same)
  refine ⟨e, ?_⟩
  rw [count,Fintype.card_coe]
  have n : bad.card + E.card ≤ (T * E).card := by
    rw [card_sdiff_of_subset sub] at le
    have := card_le_card sub
    omega
  have r : (bad.card : ℝ) + E.card ≤ (T * E).card := by exact_mod_cast n
  linarith

/-- The manuscript's general claim, with its §9.1 hypothesis. -/
theorem finite_normal_of_leftFolner {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (h : LeftFolner H) {p : ℕ} (ht : Towers G p) : Finite H :=
  finite_amenable_normal H (Sample.approx_unit.mp (sample_of_leftFolner h)).amenable ht

#print axioms finite_normal_of_leftFolner

theorem trivial_group (G : Type) [Group G] [Subsingleton G] : LeftFolner G := by
  intro T _ ε hε
  refine ⟨{(1 : G)},singleton_nonempty _,?_⟩
  have h : (T * {(1 : G)}).card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  rw [card_singleton,Nat.cast_one,mul_one]
  have ha : ((T * {(1 : G)}).card : ℝ) ≤ 1 := by exact_mod_cast h
  linarith

example : LeftFolner Unit := trivial_group Unit

end Paper8.NormalSamples
