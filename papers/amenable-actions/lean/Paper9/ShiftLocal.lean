import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Topology.Clopen
import Paper9.ShiftDefs

/-! Section 5.2, Lemma 10, local finiteness. Along any path spelling a
group word, use the last edge on which the relation fails. Only finitely
many endpoints of such edges are possible. -/

open Set Filter Topology
open scoped Classical
namespace Paper9.Shift

variable {G : Type} [Group G] {R : (G → Bool) → (G → Bool) → Prop}

/-- The configuration with a single zero at a. -/
noncomputable def mark (a t : G) : Bool := if t = a then false else true

omit [Group G] in
lemma mark_injective : Function.Injective (mark (G := G)) := by
  intro a b h
  by_contra hn
  have he := congrFun h a
  simp [mark, hn] at he

lemma shift_mark (s a : G) : binaryShift s (mark a) = mark (s*a) := by
  funext t
  simp [binaryShift,mark,inv_mul_eq_iff_eq_mul]

omit [Group G] in
/-- On every open neighbourhood only finitely many coordinates need to
be held fixed. This will also be used on the fixed point space. -/
lemma cylinder {x : G → Bool} {U : Set (G → Bool)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ A : Finset G, ∀ y : G → Bool, (∀ a ∈ A, y a = x a) → y ∈ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨A,t,ht,hs⟩ := Filter.mem_pi'.mp h
  exact ⟨A,fun y hy => hs (fun a ha => (hy a ha).symm ▸ mem_of_mem_nhds (ht a))⟩

lemma finite_bad (hR : FiniteClopen binaryShift R) (hr : R (ones G) (ones G)) (s : G) :
    {a | ¬ R (mark a) (mark (s*a))}.Finite := by
  obtain ⟨A,hA⟩ := cylinder (hR.clopen s).isOpen (x := ones G) hr
  apply A.finite_toSet.subset
  intro a ha
  by_contra hn
  have h : R (mark a) (binaryShift s (mark a)) := hA _ fun t ht => by
    have hta : t ≠ a := fun e => hn (e ▸ ht)
    simp [mark,hta,ones]
  rw [shift_mark] at h
  exact ha h

theorem locally_finite (hR : FiniteClopen binaryShift R) (hr : R (ones G) (ones G)) :
    LocallyFiniteGroup G := by
  intro S
  let T : Set G := (↑S : Set G) ∪ (fun s : G => s⁻¹) '' (↑S : Set G)
  have finT : T.Finite := S.finite_toSet.union (S.finite_toSet.image _)
  let bad (s : G) := {a | ¬ R (mark a) (mark (s*a))}
  let B : Set G := insert 1 (⋃ s ∈ T, (fun a => s*a) '' bad s)
  have finB : B.Finite :=
    (finT.biUnion (fun s _ => (finite_bad hR hr s).image (fun a => s*a))).insert 1
  let reach (a : G) := ∃ b ∈ B, b = a ∨ R (mark b) (mark a)
  have step (s : G) (hs : s ∈ T) (a : G) (ha : reach a) : reach (s*a) := by
    by_cases he : R (mark a) (mark (s*a))
    · obtain ⟨b,hb,e|e⟩ := ha
      · exact ⟨b,hb,Or.inr (e.symm ▸ he)⟩
      · exact ⟨b,hb,Or.inr (hR.trans e he)⟩
    · refine ⟨s*a,Or.inr ?_,Or.inl rfl⟩
      exact mem_iUnion₂.mpr ⟨s,hs,a,he,rfl⟩
  have inside (a : G) (ha : a ∈ Subgroup.closure (↑S : Set G)) : reach a :=
    Subgroup.closure_induction_left (p := fun a _ => reach a)
      ⟨1,mem_insert _ _,Or.inl rfl⟩
      (fun s hs y _ => step s (Or.inl hs) y)
      (fun s hs y _ => step _ (Or.inr ⟨s,hs,rfl⟩) y) ha
  have hc : (⋃ b ∈ B, {a | R (mark b) (mark a)}).Finite :=
    finB.biUnion fun b _ => (hR.finite (mark b)).preimage mark_injective.injOn
  apply (finB.union hc).subset
  intro a ha
  obtain ⟨b,hb,rfl|e⟩ := inside a ha
  · exact Or.inl hb
  · exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,e⟩)

end Paper9.Shift
