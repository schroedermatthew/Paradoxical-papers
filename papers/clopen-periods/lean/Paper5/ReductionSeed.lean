import Paper5.ReductionConclusion
import Paper5.ReductionSimultaneous

/-! # The zero-mark stage of §14.3

Take the image of the initial flow map. It is closed and invariant,
retains divisibility on the product, and has no forbidden vertices.
All edges are free, so the first short-path bound is two.
-/

namespace Paper5.Reduction
open Classical Cayley

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  {S : Finset G} {k : ℕ} {M : ℤ} {p : C(Z,Space S k M)}

theorem Initial.short (i : Initial S k M p) (z : Z) :
    Short S M ∅ (value p z) 1 2 := by
  intro x _ y _ h
  apply h.map
  rintro u w ⟨s,t,rfl⟩
  exact ⟨Set.notMem_empty _,Set.notMem_empty _,s,t,rfl,
    (le_abs_self _).trans_lt (i.slack z u s)⟩

omit [TopologicalSpace Z] [MulAction G Z] in
theorem empty_holes (S : Finset G) : Nonempty (Holes S ∅ 1) :=
  ⟨⟨fun _ => ∅,by simp,by simp,by simp⟩⟩

theorem Initial.first [Nonempty Z] [CompactSpace Z] [ContinuousConstSMul G Z]
    (i : Initial S k M p) (hp : period G Z = k) :
    ∃ A : Stage S k M, (A : Set (Space S k M)) = Set.range p ∧
      IsClosed (A : Set (Space S k M)) ∧ (A : Set (Space S k M)).Nonempty ∧
      k ∣ period G (A × Z) := by
  let A : Stage S k M :=
    { carrier := Set.range p
      smul_mem' := by
        rintro g _ ⟨z,rfl⟩
        exact ⟨_,i.eqv g z⟩ }
  let r : C(Z,A) := ⟨fun z => ⟨p z,Set.mem_range_self _⟩,p.continuous.subtype_mk _⟩
  exact ⟨A,rfl,(isCompact_range p.continuous).isClosed,Set.range_nonempty _,
    stage_dvd hp r (fun g z => Subtype.ext (i.eqv g z))⟩

end Paper5.Reduction
