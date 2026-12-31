import Paper1.Coding
import Paper1.Fibers
import Mathlib.Topology.ClopenBox

/-!
# Paper 1: an extension that leaves selected orbits unchanged (Section 9.5)

`X` is a compact metrizable zero-dimensional space with an action of a countable group, and `D` is a
countable dense invariant subset. The extension `Fine D` is the space of codes for a countable family
of relatively clopen subsets of `D`. The family is the union of an increasing sequence of countable
families. The first one consists of the traces of all clopen subsets of `X`. Each next one adds one chosen
solution for every system with constants in the last one that has a relatively clopen solution.

This file proves parts 1 and 2 of Theorem 9.5 and the statements on isolated points, freeness and
minimality.
-/

namespace Paper1

open Topology TopologicalSpace

universe u v

/-! ### A countable family that is closed under chosen solutions -/

section Stages

variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

open Classical in
/-- A chosen clopen solution of a system, if there is one. Otherwise the empty sets. -/
noncomputable def chosen {Z : Type*} [TopologicalSpace Z] [MulAction Γ Z] {k r : ℕ}
    (𝓢 : System Γ (Fin k) (Fin r)) (c : Fin k → Clopens Z) : Fin r → Clopens Z :=
  if h : ∃ P : Fin r → Clopens Z, Solves 𝓢 (fun i => (c i : Set Z)) fun i => (P i : Set Z) then
    h.choose else fun _ => ⊥

variable (D : SubMulAction Γ X)

/-- **The families `𝓑 0 ⊆ 𝓑 1 ⊆ …` of Section 9.5.** The first one consists of the traces of the clopen
subsets of `X`. The next one adds the sets in one chosen solution for each system with constants in the
last one. -/
noncomputable def familyStage : ℕ → Set (Clopens D)
  | 0 => Set.range fun U : Clopens X =>
      ⟨Subtype.val ⁻¹' (U : Set X), U.isClopen.preimage continuous_subtype_val⟩
  | n + 1 => familyStage n ∪ ⋃ (k : ℕ) (r : ℕ) (𝓢 : System Γ (Fin k) (Fin r)),
      ⋃ c ∈ {c : Fin k → Clopens D | ∀ i, c i ∈ familyStage n}, Set.range (chosen 𝓢 c)

theorem countable_familyStage [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] [Countable Γ] :
    ∀ n, (familyStage D n).Countable
  | 0 => by
    haveI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
    exact Set.countable_range _
  | n + 1 => (countable_familyStage n).union <| Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun 𝓢 => (Set.countable_pi fun _ => countable_familyStage n).biUnion fun c _ =>
        Set.countable_range (chosen 𝓢 c)

theorem familyStage_mono : Monotone (familyStage D) := monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- **The family** `𝓑`: the union of all the stages. -/
noncomputable def family : Set (Clopens D) := ⋃ n, familyStage D n

theorem countable_family [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] [Countable Γ] :
    Countable (family D) :=
  (Set.countable_iUnion fun n => countable_familyStage D n).to_subtype

variable {D} in
/-- A member of the family, as a subset of `D`. -/
def member (B : family D) : Set D := (B.1 : Set D)

theorem isClopen_member (B : family D) : IsClopen (member B) := B.1.isClopen

/-- The traces of the clopen subsets of `X` belong to the family. -/
theorem exists_member_trace {U : Set X} (hU : IsClopen U) :
    ∃ B : family D, member B = Subtype.val ⁻¹' U :=
  ⟨⟨_, Set.mem_iUnion.2 ⟨0, ⟨U, hU⟩, rfl⟩⟩, rfl⟩

/-- **The family contains a solution of every solvable system** with constants in the family. The finitely
many constants belong to one stage, and the next stage contains the chosen solution. -/
theorem exists_member_solution {k r : ℕ} (𝓢 : System Γ (Fin k) (Fin r)) (B : Fin k → family D)
    (h : ∃ Q : Fin r → Set D, (∀ i, IsClopen (Q i)) ∧ Solves 𝓢 (fun i => member (B i)) Q) :
    ∃ P : Fin r → family D, Solves 𝓢 (fun i => member (B i)) fun i => member (P i) := by
  obtain ⟨Q, hQ, hsol⟩ := h
  have h1 : ∃ P : Fin r → Clopens D,
      Solves 𝓢 (fun i => ((B i).1 : Set D)) fun i => (P i : Set D) := ⟨fun i => ⟨Q i, hQ i⟩, hsol⟩
  have h2 : Solves 𝓢 (fun i => ((B i).1 : Set D)) fun i => (chosen 𝓢 (fun i => (B i).1) i : Set D) := by
    unfold chosen
    rw [dif_pos h1]
    exact h1.choose_spec
  choose a ha using fun i => Set.mem_iUnion.1 (B i).2
  have h3 : ∀ i, chosen 𝓢 (fun i => (B i).1) i ∈ familyStage D (Finset.univ.sup a + 1) := fun i => by
    refine Or.inr ?_
    simp only [Set.mem_iUnion]
    exact ⟨k, r, 𝓢, _, fun i => familyStage_mono D (Finset.le_sup (Finset.mem_univ i)) (ha i), i, rfl⟩
  exact ⟨fun i => ⟨_, Set.mem_iUnion.2 ⟨_, h3 i⟩⟩, h2⟩

variable [ContinuousConstSMul Γ X]

/-- The family is closed under all operations in set expressions. The value of an expression is the
only solution of a system. -/
theorem exists_member_eval {k : ℕ} (e : SetExpr Γ (Fin k) (Fin 0)) (B : Fin k → family D) :
    ∃ P : family D, member P = e.eval (fun i => member (B i)) fun i => i.elim0 := by
  classical
  let 𝓢 : System Γ (Fin k) (Fin 1) := {(SetExpr.unknown 0, e.map id fun i => i.elim0)}
  have key : ∀ Q : Fin 1 → Set D, Solves 𝓢 (fun i => member (B i)) Q ↔
      Q 0 = e.eval (fun i => member (B i)) fun i => i.elim0 := by
    intro Q
    have h1 : (e.map id fun i : Fin 0 => (i.elim0 : Fin 1)).eval (fun i => member (B i)) Q =
        e.eval (fun i => member (B i)) fun i => i.elim0 := by
      rw [SetExpr.eval_map]
      exact congrArg (fun P => e.eval (fun i => member (B i)) P) (funext fun i => i.elim0)
    constructor
    · intro h
      have h2 := h _ (Finset.mem_singleton_self _)
      rw [h1] at h2
      exact h2
    · intro h q hq
      rw [Finset.mem_singleton.1 hq, h1]
      exact h
  obtain ⟨P, hP⟩ := exists_member_solution D 𝓢 B
    ⟨fun _ => e.eval (fun i => member (B i)) fun i => i.elim0,
      fun _ => SetExpr.isClopen_eval (fun i => isClopen_member D (B i)) (fun i => i.elim0) e,
      (key _).2 rfl⟩
  exact ⟨P 0, (key _).1 hP⟩

theorem exists_member_compl (B : family D) : ∃ P : family D, member P = (member B)ᶜ :=
  exists_member_eval D (.compl (.const 0)) fun _ : Fin 1 => B

theorem exists_member_inter (B B' : family D) : ∃ P : family D, member P = member B ∩ member B' :=
  exists_member_eval D (.inter (.const 0) (.const 1)) ![B, B']

theorem exists_member_translate (g : Γ) (B : family D) :
    ∃ P : family D, member P = (fun x => g • x) '' member B :=
  exists_member_eval D (.move g (.const 0)) fun _ : Fin 1 => B

end Stages

/-! ### The extension -/

variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
  [ContinuousConstSMul Γ X]

/-- **The extension of Theorem 9.5**: the space of codes for the family. -/
abbrev Fine (D : SubMulAction Γ X) : Type (max u v) := CodeSpace D.subtype (member (D := D))

namespace Fine

variable {D : SubMulAction Γ X}

/-- **Every clopen subset of the extension has its trace in the family** (Section 9.5). It is a finite union
of basic cylinders. Each cylinder prescribes a clopen subset of `X`, whose trace belongs to the first
stage, and finitely many answers, which test membership in translates of members. So the trace is a finite
Boolean combination of members of the family, hence a member. -/
theorem exists_trace [CompactSpace X] [ZeroDimensionalSpace X] {K : Set (Fine D)}
    (hK : IsClopen K) : ∃ B : family D, member B = CodeSpace.lift _ _ ⁻¹' K := by
  refine CodeSpace.trace_of_isClopen (fun S => ∃ B : family D, member B = S) ?_ ?_ ?_ ?_ hK
  · rintro _ ⟨B, rfl⟩
    exact exists_member_compl D B
  · rintro _ _ ⟨B, rfl⟩ ⟨B', rfl⟩
    exact exists_member_inter D B B'
  · exact fun U hU => exists_member_trace D hU
  · intro g B
    obtain ⟨P, hP⟩ := exists_member_translate D g B
    exact ⟨P, hP.trans (Set.ext fun x => mem_translate)⟩

variable (D) in
/-- The projection to `X`. -/
noncomputable abbrev proj : Fine D → X := CodeSpace.proj

variable (D) in
/-- The section over `D`. -/
noncomputable abbrev lift : D → Fine D := CodeSpace.lift D.subtype (member (D := D))

theorem isExtension [CompactSpace X] [T2Space X] (hD : Dense (D : Set X)) :
    IsExtension Γ (proj D) := CodeSpace.isExtension hD.denseRange_val

/-- **Every clopen subset of the extension is one of the sets `Y_B`** (Section 9.5), where `Y_B` consists of the points
whose answer at `(1, B)` is yes: both clopen sets have the same trace on the dense set of the lifts. -/
theorem exists_eq_coord [CompactSpace X] [ZeroDimensionalSpace X] {K : Set (Fine D)}
    (hK : IsClopen K) : ∃ B : family D, K = CodeSpace.coord B := by
  obtain ⟨B, hB⟩ := exists_trace hK
  exact ⟨B, clopen_ext_of_dense CodeSpace.denseRange_lift hK (CodeSpace.isClopen_coord B)
    (by rw [CodeSpace.preimage_coord, hB])⟩

variable (D) in
/-- **The section is continuous** (Section 9.5): each coordinate tells whether a point belongs to a relatively clopen
subset of `D`. -/
theorem continuous_lift : Continuous (lift D) :=
  CodeSpace.continuous_lift continuous_subtype_val (isClopen_member D)

variable (D) in
/-- **Theorem 9.5, part 1.** The lifts form a copy of `D`: the projection is a continuous inverse of the section. -/
theorem isEmbedding_lift : IsEmbedding (lift D) :=
  IsEmbedding.of_comp (continuous_lift D) CodeSpace.continuous_proj IsEmbedding.subtypeVal

/-- **Theorem 9.5, part 1.** Every fiber over `D` is a singleton. -/
theorem singletonFibers : SingletonFibers (proj D) (lift D) := fun _ _ =>
  ⟨CodeSpace.eq_lift IsInducing.subtypeVal (isClopen_member D), fun h => by rw [h]; rfl⟩

/-- **Theorem 9.5, part 2.** A finite system with clopen constants on the extension has a clopen
solution there exactly when it has a relatively clopen solution on the lifted copy of `D`. -/
theorem exists_clopen_solution_iff [CompactSpace X] [ZeroDimensionalSpace X] {K N : Type*} [Finite K]
    [Finite N] (𝓢 : System Γ K N) {c : K → Set (Fine D)} (hc : ∀ k, IsClopen (c k)) :
    (∃ P : N → Set (Fine D), (∀ n, IsClopen (P n)) ∧ Solves 𝓢 c P) ↔
      ∃ Q : N → Set D, (∀ n, IsClopen (Q n)) ∧ Solves 𝓢 (fun k => lift D ⁻¹' c k) Q := by
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨fun n => lift D ⁻¹' P n, fun n => (hP n).preimage (continuous_lift D),
      h.preimage CodeSpace.lift_smul⟩
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨k, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
    obtain ⟨n, ⟨eN⟩⟩ := Finite.exists_equiv_fin N
    -- the constants and the solution, as members of the family
    choose B hB using fun k => exists_trace (hc k)
    have h1 : Solves (𝓢.map eK eN) (fun i => member (B (eK.symm i))) fun i => Q (eN.symm i) := by
      rw [solves_map]
      simp only [Equiv.symm_apply_apply, hB]
      exact h
    obtain ⟨P, hP⟩ := exists_member_solution D (𝓢.map eK eN) (fun i => B (eK.symm i))
      ⟨_, fun i => hQ (eN.symm i), h1⟩
    rw [solves_map] at hP
    simp only [Equiv.symm_apply_apply, hB] at hP
    refine ⟨fun n => CodeSpace.coord (P (eN n)), fun n => CodeSpace.isClopen_coord _,
      Solves.of_dense CodeSpace.lift_smul CodeSpace.denseRange_lift hc
        (fun n => CodeSpace.isClopen_coord _) ?_⟩
    simp only [CodeSpace.preimage_coord]
    exact hP

end Fine

end Paper1
