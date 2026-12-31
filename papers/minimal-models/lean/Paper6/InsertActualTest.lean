import Paper6.RepairSeed
import Paper6.MarkActualGreedyChosen
import Paper6.BoardTest

/-! # §9.4. Combining the repaired rows on one domain

For the finite test use one chosen collection of marks and labels,
and the one space B × Z_d for the gcd d. The unused coordinates
have completions but are absent from the continuous projected map.
-/

noncomputable section
namespace Paper6.Repair.Data
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Flow Flow.Graph Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] (a : Data Γ B)
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {ws : ℕ → a.rules.space} {t : ℕ → Test Γ B}
  {k n : ℕ} {d : ℕ+} {f : a.map d}

/-- Recording the actual solution at the prescribed coordinates gives
an output of the filling problem at the chosen marks. -/
theorem repaired_row (u : Chosen a.setup J E ws t n)
    (good : a.Sol J ws u.mark n k d f) (z : a.test d) :
    u.Solves k z.1 (recordI k (fun e => ((good z).valid e).1)) := by
  have pf := (u.valid z.1).partial_row a.transport k
  rw [u.id] at pf
  refine ⟨?_,?_⟩
  · rw [u.id]
    exact a.A.record_legal a.one.symm a.H a.inc a.stay (good z).valid
      (good z).loops (good z).div
  intro v s h
  rw [u.id] at h
  let e := slotEdge v s
  have hit : ∃ i, k ≤ i ∧ ∃ g ∈ u.mark z.1 i, (a.net z.1).Touch J g i e := by
    rcases h with h|h
    · obtain ⟨_,i,ki,_,g,hg,hv⟩ := Set.mem_iUnion.mp h
      exact ⟨i,ki,g,hg,Or.inl (by cases s <;> exact hv)⟩
    obtain ⟨_,i,ki,_,g,hg,hv⟩ := Set.mem_iUnion.mp h
    exact ⟨i,ki,g,hg,.inr hv⟩
  obtain ⟨i,ki,g,hg,he⟩ := hit
  have hi : i < n := by
    by_contra! hn
    rw [u.empty _ _ hn] at hg
    contradiction
  apply Subtype.ext
  change f z e = (u.pre k z.1 v s).val
  refine Eq.trans ?_ (read_slot (u.pre k z.1) v s)
  exact ((good z).fits i ki hi g hg e he).trans
    (a.A.partialI_hit a.one.symm a.H a.inc a.stay a.init.C pf i ki g hg e he).symm

theorem row_map (u : Chosen a.setup J E ws t n) (ready : a.Ready J ws u.mark n k d) :
    ∃ r : C(a.test d,Field a.S a.m a.init.C k),
      (∀ (g : Γ) z, r (g • z) = g • r z) ∧ ∀ z, u.Solves k z.1 (r z) := by
  obtain ⟨f,_,ef,sol,_⟩ := ready
  let h := fun z e => ((sol z).valid e).1
  refine ⟨⟨fun z => recordI k (h z),record_continuous h f.continuous⟩,?_,a.repaired_row u sol⟩
  intro g z
  funext v s
  apply Subtype.ext
  change f (g • z) (slotEdge v s) = f z (slotEdge (g⁻¹*v) s)
  have eq : move g (slotEdge (g⁻¹*v) s) = (slotEdge v s : a.edge) := by
    cases s <;> simp [slotEdge,move]
  rw [← eq,ef]

variable [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] {X : SubMulAction Γ a.rules.space}

/-- (19), Case I. A single product domain of period gcd F works for
every row in the finite family, with shared marks and labels. -/
theorem test19 (hf : IsFreeAction Γ B) (hist : a.setup.History J E ws t n)
    (ready : ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 →
      a.Ready J ws (Greedy.marks a.D hf J E n) n k d)
    (stage : (X : Set a.rules.space) = a.setup.stage J E ws n)
    (F : Finset ℕ+) (ne : F.Nonempty) (late : ∀ j ∈ F, j.val ≤ n) :
    Board.Test19 X F := by
  let d : ℕ+ := ⟨rowGcd F,rowGcd_pos (Finset.coe_nonempty.mpr ne)⟩
  let u := Greedy.chosen hf hist a.transport
  have each (j : (F : Rows)) : a.Ready J ws u.mark n (ix j.val) d := by
    have eq : ix j.val + 1 = j.val.val := Nat.sub_add_cancel j.val.property
    apply ready _ (Nat.lt_of_succ_le (eq.trans_le (late _ j.property)))
    rw [eq]
    exact rowGcd_dvd j.property
  choose r er ok using fun j => a.row_map u (each j)
  let p : C(a.test d,B) := ⟨Prod.fst,continuous_fst⟩
  obtain ⟨g,eg⟩ := u.map_rows a.transport a.fill stage F p (fun _ _ => rfl) r er ok
  intro z hz
  have dv := (period_dvd_iff Γ (a.test d) z).mpr (differences_pullback g eg hz)
  change ((period Γ (B × (a.init.get d).Z)) : ℤ) ∣ z at dv
  rw [(a.init.get d).product] at dv
  exact dv

end Paper6.Repair.Data
