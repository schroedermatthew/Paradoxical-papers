import Paper7.PairVisits
import Paper7.Packing

/-!
# Paper 7, §8.1. From a packing to a pairing

Use the outputs as the positive input slots, leaving zero for launches.
The finite alphabet records the moves in the packing. No freeness hypothesis
on the action or injectivity of the list of moves is required.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {G X : Type*} [Group G] [MulAction G X] {n : ℕ}

def moves {I : Type*} (s : I → G) (i : I) : X ≃ X :=
  MulAction.toPerm (s i)

section Label

variable (l : Code G X (n+1) n) {I : Type*} (e : I ≃ Set.range l)

def packet (x : X) (j : Fin (n+1)) : I × Fin (n+1) :=
  (e.symm ⟨l (x,j), Set.mem_range_self _⟩, (l (x,j)).2.succ)

def labels (i : I) : G := (e i).val.1

theorem step_packet (p : X × Fin (n+1)) :
    step (moves (labels l e)) (packet l e) p =
      ((dispatch l p).1, (dispatch l p).2.succ) := by
  obtain ⟨x,j⟩ := p
  simp [packet, labels, step, dispatch, moves]

def fromPacking (hi : Function.Injective (dispatch l)) :
    Launch (moves (labels l e) (X := X)) (Fin (n+1)) where
  d := packet l e
  start := 0
  fresh x j := Fin.succ_ne_zero _
  inj := by
    intro p q h
    rw [step_packet, step_packet] at h
    apply hi
    exact Prod.ext (congrArg (Prod.fst (β := Fin (n+1))) h) (Fin.succ_injective n (congrArg Prod.snd h))

variable [Fintype I]

omit [Group G] [MulAction G X] in
theorem packet_borel [MeasurableSpace X] (hm : ∀ t, MeasurableSet {p | l p = t}) :
    BorelChoice (packet l e) := by
  apply borel_table
  intro j
  have h : BorelChoice (fun x : X => (⟨l (x,j), Set.mem_range_self _⟩ : Set.range l)) := by
    intro t
    have eq : {x : X | (⟨l (x,j), Set.mem_range_self _⟩ : Set.range l) = t} =
        (fun x => (x,j)) ⁻¹' {p | l p = t.val} := by ext; simp [Subtype.ext_iff]
    rw [eq]
    exact (hm _).preimage (measurable_id.prodMk measurable_const)
  let : Fintype (Set.range l) := Fintype.ofEquiv I e
  exact h.comp (fun t => (e.symm t, t.val.2.succ))

omit [Group G] [MulAction G X] [Fintype I] in
theorem packet_local [TopologicalSpace X] (hm : IsLocallyConstant l) :
    IsLocallyConstant (packet l e) := by
  apply local_table
  intro j
  have h : IsLocallyConstant (fun x : X => (⟨l (x,j), Set.mem_range_self _⟩ : Set.range l)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h' := hm.comp_continuous (continuous_id.prodMk (continuous_const (y := j)))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h' x] with y hy
    exact Subtype.ext hy
  exact h.comp (fun t => (e.symm t, t.val.2.succ))

end Label

/-- The matching in the square of the graph of the finite packing moves. -/
theorem pairing_of_packs [MeasurableSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) (h : Packs G X (n+1) n) :
    ∃ (k : ℕ) (s : Fin k → G) (w : X → Word (Fin k)), BorelChoice w ∧
      Measurable (fun x => eval (moves s) (w x) x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨l, hf, hm, hi⟩ := h
  let := hf.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  exact ⟨_, labels l e, (fromPacking l e hi).match_borel (fun i => hg (labels l e i)⁻¹)
    (packet_borel l e hm) (fun i => hg (labels l e i))⟩

/-- The Baire-one word version from a clopen equivalence. -/
theorem pairing_of_clopen [TopologicalSpace X]
    (hg : ∀ g : G, Continuous (fun x : X => g • x)) (h : ClopenEquiv G X (n+1) n) :
    ∃ (k : ℕ) (s : Fin k → G) (w : X → Word (Fin k)),
      (∃ u : ℕ → X → Word (Fin k), (∀ n, IsLocallyConstant (u n)) ∧
        ∀ x, ∀ᶠ n in atTop, u n x = w x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨l, hf, hm, hi⟩ := h
  let := hf.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  exact ⟨_, labels l e, (fromPacking l e hi.1).match_baire_one (fun i => hg (labels l e i)⁻¹)
    (packet_local l e hm) (fun i => hg (labels l e i))⟩

end Paper7.Pairing

