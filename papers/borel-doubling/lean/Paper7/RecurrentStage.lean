import Paper7.RecurrentHeight
import Paper7.RecurrentOrbit

/-! # Paper 7 §§5.1–5.2. Root components and the inverse limit

Stage j here retains levels strictly below j. A rooted decoration is
tested only at vertices reachable from the identity by older letters.
Erasing the newer letters copies that decoration to all components
and gives exactly the ambient description used by the recursion.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Stage

variable {n j : ℕ}

def visible (n j : ℕ) (v : Γ) : Prop :=
  ∃ w : Word, Before (plan n j).start w ∧ FreeGroup.mk w = v

/-- The printed tests restricted to the older root component. -/
def Valid (n j : ℕ) (x : Raw) : Prop :=
  ∀ i < j, ∀ v, visible n j v →
    counts n i (x (v,i)) ∧ fits (plan n i) (x (v,i)) ∧
    (∀ a, a ∈ (x (v,i)).out → rev a ∉ (x (v,i)).inc) ∧
    (∀ a ∈ (plan n i).slots, a ∈ (x (v,i)).out ↔ a ∈ (x (v * edge a,i)).inc) ∧
    (0 < i → (x (v,i)).inc.Nonempty → (plan n i).target x v)

def erase (n j : ℕ) : Γ →* Γ :=
  FreeGroup.lift fun a => if a < (plan n j).start then FreeGroup.of a else 1

theorem erase_letter (n j : ℕ) (a : Slot) :
    erase n j (edge a) = if a.1 < (plan n j).start then edge a else 1 := by
  obtain ⟨a,b⟩ := a
  cases b <;> simp [erase,edge,FreeGroup.mk_eq_inv_of,FreeGroup.mk_eq_of]
  split <;> simp

theorem erase_word (n j : ℕ) (w : Word) :
    erase n j (FreeGroup.mk w) =
      FreeGroup.mk (w.filter fun a => decide (a.1 < (plan n j).start)) := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [show FreeGroup.mk (a::w) = edge a * FreeGroup.mk w from rfl, map_mul,
      erase_letter, ih, List.filter_cons]
    by_cases h : a.1 < (plan n j).start <;> simp only [h, decide_true, decide_false,
      ite_true, ite_false, Bool.false_eq_true, one_mul]
    rfl

theorem visible_erase (n j : ℕ) (v : Γ) : visible n j (erase n j v) := by
  obtain ⟨w,rfl⟩ := word_surj v
  exact ⟨_, fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2, (erase_word n j w).symm⟩

theorem erase_fix {w : Word} (h : Before (plan n j).start w) :
    erase n j (FreeGroup.mk w) = FreeGroup.mk w := by
  rw [erase_word, List.filter_eq_self.mpr (fun _ ha => decide_eq_true (h _ ha))]

/-- A stage witness on the root component gives a witness in the ambient coordinates. -/
theorem through {x : Raw} (h : Valid n j x) :
    ∃ y, Through n (plan n) j y ∧ Agrees j (plan n j).start y x := by
  let y : Raw := fun a => x (erase n j a.1, a.2)
  refine ⟨y, ?_, fun w hw i _ => by simp only [y, erase_fix hw]⟩
  intro i hi
  have atV (v) := h i hi _ (visible_erase n j v)
  refine ⟨fun v => (atV v).1, fun v => (atV v).2.1, fun v => (atV v).2.2.1, ?_, ?_⟩
  · intro v a
    by_cases ha : a ∈ (plan n i).slots
    · have old := (Rule.mem_slots.mp ha).2.trans_le (bounded n hi)
      simp only [y, map_mul, erase_letter, ite_eq_left old]
      exact (atV v).2.2.2.1 a ha
    · exact iff_of_false (fun e => ha ((atV v).2.1.1 e))
        (fun e => ha ((atV (v * edge a)).2.1.2 e))
  · intro v pos inc p hp
    have old : Before (plan n j).start p.1 :=
      fun a ha => ((older n i p hp).2 a ha).trans (start_strict n hi)
    simp only [y,map_mul,erase_fix old]
    exact (atV v).2.2.2.2 pos inc p hp

/-- A root component is legal exactly when it occurs in the limit. -/
theorem valid_iff (hn : 2 ≤ n) (x : Raw) :
    Valid n j x ↔ ∃ z : Z n, Agrees j (plan n j).start z.val x := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := through h
    obtain ⟨z,hz⟩ := extend_all hn hy
    exact ⟨z, fun w hw i hi => (hz w hw i hi).trans (e w hw i hi)⟩
  · rintro ⟨z,hz⟩ i hi v ⟨w,hw,rfl⟩
    have L := z.property i
    have atW {u : Word} (hu : Before (plan n j).start u) {k} (hk : k < j) :
        z.val (FreeGroup.mk w * FreeGroup.mk u,k) = x (FreeGroup.mk w * FreeGroup.mk u,k) := by
      rw [FreeGroup.mul_mk]
      apply hz _ _ _ hk
      intro a ha
      exact (List.mem_append.mp ha).elim (hw a) (hu a)
    rw [← hz w hw i hi]
    refine ⟨L.sizes _, L.valid _, L.sep _, ?_, ?_⟩
    · intro a ha
      have old : Before (plan n j).start [a] := by
        intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact (Rule.mem_slots.mp ha).2.trans_le (bounded n hi)
      rw [edge, ← atW old hi]
      exact L.linked _ a
    · intro pos inc p hp
      have old : Before (plan n j).start p.1 :=
        fun a ha => ((older n i p hp).2 a ha).trans (start_strict n hi)
      rw [← atW old ((older n i p hp).1.trans hi)]
      exact L.landing _ pos inc p hp


abbrev Coordinates (n j : ℕ) := {v // visible n j v} × Fin j

def restrict (n j : ℕ) (x : Raw) (a : Coordinates n j) := x (a.1.val,a.2.val)

theorem restrict_eq (x y : Raw) :
    restrict n j x = restrict n j y ↔ Agrees j (plan n j).start x y := by
  constructor
  · intro e w hw i hi
    exact congrFun e (⟨_,w,hw,rfl⟩,⟨i,hi⟩)
  · intro e
    funext a
    obtain ⟨⟨v,w,hw,rfl⟩,i⟩ := a
    exact e w hw i i.isLt

/-- Each stage is closed even in the larger product of countable alphabets. -/
theorem closed (hn : 2 ≤ n) (j : ℕ) :
    IsClosed (restrict n j '' {x | Valid n j x}) := by
  let f := fun x : Z n => restrict n j x.val
  have cf : Continuous f := continuous_pi fun a =>
    (continuous_apply (a.1.val,a.2.val)).comp continuous_subtypeVal
  have e : restrict n j '' {x | Valid n j x} = range f := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := (valid_iff hn x).mp hx
      exact ⟨z,(restrict_eq _ _).mpr hz⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,(valid_iff hn _).mpr ⟨z,fun _ _ _ _ => rfl⟩,rfl⟩
  rw [e]
  exact (isCompact_range cf).isClosed

/-- Every compatible family of rooted truncations has a unique full decoration. -/
theorem inverse_limit (hn : 2 ≤ n) (x : ℕ → Raw)
    (h : ∀ j, Valid n j (x j))
    (compat : ∀ j k, j ≤ k → Agrees j (plan n j).start (x k) (x j)) :
    ∃! z : Z n, ∀ j, Agrees j (plan n j).start z.val (x j) := by
  let C (j : ℕ) := {z : Z n | Agrees j (plan n j).start z.val (x j)}
  have cl (j) : IsClosed (C j) :=
    (isClosed_agrees _ _ _).preimage continuous_subtypeVal
  have ne : (univ ∩ ⋂ j, C j).Nonempty := by
    apply isCompact_univ.inter_iInter_nonempty _ cl
    intro s
    let k := s.sup id
    obtain ⟨z,hz⟩ := (valid_iff hn _).mp (h k)
    refine ⟨z,mem_univ _,mem_iInter₂.mpr fun j hj => ?_⟩
    have le : j ≤ k := Finset.le_sup (f := id) hj
    intro w hw i hi
    have old : Before (plan n k).start w :=
      fun a ha => (hw a ha).trans_le ((start_strict n).monotone le)
    exact (hz w old i (hi.trans_le le)).trans (compat j k le w hw i hi)
  obtain ⟨z,_,hz⟩ := ne
  refine ⟨z,mem_iInter.mp hz,?_⟩
  intro y hy
  apply Subtype.ext
  funext a
  obtain ⟨v,i⟩ := a
  let j := i + v.toWord.toFinset.sup Prod.fst + 1
  have hw : Before (plan n j).start v.toWord := by
    intro s hs
    have le : s.1 ≤ v.toWord.toFinset.sup Prod.fst := Finset.le_sup (List.mem_toFinset.mpr hs)
    have lt : j ≤ (plan n j).start := (start_strict n).id_le _
    unfold j at *
    omega
  have lt : i < j := by unfold j; omega
  simpa only [FreeGroup.mk_toWord] using
    (hy j _ hw i lt).trans ((mem_iInter.mp hz j : Agrees j (plan n j).start z.val (x j))
      _ hw i lt).symm

end Paper7.Recurrent.Stage
