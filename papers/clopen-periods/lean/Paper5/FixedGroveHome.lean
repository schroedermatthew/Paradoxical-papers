import Paper5.FixedGroveEnds

/-!
# Theorem C(a), §9.2. Identifying the choice space

An equivariant function into the free boundary gives one arrow at each
vertex by taking the first letter. These arrows recover the whole
function, since shifting the starting vertex removes the first letter.
-/

noncomputable section
namespace Paper5.FixedGrove
open Paper4 Grove Scale

variable {Γ κ X : Type} [Group Γ] [Fintype κ] [Nontrivial κ]
  [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {ρ : FreeGroup κ →* Γ} {hρ : Function.Injective ρ}

local notation "F" => forest ρ hρ X
local notation "R" => induced ρ hρ (ends κ)

def arrow (f : R) (v : V Γ Unit) :=
  ((f.val v.pos).val 0).map (step ρ v)

omit [Fintype κ] [Nontrivial κ] in
theorem arrow_iff (f : R) (v : V Γ Unit) (l : κ × Bool) :
    arrow f v = some (step ρ v l) ↔ (f.val v.pos).val 0 = some l := by
  unfold arrow
  cases (f.val v.pos).val 0 <;> simp [(step_injective ρ hρ v).eq_iff]

theorem arrow_closed (x : X) (f : R) (v : V Γ Unit) : (F).ClosedAt x (arrow f) v := by
  constructor
  · intro w hw
    exact (neighbors ρ _ _).mpr (by
      obtain ⟨l,_,h⟩ := Option.map_eq_some_iff.mp hw
      exact ⟨l,h.symm⟩)
  intro w hw
  obtain ⟨l,rfl⟩ := (neighbors ρ _ _).mp hw
  have e := arrow_iff f (step ρ v l) (bar l)
  rw [back] at e
  rw [arrow_iff,Ne,e]
  change _ ↔ ¬ (f.val (v.pos * ρ (FreeGroup.mk [l]))).val 0 = some (bar l)
  rw [shift_right,←mk_bar,SubMulAction.val_smul,Word.smul_letter,Boundary.first_push,bar_bar,not_not]

def write (x : X) (f : R) : (F).Whole :=
  ⟨⟨(x,arrow f),arrow_closed x f⟩,fun v h => (f.val v.pos).property 0
    (Option.map_eq_none_iff.mp h.2)⟩

omit [Fintype κ] [Nontrivial κ] in
theorem eq_of_first (f t : R) (h : ∀ g, (f.val g).val 0 = (t.val g).val 0) : f = t := by
  refine Subtype.ext (funext fun g => Subtype.ext (Word.ext fun n => ?_))
  induction n generalizing g with
  | zero => exact h g
  | succ n ih =>
    obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp ((f.val g).property 0)
    have e := ih (g * ρ (FreeGroup.mk [l]))
    rw [shift_right,shift_right,←mk_bar,SubMulAction.val_smul,SubMulAction.val_smul,
      Word.smul_letter,Word.smul_letter,Word.push_of_eq (by rw [bar_bar,hl]),
      Word.push_of_eq (by rw [bar_bar,← h,hl])] at e
    exact e

/-- The choices in the fixed forest are precisely the coinduced ends. -/
theorem identify (ρ : FreeGroup κ →* Γ) (hρ : Function.Injective ρ) (X : Type)
    [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X] :
    ∃ e : (forest ρ hρ X).Whole ≃ₜ (X × induced ρ hρ (ends κ)),
      (∀ z, (e z).1 = z.val.val.1) ∧ ∀ (g : Γ) z, e (g • z) = g • e z := by
  obtain ⟨q,hq,he⟩ := read_ends ρ hρ X
  have inv (z : (forest ρ hρ X).Whole) : write z.val.val.1 (q z) = z := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun v => ?_)))
    change arrow (q z) v = z.val.val.2 v
    obtain ⟨l,hl⟩ := pointed z v
    rw [hl,arrow_iff,hq,Option.some.injEq,first_shift]
    exact hl
  have inv' (x : X) (f : induced ρ hρ (ends κ)) : q (write x f) = f := by
    refine eq_of_first _ _ fun g => ?_
    rw [hq,eq_comm]
    apply (arrow_iff f (vertex g) _).mp
    exact (first_shift (write x f) g _).mp rfl
  let e : (forest ρ hρ X).Whole ≃ (X × induced ρ hρ (ends κ)) :=
    ⟨fun z => (z.val.val.1,q z),fun p => write p.1 p.2,inv,fun p => Prod.ext rfl (inv' _ _)⟩
  let _ := viaRange ρ hρ (ends κ)
  let _ : T2Space (induced ρ hρ (ends κ)) := (Coind.coords ρ.range (ends κ)).isEmbedding.t2Space
  have hc : Continuous e := (continuous_fst.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).prodMk q.continuous
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl,fun g z => Prod.ext rfl (he g z)⟩

end Paper5.FixedGrove
