import Paper7.StoneAugmentMark

/-! # Stone comparison. Local constancy of the simultaneous update

Each menu, chosen port and mark is computed from finitely many
locally constant observations. Choices depend only on the menu.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)
    {s : V → Option (Fin 3)} (cs : IsLocallyConstant s) (b : Bool) (d : ℕ)

private theorem gather {I A : Type} [Finite I] {f : V → I → A}
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f :=
  (LocallyConstant.unflip (fun i =>
    (⟨fun x => f x i,h i⟩ : LocallyConstant V A))).isLocallyConstant

private theorem has_port {f : V → Fin 3 → Prop}
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) :
    IsLocallyConstant (fun x => ∃ i, f x i) :=
  (gather (f := f) h).comp (fun g => ∃ i, g i)

private theorem way_of_menu_lc (h : IsLocallyConstant (P.Menu s b d)) :
    IsLocallyConstant (P.Way s b d) := by
  rw [show P.Way s b d = (fun x => ∃ i, P.Menu s b d x i) from
    funext fun x => propext (P.way_menu s b d x)]
  exact h.comp (fun g => ∃ i, g i)

include cs

theorem taken_lc (i : Fin 3) : IsLocallyConstant (fun x => P.Taken s x i) :=
  (P.clink i).comp₂
    ((cs.comp_continuous (P.cdst i)).comp₂ (P.crev i) (fun u v => u = some v))
    (fun a e => a = true ∧ e)

theorem menu_lc : IsLocallyConstant (P.Menu s b d) := by
  induction d with
  | zero =>
    apply gather
    intro i
    simp only [Menu]
    exact cs.comp₂ ((P.taken_lc cs i).comp₂ (P.cbit i) (fun t z => ¬ t ∧ z = b))
      (fun j h => j ≠ some i ∧ h)
  | succ k ih =>
    apply gather
    intro i
    simp only [Menu]
    have hw := (P.way_of_menu_lc b k ih).comp_continuous (P.cdst i)
    exact cs.comp₂ ((P.taken_lc cs i).comp₂ hw And) (fun j h => j ≠ some i ∧ h)

theorem offer_lc : IsLocallyConstant (P.offer s b d) :=
  (P.menu_lc cs b d).comp pick

theorem mark_lc (k : ℕ) : IsLocallyConstant (P.Mark s b d k) := by
  induction k with
  | zero =>
    have hw := P.way_of_menu_lc b d (P.menu_lc cs b d)
    exact cs.comp₂ hw (fun j h => j = none ∧ h)
  | succ k ih =>
    change IsLocallyConstant (fun x => ∃ i, s x = some i ∧ P.link x i = true ∧
      P.Mark s b d k (P.dst x i) ∧ P.offer s b (d-k) (P.dst x i) = P.rev x i)
    apply has_port
    intro i
    have ho := ((P.offer_lc cs b (d-k)).comp_continuous (P.cdst i)).comp₂ (P.crev i) Eq
    have hw := (ih.comp_continuous (P.cdst i)).comp₂ ho And
    exact cs.comp₂ ((P.clink i).comp₂ hw (fun l h => l = true ∧ h)) (fun j h => j = some i ∧ h)

theorem update_lc : IsLocallyConstant (P.update s b d) := by
  have a : IsLocallyConstant (P.selected s b d) := gather fun i => P.mark_lc cs b d i.val
  have e : IsLocallyConstant (fun x (i : Fin (d+1)) => P.offer s b (d-i.val) x) :=
    gather fun i => P.offer_lc cs b (d-i.val)
  exact (a.comp₂ e Prod.mk).comp₂ cs fun pair old =>
    if ∃ i, pair.1 i then some (pair.2 (pick pair.1)) else old

end Paper7.Stone.Ports