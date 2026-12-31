import Paper5.GroveCore

/-! # Components of a moving forest and uniqueness of stops -/
noncomputable section
namespace Paper5.Grove.Family
open Classical Filter Topology

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {p q v : V Γ L}

theorem Linked.refl (F : Family Γ X L) (x : X) (p : V Γ L) : F.Linked x p p := .self

theorem Linked.trans (a : F.Linked x p q) (b : F.Linked x q v) : F.Linked x p v := by
  induction b with
  | self => exact a
  | edge _ e ih => exact ih.edge e

theorem Linked.symm (a : F.Linked x p q) : F.Linked x q p := by
  induction a with
  | self => exact .self
  | @edge v w _ e ih =>
    exact ((Linked.refl F x w).edge (Or.symm e)).trans ih

theorem Linked.carry (h : F.Linked x p q) (g : Γ) :
    F.Linked (g • x) (g • p) (g • q) := by
  induction h with
  | self => exact .self
  | @edge v w _ he ih => exact ih.edge ((or_congr (F.eqv g x v w) (F.eqv g x w v)).mpr he)

theorem Linked.open_at (a : F.Linked x p q) :
    ∀ᶠ y in 𝓝 x, F.Linked y p q := by
  induction a with
  | self => exact Eventually.of_forall fun _ => .self
  | @edge v w _ he ih =>
    have op : IsOpen {y | F.adj y v w} := (F.cl v w).isOpen.union (F.cl w v).isOpen
    filter_upwards [ih,op.mem_nhds he] with y hy e
    exact hy.edge e

inductive FromStop (F : Family Γ X L) (z : F.Stopped) (p : V Γ L) : V Γ L → Prop
  | self : FromStop F z p p
  | edge {v w : V Γ L} : FromStop F z p v → z.val.2 w = some v → FromStop F z p w

variable {z : F.Stopped}

theorem Linked.fromStop (h : F.Linked z.val.1 p q) (hp : p ∈ F.stops z) :
    F.FromStop z p q := by
  induction h with
  | self => exact .self
  | @edge v w _ he ih =>
    by_cases e : z.val.2 v = some w
    · cases ih with
      | self => simp [hp.2] at e
      | @edge u _ hu h' =>
        have a := Option.some.inj (e.symm.trans h')
        exact a.symm ▸ hu
    exact ih.edge (not_not.mp (mt ((z.property v).2 w he).mpr e))

theorem Linked.unique (h : F.Linked z.val.1 p q)
    (hp : p ∈ F.stops z) (hq : q ∈ F.stops z) : p = q := by
  cases h.fromStop hp with
  | self => rfl
  | edge _ e => have bad := hq.2.symm.trans e; contradiction

end Paper5.Grove.Family
