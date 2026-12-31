import Paper2.TowerLimit
import Paper2.EqualCells
import Paper2.FiniteSplit

/-! Permanent transitions of finite towers. A return from a top to its
base is temporary. The other transitions generate the relation Link. -/
noncomputable section

open Classical TopologicalSpace
namespace Paper2.Towers
variable {X Q : Type*} [TopologicalSpace X] {μ : Set X → Q}

def Link (F : X ≃ₜ X) (B : Set X) (x y : X) : Prop :=
  Relation.EqvGen (fun a b => F a ∉ B ∧ F a = b) x y

structure Stage (μ : Set X → Q) where
  F : X ≃ₜ X
  B : Set X
  cl : IsClopen B
  pres : ∀ U, IsClopen U → μ (F '' U) = μ U
  reach : ∀ x, ∃ b ∈ B, Link F B x b
  turn : ∀ x, Link F B x (F x)

namespace Stage
variable (s t u : Stage μ)

def Extends (t s : Stage μ) : Prop := t.B ⊆ s.B ∧ ∀ x, s.F x ∉ s.B → t.F x = s.F x

theorem extends_refl : s.Extends s := ⟨Set.Subset.rfl,fun _ _ => rfl⟩

variable {s t u}

theorem Extends.trans (h : u.Extends t) (g : t.Extends s) : u.Extends s := by
  refine ⟨h.1.trans g.1,fun x hx => ?_⟩
  have he := g.2 x hx
  exact (h.2 x (fun ha => hx (he ▸ g.1 ha))).trans he

theorem Extends.link (h : t.Extends s) {x y : X} (p : Link s.F s.B x y) :
    Link t.F t.B x y := by
  refine Relation.EqvGen.mono (r := fun a b => s.F a ∉ s.B ∧ s.F a = b) ?_ x y p
  intro a b hab
  rw [h.2 a hab.1]
  exact ⟨fun ha => hab.1 (h.1 ha), hab.2⟩

def top (s : Stage μ) : Set X := s.F ⁻¹' s.B

theorem Extends.top_sub (h : t.Extends s) : t.top ⊆ s.top := by
  intro x hx
  by_contra he
  exact he (show s.F x ∈ s.B from h.2 x he ▸ h.1 hx)

theorem Extends.inv_eq (h : t.Extends s) (x : X) (hx : x ∉ s.B) :
    t.F.symm x = s.F.symm x := by
  apply t.F.injective
  rw [t.F.apply_symm_apply, h.2 (s.F.symm x) (by simpa), s.F.apply_symm_apply]

def start (μ : Set X → Q) : Stage μ where
  F := Homeomorph.refl X
  B := Set.univ
  cl := isClopen_univ
  pres := by simp
  reach x := ⟨x,Set.mem_univ x,.refl x⟩
  turn x := .refl x

end Stage
end Paper2.Towers
