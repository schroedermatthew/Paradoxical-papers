import Paper5.GroveLinks

/-! # Two directed bits in one component omit a joint value

Fix an edge. At either endpoint, one value of its bit prescribes
the direction to the other endpoint. This property propagates to
every vertex of the same component. The incoming neighbor is
recorded in the induction, so traversing an edge backwards is allowed.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L) {x : X} {e f : Edge Γ L}
local notation "W" => V Γ L

inductive Leads (F : Family Γ X L) (x : X) (e : Edge Γ L) : W → W → ℤ → Prop
  | left : Leads F x e e.1 e.2 0
  | right : Leads F x e e.2 e.1 1
  | next {v w u : W} {i : ℤ} : Leads F x e v w i → F.adj x v u → u ≠ w →
      Leads F x e u v i

theorem linked_leads {v : W} (hl : F.Linked x e.1 v) : ∃ w i, F.Leads x e v w i := by
  induction hl with
  | self => exact ⟨_,_,.left⟩
  | @edge v u _ h ih =>
    obtain ⟨w,i,l⟩ := ih
    by_cases e' : u = w
    · subst u
      cases l with
      | left => exact ⟨_,_,.right⟩
      | right => exact ⟨_,_,.left⟩
      | next prev _ _ => exact ⟨_,_,prev⟩
    exact ⟨v,i,.next l h e'⟩

theorem leads_force (he : F.edge x e.1 e.2) {v w : W} {i : ℤ} (h : F.Leads x e v w i)
    (z : F.Stopped) (hz : z.val.1 = x) (hb : F.bit e z = i) : z.val.2 v = some w := by
  subst x
  induction h with
  | left =>
    rw [F.bit_apply] at hb
    by_contra ne
    simp [he,ne] at hb
  | right =>
    rw [F.bit_apply] at hb
    exact ((z.property _).2 _ (F.adj_symm (.inl he))).mpr
      (fun t => by simp [t] at hb)
  | next _ h ne ih =>
    exact ((z.property _).2 _ (F.adj_symm h)).mpr
      (by rw [ih hb]; exact fun t => ne (Option.some.inj t.symm))

theorem bit_pair (_ne : e ≠ f) (he : F.edge x e.1 e.2) (hf : F.edge x f.1 f.2)
    (hl : F.Linked x e.1 f.1) :
    ∃ i j : ℤ, ∀ z : F.Stopped, z.val.1 = x → (F.bit e z - i)*(F.bit f z - j) = 0 := by
  obtain ⟨w,i,h⟩ := F.linked_leads (e := e) hl
  have bit {v w : W} {j : ℤ} (l : F.Leads x e v w j) : j = 0 ∨ j = 1 := by
    induction l with
    | left => exact .inl rfl
    | right => exact .inr rfl
    | next _ _ _ ih => exact ih
  refine ⟨1-i,if w = f.2 then 0 else 1,fun z hz => ?_⟩
  by_cases eq : F.bit e z = i
  · have t := F.leads_force he h z hz eq
    rw [mul_eq_zero]
    right
    rw [sub_eq_zero,F.bit_apply,hz,t]
    simp [hf,ite_not]
  have e' : F.bit e z = 0 ∨ F.bit e z = 1 := by rw [F.bit_apply]; split <;> simp
  have := bit h
  exact mul_eq_zero.mpr (Or.inl (by omega))

end Paper5.Grove.Family
