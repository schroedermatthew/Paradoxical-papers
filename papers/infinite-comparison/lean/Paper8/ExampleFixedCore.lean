import Paper8.ExampleFixedLimit

/-! §10.1. For a cyclically reduced element, forward and backward
iteration give the two fixed points in disjoint first-letter cylinders. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

theorem inverse_push {w : List Letter} {a z : Letter} (hr : FreeGroup.IsReduced w)
    (ha : w.head? = some a) (hz : w.getLast? = some z) :
    Push (evalWord w)⁻¹ (flip z) a := by
  have he : evalWord (FreeGroup.invRev w) = (evalWord w)⁻¹ := by
    rw [evalWord,evalWord,← map_inv,FreeGroup.inv_mk]
  have hi : FreeGroup.IsReduced (FreeGroup.invRev w) := by
    rw [FreeGroup.isReduced_iff_reduce_eq,FreeGroup.reduce_invRev,hr.reduce_eq]
  have hf : (FreeGroup.invRev w).head? = some (flip z) := by
    obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp hz
    rw [FreeGroup.invRev_append]
    rfl
  have hl : (FreeGroup.invRev w).getLast? = some (flip a) := by
    obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp ha
    rw [FreeGroup.invRev_cons]
    exact List.getLast?_concat
  rw [← he]
  simpa only [show flip (flip a) = a by simp [flip]] using word_push hi hf hl

def TwoFixed (g : Q) : Prop :=
  ∃ x y : Space, x ≠ y ∧ ∀ z : Space, g • z = z ↔ z = x ∨ z = y

theorem two_of_push {g : Q} {a b : Letter} (hab : a ≠ b)
    (hp : Push g a b) (hm : Push g⁻¹ b a) : TwoFixed g := by
  obtain ⟨x,hx,hfx,ux⟩ := hp.attracting hab
  obtain ⟨y,hy,hfy,uy⟩ := hm.attracting hab.symm
  refine ⟨x,y,fun e => hab (hx.symm.trans ((congrArg (fun z => read z 0) e).trans hy)),?_⟩
  intro z
  constructor
  · intro h
    by_cases hz : read z 0 = b
    · right
      exact uy z (by rw [← h,inv_smul_smul,h]) (by rwa [hz,ne_eq,eq_comm])
    · exact Or.inl (ux z h hz)
  · rintro (rfl | rfl)
    · exact hfx
    · exact (congrArg (fun u => g • u) hfy).symm.trans (smul_inv_smul _ _)

theorem two_of_cyclic {w : List Letter} (hc : FreeGroup.IsCyclicallyReduced w)
    (hn : w ≠ []) : TwoFixed (evalWord w) := by
  let a := w.head hn
  let z := w.getLast hn
  have ha : w.head? = some a := List.head?_eq_some_head hn
  have hz : w.getLast? = some z := List.getLast?_eq_some_getLast hn
  have sep : a ≠ flip z := separated (hc.2 z hz a ha)
  exact two_of_push sep (word_push hc.1 ha hz) (inverse_push hc.1 ha hz)

end Paper8.Ends
