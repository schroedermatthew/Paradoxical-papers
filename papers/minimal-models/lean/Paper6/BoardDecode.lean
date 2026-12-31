import Paper6.BoardCode

/-! # Decoding and repacking the actual projections (§§7.3–7.4) -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}

theorem forced_of_covered {r : B × Marks Γ} {k : ℕ} {v : Γ}
    (hv : v ∈ covered J r k) (s : F.slot k) : forced J w r k v s := by
  obtain ⟨_,i,hk,_,g,hg,h⟩ := mem_iUnion.mp hv
  obtain ⟨a,ha,rfl⟩ := (mem_hole _ _ _ _).mp h
  exact ⟨i,hk,g,hg,.inl (by simpa)⟩

theorem fits_agree {r : B × Marks Γ} {k : ℕ} {f g : Track Γ (Ltr F k)}
    (hf : fits P J w r k f) (hg : fits P J w r k g) {v : Γ} {s : F.slot k}
    (h : forced J w r k v s) : f v s = g v s := by
  obtain ⟨i,hk,a,ha,hs⟩ := h
  simpa using (hf.2 _ hk _ ha _ _ hs).trans (hg.2 _ hk _ ha _ _ hs).symm

theorem label_shift (I : Rows) (g : Γ) (x : model X I) (t : Site Γ) :
    label X I (g • x) (g • t) = label X I x t :=
  congrArg (x.val.2.1 t.1) (inv_mul_cancel_left _ _)

theorem label_meas (I : Rows) [MeasurableSpace (model X I)] [BorelSpace (model X I)] :
    Measurable (label X I) := by
  refine Measurable.of_eval fun t => ?_
  have h : Continuous (fun x : model X I => x.val.2.1 t.1 t.2) :=
    (Track.read _).comp ((continuous_apply _).comp continuous_subtypeVal.snd.fst)
  exact h.measurable

theorem empty_inj (X : SubMulAction Γ P.space) :
    Injective (fun a => (forget X ∅ a,label X ∅ a)) := by
  intro x y h
  obtain ⟨r,c⟩ := Prod.mk.inj h
  refine Subtype.ext (Prod.ext (congrArg Subtype.val r) (Prod.ext ?_ ?_))
  · exact funext fun k => funext fun v => congrFun c (k,v)
  · exact funext fun k => False.elim k.property

namespace Limit
variable (H : Limit D J E w X)
include H

theorem read_row (I : Rows) (x : model X I) (k : I) :
    fits P J w x.val.1 (ix k.val) (x.val.2.2 k) := by
  obtain ⟨a,rfl⟩ := onto X I x
  exact H.row a _

/-- Recover all forced slots from the marks and all other slots from
the numbered words, for an arbitrary subset of retained families. -/
theorem recover (I : Rows) (x y : model X I) (r : forget X I x = forget X I y)
    (c : label X I x = label X I y)
    (e : ∀ t, active J I x.val.1 t → word J w X I x t = word J w X I y t) : x = y := by
  have b : x.val.1 = y.val.1 := congrArg Subtype.val r
  refine Subtype.ext (Prod.ext b (Prod.ext (funext fun k =>
    funext fun v => congrFun c (k,v)) ?_))
  funext j
  obtain ⟨⟨_ | k,hk⟩,hj⟩ := j
  · exact False.elim ((Nat.lt_irrefl 0) hk)
  let j : I := ⟨pos k,hj⟩
  funext v s
  have fy := H.read_row I y j
  rw [← b] at fy
  by_cases h : forced J w x.val.1 (ix j.val) v s
  · exact fits_agree (H.read_row I x j) fy h
  change pos k ∈ I at hj
  have eq := e (k,v) ⟨hj,fun hv => h (forced_of_covered hv s)⟩
  simp only [word,dite_eq_left hj] at eq
  have u : mask J w X I x (pos k) hj v = mask J w X I y (pos k) hj v :=
    (Fintype.equivFin _).injective (Fin.ext eq)
  have a := congrFun u s
  unfold mask at a
  rw [← b,ite_eq_right h,ite_eq_right h] at a
  exact a

theorem repack (I : Rows) (x : model X I) (c : Site Γ → Bits)
    (e : ∀ t, ¬active J I x.val.1 t → c t = label X I x t) :
    ∃ a, forget X ∅ a = forget X I x ∧ label X ∅ a = c := by
  obtain ⟨a,rfl⟩ := onto X I x
  let d : Labels Γ := fun k v => c (k,v)
  obtain ⟨z,hz⟩ := H.put a d _ (fun k v hv => e (k,v) (fun h => h.2 hv)) (H.row a)
  refine ⟨project X ∅ z,Subtype.ext ?_,funext ?_⟩
  · exact congrArg Prod.fst hz
  · intro t
    exact congrArg (fun u : Raw Γ B F => u.2.1 t.1 t.2) hz

end Limit
end Paper6.Board
