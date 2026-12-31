import Paper6.BoardChosen

/-! # Maps to the finite projections (§§7.2, 8–10)

Pointwise choices of unretained rows do not occur in the projected
coordinates. This proves continuity without a continuous completion. -/

noncomputable section
namespace Paper6.Board.Chosen
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open EdgeValues

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B} {n : ℕ}
  [TopologicalSpace Z] [MulAction Γ Z]
  (u : Chosen H J E w t n)

theorem retain (tr : Transport H) (fill : Filler H)
    (stage : (X : Set P.space) = H.stage J E w n)
    (I : Rows) (b : B) (f : ∀ j : I, Track Γ (Ltr F (ix j.val)))
    (ok : ∀ j, u.Solves (ix j.val) b (f j)) :
    ((b,u.flags b),u.c b,f) ∈ model X I := by
  let a : Flows Γ F := fun k =>
    if h : pos k ∈ I then f ⟨pos k,h⟩ else (u.solves fill b k).choose
  have good (k) : u.Solves k b (a k) := by
    by_cases h : pos k ∈ I
    · have e : a k = f ⟨pos k,h⟩ := dite_eq_left h
      exact e.symm ▸ (show u.Solves k b (f ⟨pos k,h⟩) from ok ⟨pos k,h⟩)
    · have e : a k = (u.solves fill b k).choose := dite_eq_right h
      rw [e]; exact (u.solves fill b k).choose_spec
  obtain ⟨y,hy⟩ := u.point tr stage b a good
  refine ⟨y,?_⟩
  unfold view
  rw [hy]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  obtain ⟨⟨_|k,hk⟩,hj⟩ := j
  · exact False.elim ((Nat.lt_irrefl 0) hk)
  change a k = f ⟨pos k,hj⟩
  exact dite_eq_left hj

theorem map_values (tr : Transport H) (fill : Filler H)
    (stage : (X : Set P.space) = H.stage J E w n) (I : Rows)
    (p : C(Z,B)) (ep : ∀ (g : Γ) z, p (g • z) = g • p z)
    (f : ∀ j : I, C(Z,Track Γ (Ltr F (ix j.val))))
    (ef : ∀ j (g : Γ) z, f j (g • z) = g • f j z)
    (ok : ∀ j z, u.Solves (ix j.val) (p z) (f j z)) :
    ∃ a : C(Z,model X I), (∀ (g : Γ) z, a (g • z) = g • a z) ∧
      ∀ z, (a z).val = ((p z,u.flags (p z)),u.c (p z),fun j => f j z) := by
  let a := fun z => (⟨_,u.retain tr fill stage I (p z) (fun j => f j z)
    (fun j => ok j z)⟩ : model X I)
  have ca : Continuous a :=
    ((p.continuous.prodMk (u.flags_cont.comp p.continuous)).prodMk
      ((u.c.continuous.comp p.continuous).prodMk (continuous_pi fun j =>
        (f j).continuous))).subtype_mk _
  refine ⟨⟨a,ca⟩,?_,fun _ => rfl⟩
  intro g z
  apply Subtype.ext
  change ((p (g • z),u.flags (p (g • z))),u.c (p (g • z)),fun j => f j (g • z)) =
    ((g • p z,g • u.flags (p z)),g • u.c (p z),fun j => g • f j z)
  simp only [ep,u.flags_shift,u.ec,ef]

theorem map_rows (tr : Transport H) (fill : Filler H)
    (stage : (X : Set P.space) = H.stage J E w n) (I : Rows)
    (p : C(Z,B)) (ep : ∀ (g : Γ) z, p (g • z) = g • p z)
    (f : ∀ j : I, C(Z,Track Γ (Ltr F (ix j.val))))
    (ef : ∀ j (g : Γ) z, f j (g • z) = g • f j z)
    (ok : ∀ j z, u.Solves (ix j.val) (p z) (f j z)) :
    ∃ a : C(Z,model X I), ∀ (g : Γ) z, a (g • z) = g • a z := by
  obtain ⟨a,e,_⟩ := u.map_values tr fill stage I p ep f ef ok
  exact ⟨a,e⟩

/-- §8. An equivariant continuous section with precisely the chosen
marks and labels, and all later marks empty. -/
theorem empty_map (tr : Transport H) (fill : Filler H)
    (stage : (X : Set P.space) = H.stage J E w n) :
    ∃ a : C(B,model X ∅), (∀ (g : Γ) b, a (g • b) = g • a b) ∧
      ∀ b, (a b).val.1 = (b,u.flags b) ∧ (a b).val.2.1 = u.c b := by
  obtain ⟨a,e,v⟩ := u.map_values tr fill stage ∅ (ContinuousMap.id B) (fun _ _ => rfl)
    (fun j => False.elim j.property) (fun j => False.elim j.property)
    (fun j => False.elim j.property)
  exact ⟨a,e,fun b => by rw [v]; exact ⟨rfl,rfl⟩⟩

include u in
theorem empty_period [ContinuousConstSMul Γ B] (tr : Transport H) (fill : Filler H)
    (stage : (X : Set P.space) = H.stage J E w n) (inf : Paper5.period Γ B = 0) :
    Paper5.period Γ (model X ∅) = 0 := by
  obtain ⟨a,e,_⟩ := u.empty_map tr fill stage
  exact empty_stage inf a e

end Paper6.Board.Chosen
