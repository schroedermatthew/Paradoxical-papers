import Paper6.BoardFill

/-! # The finite projections in §7.2
Start above any marked point of the stage. The omitted rows of one lift
suffice for all choices on the retained rows. Later marks are left alone. -/

namespace Paper6.Board
open Classical Set Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {n : ℕ}

/-- Only the labels in holes of stages already reached are prescribed. -/
def stageLabels (P : Rules Γ B F) (J : ℕ → Shape Γ) (w : ℕ → P.space)
    (n : ℕ) (r : B × Marks Γ) (c : Labels Γ) : Prop :=
  ∀ i < n, ∀ g ∈ marks r.2 i, ∀ k ≤ i, ∀ v ∈ (J i).B,
    c k (g*v) = (w i).val.2.1 k v

/-- One legal row with the incident values prescribed up to this stage. -/
def stageRow (P : Rules Γ B F) (J : ℕ → Shape Γ) (w : ℕ → P.space)
    (n : ℕ) (r : B × Marks Γ) (k : ℕ) (f : Track Γ (Ltr F k)) : Prop :=
  P.legal r.1 k f ∧ ∀ i < n, ∀ g ∈ marks r.2 i, k ≤ i → ∀ v s,
    P.touches (J i).B (w i) k v s → f (g*v) s = (w i).val.2.2 k v s

variable (stage : (X : Set P.space) = markLocus D J E P.readings (policy P J E w) n)
include stage

theorem stage_conditions (x : X) :
    stageLabels P J w n x.val.val.1 x.val.val.2.1 ∧
    ∀ k, stageRow P J w n x.val.val.1 k (x.val.val.2.2 k) := by
  have hx := x.property
  change x.val ∈ (X : Set P.space) at hx
  rw [stage] at hx
  constructor
  · intro i hi g hg k hk v hv
    have e := (hx.1 i hi g hg).2.2.1 k hk v hv
    change x.val.val.2.1 k (g⁻¹⁻¹*v) = _ at e
    rwa [inv_inv] at e
  intro k
  refine ⟨x.val.property k,?_⟩
  intro i hi g hg hk v s hv
  have e := (hx.1 i hi g hg).2.2.2 k hk v s hv
  change x.val.val.2.2 k (g⁻¹⁻¹*v) s = _ at e
  rwa [inv_inv] at e

/-- §7.2. Exact description over any marked point, including retained sets
that are empty or infinite and arbitrary labels at all unprotected sites. -/
theorem stage_projection (I : Rows) (r : B × Marks Γ) (hr : r ∈ marked X)
    (c : Labels Γ) (f : ∀ j : I, Track Γ (Ltr F (ix j.val))) :
    (r,c,f) ∈ model X I ↔ stageLabels P J w n r c ∧
      ∀ j : I, stageRow P J w n r (ix j.val) (f j) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨rfl,e⟩ := Prod.mk.inj hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨lab,rows⟩ := stage_conditions stage x
    exact ⟨lab,fun j => rows (ix j.val)⟩
  rintro ⟨lab,rows⟩
  obtain ⟨x,rfl⟩ := hr
  let a : Flows Γ F := fun k =>
    if h : pos k ∈ I then f ⟨pos k,h⟩ else x.val.val.2.2 k
  have ok (k) : stageRow P J w n x.val.val.1 k (a k) := by
    by_cases h : pos k ∈ I
    · have eq : a k = f ⟨pos k,h⟩ := dite_eq_left h
      rw [eq]
      exact rows ⟨pos k,h⟩
    have eq : a k = x.val.val.2.2 k := dite_eq_right h
    rw [eq]
    exact (stage_conditions stage x).2 k
  let y : P.space := ⟨(x.val.val.1,c,a),fun k => (ok k).1⟩
  have hy : y ∈ (X : Set P.space) := by
    rw [stage]
    obtain ⟨u,b,d,e⟩ := show x.val ∈ markLocus D J E P.readings (policy P J E w) n from
      stage ▸ (show x.val ∈ (X : Set P.space) from x.property)
    refine ⟨fun i hi g hg => ⟨(u i hi g hg).1,(u i hi g hg).2.1,?_,?_⟩,b,d,e⟩
    · intro k hk v hv
      change c k (g⁻¹⁻¹*v) = _
      rw [inv_inv]
      exact lab i hi g hg k hk v hv
    intro k hk v s hv
    change a k (g⁻¹⁻¹*v) s = _
    rw [inv_inv]
    exact (ok k).2 i hi g hg hk v s hv
  refine ⟨⟨y,hy⟩,Prod.ext rfl (Prod.ext rfl ?_)⟩
  funext j
  obtain ⟨⟨_|k,hk⟩,hj⟩ := j
  · exact False.elim ((Nat.lt_irrefl 0) hk)
  change a k = f ⟨pos k,hj⟩
  exact dite_eq_left hj

omit stage

/-- The marked point need only satisfy the marking rules. Apply (18) to
its finite prefix, then restore every later flag without changing any test. -/
theorem stage_marked {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}
    (tr : EdgeValues.Transport H) (fill : H.Completes) (hist : H.History J E w t n)
    (hs : (X : Set P.space) = H.stage J E w n) (r : B × Marks Γ)
    (ad : ∀ i < n, marks r.2 i ⊆ sites Γ E r.1 i)
    (nested : Nested J (marks r.2) n) (sep : Separated D J (marks r.2) n)
    (cov : Covers D J (marks r.2) (sites Γ E r.1) n) : r ∈ marked X := by
  let N := fun i => if i < n then marks r.2 i else ∅
  have eq (i) (hi : i < n) : N i = marks r.2 i := ite_eq_left hi
  have adm (i) (hi : i < n) : N i ⊆ sites Γ E r.1 i := by rw [eq i hi]; exact ad i hi
  have nest : Nested J N n := by
    intro i hi g hg u j hj
    rw [eq i hi] at hg
    rw [eq j (lt_trans (hist.data.geo.inner i hi u j hj).1 hi)]
    exact nested i hi g hg u j hj
  have far : Separated D J N n := by
    intro i j hij hj
    rw [eq i (lt_of_le_of_lt hij hj),eq j hj]
    exact sep i j hij hj
  have cover : Covers D J N (sites Γ E r.1) n := by
    intro i hi
    rw [eq i hi]
    exact cov i hi
  obtain ⟨x,b,_,patterns⟩ := fill J E w t n hist r.1 N adm nest far cover
    (fun _ h => ite_eq_right (not_lt_of_ge h))
  change x.val.1.1 = r.1 at b
  let y : P.space := ⟨(r,x.val.2),fun k => by rw [← b]; exact x.property k⟩
  suffices hy : y ∈ (X : Set P.space) from ⟨⟨y,hy⟩,rfl⟩
  rw [hs]
  refine ⟨?_,nested,sep,cov⟩
  intro i hi g hg
  have h := patterns i hi g (by rw [eq i hi]; exact hg)
  refine ⟨ad i hi hg,ad i hi hg,?_⟩
  rw [tr.copy] at h ⊢
  exact h

/-- §7.2 with the actual data of a stage. No marked or full lift is an
input. Apply the completion theorem to obtain the omitted rows. -/
theorem stage_description {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}
    (tr : EdgeValues.Transport H) (fill : Filler H) (hist : H.History J E w t n)
    (hs : (X : Set P.space) = H.stage J E w n) (r : B × Marks Γ)
    (ad : ∀ i < n, marks r.2 i ⊆ sites Γ E r.1 i)
    (nested : Nested J (marks r.2) n) (sep : Separated D J (marks r.2) n)
    (cov : Covers D J (marks r.2) (sites Γ E r.1) n)
    (I : Rows) (c : Labels Γ) (f : ∀ j : I, Track Γ (Ltr F (ix j.val))) :
    (r,c,f) ∈ model X I ↔ stageLabels P J w n r c ∧
      ∀ j : I, stageRow P J w n r (ix j.val) (f j) := by
  have hr := stage_marked tr (fill.finite tr) hist hs r ad nested sep cov
  have h : (X : Set P.space) = markLocus D J E P.readings (policy P J E w) n := by
    rw [hs]
    unfold MarkSetup.stage MarkSetup.pattern
    rw [tr.copy]
    rfl
  exact stage_projection h I r hr c f

end Paper6.Board
