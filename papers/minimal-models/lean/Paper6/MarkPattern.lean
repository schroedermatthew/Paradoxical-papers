import Paper6.MarkTests

/-! # What an occurrence of a scheduled mark forces, §6.2 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [TopologicalSpace B] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {n i : ℕ} {R : Readings Γ B W}

/-- Reading the mark tests includes the absent marks. A mark of the
smaller scale at the tested site cannot be separated from the large hole. -/
theorem mark_iff_listed (hr : Geometry D J (n+1)) {M : ℕ → Set Γ}
    (hn : Nested J M (n+1)) (hs : Separated D J M (n+1))
    (h : 1 ∈ M n) (hi : i < n) {v : Γ} (hv : v ∈ (J n).B) :
    v ∈ M i ↔ (v,i) ∈ (J n).inner := by
  constructor
  · intro he
    by_contra no
    have hv' : v ∈ hole J 1 n := (mem_hole J _ _ _).mpr ⟨v,hv,one_mul _⟩
    have d := hs i n hi.le (Nat.lt_succ_self _) _ he _ h
      (fun e => hi.ne (Prod.mk.inj e).2) (by simpa)
      v (hr.center (by omega) v) v hv'
    rw [D.self] at d
    omega
  intro e
  simpa using hn n (Nat.lt_succ_self _) _ h _ _ e

/-- Data copied from the witness at one step, including every smaller
mark on the support of the scheduled test. -/
structure Witness (R : Readings Γ B W) (J : ℕ → Shape Γ) (T : Test Γ B)
    (n : ℕ) (w : W) : Prop where
  ready : T.Ready n
  meets : w ∈ R.cylinder T
  support : T.support ⊆ (J n).B
  listed : ∀ g i, (g,i) ∈ (J n).inner → g ∈ R.mark w i
  selected : ∀ i < n, ∀ v ∈ T.support, v ∈ R.mark w i → (v,i) ∈ (J n).inner

/-- The part of (M1) and (E4) seen at the center. In particular, all
coordinates with source in the shape agree. Loops read as zero. -/
structure AtCenter (R : Readings Γ B W) (J : ℕ → Shape Γ) (T : Test Γ B)
    (n : ℕ) (w y : W) : Prop where
  base : R.base y ∈ T.1
  rows : ∀ k ≤ n, ∀ v ∈ (J n).B, R.row y k v = R.row w k v

theorem centered_test (hr : Geometry D J (n+1)) {T : Test Γ B} {w y : W}
    (hw : Witness R J T n w) (hn : Nested J (R.mark y) (n+1))
    (hs : Separated D J (R.mark y) (n+1)) (h : 1 ∈ R.mark y n)
    (pat : AtCenter R J T n w y) : y ∈ R.cylinder T := by
  refine ⟨pat.base,?_⟩
  rintro ⟨⟨v,i,r⟩,a⟩ ha
  have hv : v ∈ T.support := mem_image.mpr ⟨_,ha,rfl⟩
  have hi := hw.ready _ ha
  refine Eq.trans ?_ (hw.meets.2 _ ha)
  cases r with
  | none =>
    have hm : v ∈ R.mark y i ↔ v ∈ R.mark w i :=
      (mark_iff_listed hr hn hs h hi (hw.support hv)).trans
        ⟨hw.listed v i,hw.selected i hi v hv⟩
    simp [Readings.observe,hm]
  | some j =>
    exact congrFun (pat.rows i hi v (hw.support hv)) j

variable [MulAction Γ W]

/-- (16). Translate the center to the identity. The new point
satisfies every base, mark, label and flow test. -/
theorem forces16 (hr : Geometry D J (n+1)) {T : Test Γ B} {w : W}
    (hw : Witness R J T n w) (A : SubMulAction Γ W)
    (shift : ∀ (g : Γ) y, 1 ∈ R.mark (g⁻¹ • y) n ↔ g ∈ R.mark y n)
    (hn : ∀ y ∈ A, Nested J (R.mark y) (n+1))
    (hs : ∀ y ∈ A, Separated D J (R.mark y) (n+1))
    (pat : ∀ y ∈ A, 1 ∈ R.mark y n → AtCenter R J T n w y)
    (y : W) (hy : y ∈ A) (g : Γ) (hg : g ∈ R.mark y n) :
    g⁻¹ • y ∈ R.cylinder T := by
  have z := A.smul_mem g⁻¹ hy
  have e := (shift g y).mpr hg
  exact centered_test hr hw (hn _ z) (hs _ z) e (pat _ z e)

end Paper6
