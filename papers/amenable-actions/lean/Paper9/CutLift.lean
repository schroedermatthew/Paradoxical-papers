import Paper9.CutModel

/-! Transfer of packings. The coding need not separate points. At a
potential collision test the *relative* group element on a clopen window,
then use closedness of its fixed-point set. Pullback cancels one move. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X I J D Z : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B : Set X} [TopologicalSpace Z] [MulAction G Z] {d : X → D}

lemma Factor.pull_chart [CompactSpace Z] (f : Factor G C d Z)
    {U V : Set Z} (a : ∀ x, f.e x ∈ U ↔ x ∈ A) (b : ∀ x, f.e x ∈ V ↔ x ∈ B)
    (p : Packing G U V I J) : ∃ q : Chart G C A B I J,
      ∀ i x, q.step i x = p.step i (f.e x) := by
  refine ⟨⟨fun i x => p.step i (f.e x),?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro i
    exact ⟨(p.lc i).range_finite.subset (range_comp_subset_range _ _),
      fun v => f.pull _ ((p.lc i).isClopen_fiber v)⟩
  · intro i x hx
    apply (b _).mp
    rw [f.equiv]
    exact p.into i _ ((a _).mpr hx)
  intro i j x y hx hy l e
  have eq := congrArg f.e e
  rw [f.equiv, f.equiv] at eq
  obtain ⟨rfl,t⟩ := p.inj i j _ _ ((a _).mpr hx) ((a _).mpr hy) l eq
  rw [t] at e
  exact ⟨rfl, MulAction.injective _ e⟩

def Chart.code (p : Chart G C A B I J) (x : X) :
    Prop × Prop × (I → G × J) := (x ∈ A,x ∈ B,fun i => p.step i x)

lemma Chart.read_code [Finite I] (p : Chart G C A B I J) (h : Law G C) (a : C A) (b : C B) :
    Read C p.code := h.pair (h.flag a) (h.pair (h.flag b) (h.rows p.read))

variable [T2Space Z] [ContinuousConstSMul G Z]

lemma Chart.lift (p : Chart G C A B I J) (f : Factor G C p.code Z) :
    ∃ U V : Set Z, IsClopen U ∧ IsClopen V ∧ (∀ x, f.e x ∈ U ↔ x ∈ A) ∧
      (∀ x, f.e x ∈ V ↔ x ∈ B) ∧ ∃ r : Packing G U V I J,
        ∀ i x, r.step i (f.e x) = p.step i x := by
  let U := {z | (f.obs z).1}
  let V := {z | (f.obs z).2.1}
  let s (i : I) (z : Z) := (f.obs z).2.2 i
  have hu : IsClopen U := closed_test (f.lc.comp Prod.fst)
  have hv : IsClopen V := closed_test (f.lc.comp (fun t => t.2.1))
  have hs (i : I) : IsLocallyConstant (s i) := f.lc.comp (fun t => t.2.2 i)
  have a (x) : f.e x ∈ U ↔ x ∈ A := by simp [U,f.agrees,Chart.code]
  have b (x) : f.e x ∈ V ↔ x ∈ B := by simp [V,f.agrees,Chart.code]
  have t (i x) : s i (f.e x) = p.step i x := by simp [s,f.agrees,Chart.code]
  refine ⟨U,V,hu,hv,a,b,⟨s,hs,?_,?_⟩,t⟩
  · intro i z hz
    have cov : z ∈ Uᶜ ∪ ((fun y => (s i y).1 • y) ⁻¹' V) := by
      apply f.dense.induction_on (p := fun y => y ∈ Uᶜ ∪ ((fun w => (s i w).1 • w) ⁻¹' V)) z
        (hu.compl.1.union (hv.1.preimage (move ((hs i).comp Prod.fst))))
      intro x
      by_cases hx : x ∈ A
      · right
        rw [mem_preimage,t,← f.equiv]
        exact (b _).mpr (p.into _ _ hx)
      exact Or.inl (fun hh => hx ((a _).mp hh))
    exact cov.resolve_left (fun h => h hz)
  intro i j z w hz hw l e
  let g := (s j w).1⁻¹ * (s i z).1
  have eq : g • z = w := by simp [g,mul_smul,e]
  let T := (U ∩ {y | s i y = s i z}) ∩ ((g • ·) ⁻¹' (U ∩ {y | s j y = s j w}))
  have ht : IsClopen T := (hu.inter ((hs i).isClopen_fiber _)).inter
    ((hu.inter ((hs j).isClopen_fiber _)).preimage (continuous_const_smul g))
  have mem : z ∈ T := ⟨⟨hz,rfl⟩,by rw [mem_preimage,eq]; exact ⟨hw,rfl⟩⟩
  have ok (x : X) (hx : f.e x ∈ T) : i = j ∧ f.e x = g • f.e x := by
    have hy := hx.2
    rw [mem_preimage,← f.equiv] at hy
    have u := (t i x).symm.trans hx.1.2
    have v := (t j (g • x)).symm.trans hy.2
    obtain ⟨ij,xy⟩ := p.inj i j x (g • x) ((a _).mp hx.1.1) ((a _).mp hy.1)
      (by rw [u,v]; exact l) (by rw [u,v]; simp [g,mul_smul])
    exact ⟨ij,(congrArg f.e xy).trans (f.equiv _ _)⟩
  obtain ⟨x,hx⟩ := f.dense.exists_mem_open ht.2 ⟨z,mem⟩
  refine ⟨(ok _ hx).1,?_⟩
  have fix : z ∈ Tᶜ ∪ {y | y = g • y} := by
    apply f.dense.induction_on (p := fun y => y ∈ Tᶜ ∪ {y | y = g • y}) z
      (ht.compl.1.union (isClosed_eq continuous_id (continuous_const_smul g)))
    exact fun x => or_iff_not_imp_left.mpr fun hh => (ok x (not_not.mp hh)).2
  exact Eq.trans (fix.resolve_left (fun h => h mem)) eq

end Paper9.Cut
