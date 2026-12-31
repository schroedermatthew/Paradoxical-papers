import Paper5.AlgebraSpace

/-! # Computation of the period on an algebra (§2.1) -/

noncomputable section
namespace Paper5.SetSystem
open Classical Set TopologicalSpace
variable {Γ X : Type*} [Group Γ] [MulAction Γ X] (A : SetSystem Γ X)

def Simple (f : X → ℤ) : Prop :=
  (range f).Finite ∧ ∀ n, {x | f x = n} ∈ A.sets

def relations := AddSubgroup.closure {f : X → ℤ | ∃ (g : Γ) (h : X → ℤ), A.Simple h ∧
  f = fun x => h x - h (g • x)}

def restriction : C(A.Space,ℤ) →+ (X → ℤ) where
  toFun f := f ∘ A.point
  map_zero' := rfl
  map_add' _ _ := rfl

theorem simple_iff (f : X → ℤ) : A.Simple f ↔ ∃ u, A.restriction u = f := by
  constructor
  · rintro ⟨fin,h⟩
    let c (n : ℤ) := charFn (A.cell ⟨{x | f x = n},h n⟩)
    refine ⟨∑ i ∈ fin.toFinset, i • c i,funext fun x => ?_⟩
    change (∑ i ∈ fin.toFinset, i • c i) (A.point x) = f x
    simp only [sum_apply,smul_apply,c,charFn_apply,point_cell,mem_ofPred_eq]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rintro ⟨u,rfl⟩
    have hl := (IsLocallyConstant.iff_continuous _).mpr u.continuous
    exact ⟨hl.range_finite.subset (range_comp_subset_range A.point u),
      fun n => A.trace_mem ⟨{z | u z = n},hl.isClopen_fiber n⟩⟩

theorem map_relations : (differences Γ A.Space).map A.restriction = A.relations := by
  rw [differences,AddMonoidHom.map_closure,relations]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨g,u,rfl⟩,rfl⟩
    exact ⟨g,A.restriction u,(A.simple_iff _).mpr ⟨u,rfl⟩,funext fun x => by
      change u (A.point x) - u (g • A.point x) = u (A.point x) - u (A.point (g • x))
      rw [point_smul]⟩
  rintro ⟨g,h,hh,rfl⟩
  obtain ⟨u,rfl⟩ := (A.simple_iff h).mp hh
  refine ⟨_,⟨g,u,rfl⟩,funext fun x => ?_⟩
  change u (A.point x) - u (g • A.point x) = u (A.point x) - u (A.point (g • x))
  rw [point_smul]

theorem period_iff (n : ℤ) :
    (period Γ A.Space : ℤ) ∣ n ↔ (fun _ : X => n) ∈ A.relations := by
  rw [period_dvd_iff,←A.map_relations]
  have e : A.restriction (n • (1 : C(A.Space,ℤ))) = fun _ => n := by
    ext x
    change (n • (1 : C(A.Space,ℤ))) (A.point x) = n
    simp
  rw [← e]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨v,hv,h⟩
  have eq : v = n • (1 : C(A.Space,ℤ)) := ContinuousMap.ext
    (congrFun (A.dense.equalizer v.continuous (n • (1 : C(A.Space,ℤ))).continuous h))
  exact eq ▸ hv

def HasCharge : Prop :=
  ∃ μ : A.sets → ℝ, μ ⟨univ,A.algebra.univ_mem⟩ = 1 ∧
    (∀ i j : A.sets, Disjoint i.val j.val →
      μ ⟨i.val ∪ j.val,A.algebra.union_mem i.property j.property⟩ = μ i + μ j) ∧
    ∀ g i, μ (A.move g i) = μ i

theorem charge_iff : A.HasCharge ↔ Nonempty (ClopenCharge Γ A.Space ℝ) := by
  constructor
  · rintro ⟨μ,hu,ha,he⟩
    refine ⟨⟨fun u => μ (A.trace u),hu,fun u v h => ha (A.trace u) (A.trace v) ?_,fun g u => ?_⟩⟩
    · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (Set.disjoint_left.mp
        (show Disjoint (u : Set A.Space) (v : Set A.Space) from
          disjoint_iff.mpr (congrArg (fun w : Clopens A.Space => (w : Set A.Space))
            (disjoint_iff.mp h)))) h₁ h₂
    rw [←he g (A.trace u)]
    apply congrArg μ
    apply Subtype.ext
    ext x
    change g • A.point x ∈ u ↔ A.point (g • x) ∈ u
    rw [point_smul]
  rintro ⟨μ⟩
  refine ⟨fun i => μ.val (A.cell i),?_,fun i j h => ?_,fun g i => ?_⟩
  all_goals dsimp only
  · rw [A.ext (U := A.cell ⟨univ,A.algebra.univ_mem⟩) (V := ⊤)
      (fun x => (A.point_cell _ x).trans (iff_of_true trivial trivial)),μ.unit]
  · have e : A.cell ⟨i.val ∪ j.val,A.algebra.union_mem i.property j.property⟩ =
        A.cell i ⊔ A.cell j := by
      apply A.ext
      intro x
      rw [point_cell]
      exact or_congr (A.point_cell i x).symm (A.point_cell j x).symm
    have d : A.cell i ⊓ A.cell j = ⊥ := by
      apply A.ext
      intro x
      change (A.point x ∈ A.cell i ∧ A.point x ∈ A.cell j) ↔ False
      rw [point_cell,point_cell]
      exact iff_false_intro (fun e => Set.disjoint_left.mp h e.1 e.2)
    rw [e,μ.add _ _ (disjoint_iff.mpr d)]
  rw [←μ.inv g (A.cell i)]
  apply congrArg μ.val
  apply A.ext
  intro x
  rw [point_cell]
  change g • x ∈ i.val ↔ g • A.point x ∈ A.cell i
  rw [←point_smul,point_cell]

def Pieces (m n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (i : J → A.sets) (g : J → Γ),
    (∀ x, ∑ j, stack (i j).val 1 x = m) ∧
    (∀ y, ∑ j, stack (i j).val 1 ((g j)⁻¹ • y) = n)

theorem pieces_iff (m n : ℕ) : A.Pieces m n ↔ Equidecomp Γ A.Space m n := by
  rw [equidecomp_iff]
  have back (U : Set A.Space) (g : Γ) (x) :
      stack (motion g '' U) 1 (A.point x) = stack (A.point ⁻¹' U) 1 (g⁻¹ • x) := by
    have e : A.point x ∈ motion g '' U ↔ A.point (g⁻¹ • x) ∈ U := by
      rw [point_smul]
      exact ⟨fun ⟨z,h,eq⟩ => by rw [←eq,motion_apply,inv_smul_smul]; exact h,
        fun h => ⟨_,h,smul_inv_smul g (A.point x)⟩⟩
    exact if_congr e rfl rfl
  constructor
  · rintro ⟨J,inst,i,g,hl,hr⟩
    let U (j : J) := (A.cell (i j) : Set A.Space)
    have t (j) : A.point ⁻¹' U j = (i j).val := Set.ext (A.point_cell (i j))
    have check (V : J → Set A.Space) (hv : ∀ j, IsClopen (V j)) (k : ℕ)
        (h : ∀ x, ∑ j, stack (V j) 1 (A.point x) = k) :
        ∀ z, ∑ j, stack (V j) 1 z = k := by
      have c : Continuous (fun z => ∑ j, stack (V j) 1 z) :=
        continuous_finsetSum _ (fun j _ => (stack_lc (hv j) 1).continuous)
      exact congrFun (A.dense.equalizer c (continuous_const (y := k)) (funext h))
    refine ⟨J,inst,U,g,fun j => (A.cell (i j)).isClopen,
      check U (fun j => (A.cell (i j)).isClopen) m ?_,
      check _ (fun j => clopen_move (A.cell (i j)).isClopen (motion (g j))) n ?_⟩
    · intro x
      change ∑ j, stack (A.point ⁻¹' U j) 1 x = m
      simp_rw [t]
      exact hl x
    intro y
    change ∑ j, stack (motion (g j) '' U j) 1 (A.point y) = n
    simp_rw [back,t]
    exact hr y
  rintro ⟨J,inst,U,g,c,hl,hr⟩
  refine ⟨J,inst,fun j => A.trace ⟨U j,c j⟩,g,fun x => hl (A.point x),fun y => ?_⟩
  have he := hr (A.point y)
  simp_rw [back] at he
  exact he

/-- The extension of Theorem A(a,b) to invariant algebras of sets. -/
theorem classification [Nonempty X] :
    ∃ k : ℕ, (∀ n : ℤ, (k : ℤ) ∣ n ↔ (fun _ : X => n) ∈ A.relations) ∧
      (k = 0 ↔ A.HasCharge) ∧ (k = 0 → ∀ i j, A.Pieces i j ↔ i = j) ∧
      (0 < k → ∃ q, IsLeast {s | 1 ≤ s ∧ ∃ r > 0, A.Pieces s (s+r)} q ∧
        ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j →
          (A.Pieces i j ↔ q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i)) := by
  refine ⟨period Γ A.Space,A.period_iff,(theoremA_a.1.trans A.charge_iff.symm),
    fun hk i j => (A.pieces_iff i j).trans (infinite_iff_equal hk),fun hk => ?_⟩
  simp_rw [pieces_iff]
  exact theoremA_b hk

end Paper5.SetSystem
