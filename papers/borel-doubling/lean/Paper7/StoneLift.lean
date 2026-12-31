import Mathlib.Topology.Connected.Separation
import Paper7.StonePack

/-! # Paper 7, §2.3. A finite packing lifts through the evaluation map

Density turns the lifted clopens into a partition. To test a collision
between two fixed moves, vary the first vertex and translate it by the
relative group element to obtain the second vertex. A genuine collision
then persists on a nonempty open set, hence on the evaluation image.
-/

noncomputable section
open Function Set Classical Filter
open scoped Topology
namespace Paper7.Stone

variable {G K X : Type} [TopologicalSpace X]

/-- The pullbacks of a finite partition determine a clopen partition
of the whole space, even if the original space is empty. -/
theorem lift_code {m n : ℕ} (e : K → X) (de : DenseRange e)
    (l : Code G K m n) (fin : (range l).Finite)
    (lift : ∀ i t, ∃ U : Set X, IsClopen U ∧ e ⁻¹' U = {x | l (x,i) = t}) :
    ∃ L : Code G X m n, IsLocallyConstant L ∧ ∀ x i, L (e x,i) = l (x,i) := by
  choose U cl he using lift
  have pull (x : K) i t : e x ∈ U i t ↔ l (x,i) = t := by
    rw [← mem_preimage,he]
    rfl
  have total (x : X) (i : Fin m) : ∃ t, x ∈ U i t := by
    have closed : IsClosed (⋃ t ∈ range l, U i t) := fin.isClosed_biUnion fun t _ => (cl i t).1
    have all : x ∈ ⋃ t ∈ range l, U i t := by
      apply closure_minimal _ closed (de x)
      rintro _ ⟨p,rfl⟩
      exact mem_iUnion₂.mpr ⟨l (p,i),mem_range_self _,(pull p i _).mpr rfl⟩
    obtain ⟨t,_,ht⟩ := mem_iUnion₂.mp all
    exact ⟨t,ht⟩
  have unique (x : X) i a b (ha : x ∈ U i a) (hb : x ∈ U i b) : a = b := by
    obtain ⟨p,hp,hq⟩ := de.exists_mem_open ((cl i a).2.inter (cl i b).2) ⟨x,ha,hb⟩
    exact ((pull p i _).mp hp).symm.trans ((pull p i _).mp hq)
  choose c hc using total
  let L : Code G X m n := fun p => c p.1 p.2
  refine ⟨L,?_,fun x i => ((pull x i _).mp (hc (e x) i)).symm⟩
  apply (IsLocallyConstant.iff_exists_open L).mpr
  rintro ⟨x,i⟩
  refine ⟨U i (c x i) ×ˢ {i},(cl i _).2.prod (isOpen_discrete _),⟨hc x i,rfl⟩,?_⟩
  rintro ⟨y,j⟩ ⟨hy,hj⟩
  obtain rfl : j = i := hj
  exact unique y _ _ _ (hc y _) hy

variable [Group G] [MulAction G K] [MulAction G X] [T2Space X] [ContinuousConstSMul G X]
    {n : ℕ}

/-- Relative packing over a lifted clopen set. No invariance of B is needed. -/
theorem lift_pack (e : K → X) (de : DenseRange e)
    (eq : ∀ (g : G) x, e (g • x) = g • e x) (inj : Function.Injective e)
    (A : Set K) (B : Set X) (cl : IsClopen B) (pre : e ⁻¹' B = A)
    (l : Code G K (n+1) n) (fin : (Set.range l).Finite)
    (lift : ∀ i t, ∃ U : Set X, IsClopen U ∧ e ⁻¹' U = {x | l (x,i) = t})
    (maps : Set.MapsTo (dispatch l) (A ×ˢ Set.univ) (A ×ˢ Set.univ))
    (one : Set.InjOn (dispatch l) (A ×ˢ Set.univ)) (_hn : 1 ≤ n) :
    Pack G B (n+1) n := by
  -- The partition argument in fact allows zero output tags on an empty space.
  obtain ⟨L,hL,agree⟩ := lift_code e de l fin lift
  have mem (x : K) : e x ∈ B ↔ x ∈ A := by rw [← mem_preimage,pre]
  have commute (x : K) (i : Fin (n+1)) :
      dispatch L (e x,i) = Prod.map e id (dispatch l (x,i)) := by
    simp [dispatch,agree,eq]
  have near (x : X) (i : Fin (n+1)) : ∀ᶠ z in 𝓝 x, L (z,i) = L (x,i) :=
    (hL.comp_continuous (continuous_id.prodMk (continuous_const (y := i)))).eventually_eq x
  refine ⟨L,hL,?_,?_⟩
  · rintro ⟨x,i⟩ ⟨hx,_⟩
    refine ⟨?_,mem_univ _⟩
    let g := (L (x,i)).1
    change g • x ∈ B
    by_contra he
    have bad : ∀ᶠ z in 𝓝 x, z ∈ B ∧ L (z,i) = L (x,i) ∧ g • z ∉ B := by
      filter_upwards [cl.2.mem_nhds hx,near x i,(cl.1.isOpen_compl.preimage
        (continuous_const_smul g)).mem_nhds he] with z hz hq h
      exact ⟨hz,hq,h⟩
    obtain ⟨a,ha,hc,h⟩ := de.mem_nhds bad
    have hy : (l (a,i)).1 • a ∈ A := (maps (x := (a,i)) ⟨(mem a).mp ha,mem_univ _⟩).1
    apply h
    rw [show g = (l (a,i)).1 from congrArg Prod.fst (hc.symm.trans (agree _ _)),← eq]
    exact (mem _).mpr hy
  · rintro ⟨x,i⟩ ⟨hx,_⟩ ⟨y,j⟩ ⟨hy,_⟩ same
    let g := (L (y,j)).1⁻¹ * (L (x,i)).1
    have gy : g • x = y := by
      have he : (L (x,i)).1 • x = (L (y,j)).1 • y := congrArg Prod.fst same
      unfold g
      rw [mul_smul,he,inv_smul_smul]
    have tag : (L (x,i)).2 = (L (y,j)).2 := congrArg (Prod.snd (α := X)) same
    by_contra ne
    have ht : Continuous fun z : X => g • z := continuous_const_smul _
    have bad : ∀ᶠ z in 𝓝 x, z ∈ B ∧ g • z ∈ B ∧ (z,i) ≠ (g • z,j) ∧
        dispatch L (z,i) = dispatch L (g • z,j) := by
      have nz : (x,i) ≠ (g • x,j) := by rw [gy]; exact ne
      have h₁ : ∀ᶠ z in 𝓝 x, (z,i) ≠ (g • z,j) :=
        (isOpen_ne_fun (continuous_id.prodMk continuous_const)
          (ht.prodMk continuous_const)).mem_nhds nz
      have h₂ : ∀ᶠ z in 𝓝 x, L (g • z,j) = L (y,j) := by
        rw [← gy]
        exact ht.continuousAt.eventually (near _ _)
      filter_upwards [cl.2.mem_nhds hx,(cl.2.preimage ht).mem_nhds
        (show g • x ∈ B by rw [gy]; exact hy),h₁,near x i,h₂] with z hz hab hn hi hj
      refine ⟨hz,hab,hn,?_⟩
      simp only [dispatch,hi,hj]
      simp only [g,mul_smul,smul_inv_smul,tag]
    obtain ⟨a,ha,hb,hd,he⟩ := de.mem_nhds bad
    rw [← eq] at hb hd he
    rw [commute,commute] at he
    have h := one (x₁ := (a,i)) (x₂ := (g • a,j)) ⟨(mem a).mp ha,mem_univ _⟩
      ⟨(mem _).mp hb,mem_univ _⟩ ((inj.prodMap injective_id) he)
    exact hd (congrArg (Prod.map e id) h)

end Paper7.Stone
