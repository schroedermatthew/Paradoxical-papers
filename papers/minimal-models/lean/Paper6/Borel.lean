import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Paper5.Absorb

/-! # Equivariant Borel isomorphism over a fixed factor (§7.3)
Keep track of the common coordinate in both branches of the construction. -/

namespace Paper6
open Function Set
variable {Γ A L R : Type} [Group Γ] [MulAction Γ A] [MulAction Γ L]
  [MeasurableSpace A] [MeasurableSpace L] [StandardBorelSpace A] [StandardBorelSpace L]
  [Nonempty L]

/-- The two Borel injections over R suffice, including on exceptional orbits. -/
theorem borel_over (p : A → R) (q : L → R) (u : A → L) (w : L → A)
    (mu : Measurable u) (mw : Measurable w) (iu : Injective u) (iw : Injective w)
    (eu : ∀ (g : Γ) x, u (g • x) = g • u x)
    (ew : ∀ (g : Γ) x, w (g • x) = g • w x)
    (pu : ∀ x, q (u x) = p x) (pw : ∀ x, p (w x) = q x) :
    ∃ e : A ≃ᵐ L, (∀ (g : Γ) x, e (g • x) = g • e x) ∧ ∀ x, q (e x) = p x := by
  classical
  let U : ℕ → Set A := Nat.rec (motive := fun _ => Set A) (range w)ᶜ (fun _ s => w '' (u '' s))
  let D := ⋃ n, U n
  have md : MeasurableSet D := by
    apply MeasurableSet.iUnion
    intro n
    induction n with
    | zero => exact (mw.measurableEmbedding iw).measurableSet_range.compl
    | succ n ih =>
      exact (mw.measurableEmbedding iw).measurableSet_image'
        ((mu.measurableEmbedding iu).measurableSet_image' ih)
  have inv (g : Γ) (x) (hx : x ∈ D) : g • x ∈ D := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n,?_⟩
    clear hx
    induction n generalizing x with
    | zero =>
      rintro ⟨y,hy⟩
      exact hn ⟨g⁻¹ • y,by rw [ew,hy,inv_smul_smul]⟩
    | succ n ih =>
      obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hn
      exact ⟨_,⟨g • z,ih z hz,rfl⟩,by rw [eu,ew]⟩
  have split (y : L) : w y ∈ D ↔ y ∈ u '' D := by
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      cases n with
      | zero => exact (hn ⟨y,rfl⟩).elim
      | succ n =>
        obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := hn
        exact ⟨x, mem_iUnion.mpr ⟨n,hx⟩, iw e⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n+1, _, ⟨x,hn,rfl⟩,rfl⟩
  let emb := mw.measurableEmbedding iw
  let f := D.piecewise u emb.invFun
  have mf : Measurable f := Measurable.piecewise md mu emb.measurable_invFun
  have onD (x) (hx : x ∈ D) : f x = u x := piecewise_eq_of_mem _ _ _ hx
  have off (x) (hx : x ∉ D) : w (f x) = x := by
    have mem : x ∈ range w := by
      by_contra h
      exact hx (mem_iUnion.mpr ⟨0,h⟩)
    obtain ⟨y,rfl⟩ := mem
    rw [show f (w y) = emb.invFun (w y) from piecewise_eq_of_notMem _ _ _ hx,
      emb.leftInverse_invFun]
  have test (x) : x ∈ D ↔ f x ∈ u '' D := by
    by_cases h : x ∈ D
    · exact iff_of_true h ⟨x,h,(onD _ h).symm⟩
    · rw [← split,off x h]
  have bij : Bijective f := by
    constructor
    · intro x y e
      have iff' : x ∈ D ↔ y ∈ D := by rw [test x,test y,e]
      by_cases h : x ∈ D
      · rw [onD _ h,onD _ (iff'.mp h)] at e
        exact iu e
      · exact (off _ h).symm.trans ((congrArg w e).trans (off _ (mt iff'.mpr h)))
    · intro y
      by_cases h : w y ∈ D
      · obtain ⟨x,hx,rfl⟩ := (split y).mp h
        exact ⟨x,onD _ hx⟩
      · exact ⟨w y,iw (off _ h)⟩
  let e := Equiv.ofBijective f bij
  have mi : Measurable e.symm := by
    intro s hs
    have ee : e.symm ⁻¹' s = f '' s := by
      ext y
      exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩,by
        rintro ⟨x,hx,rfl⟩
        change e.symm (e x) ∈ s
        rwa [e.symm_apply_apply]⟩
    rw [ee]
    exact (mf.measurableEmbedding bij.1).measurableSet_image' hs
  refine ⟨⟨e,mf,mi⟩,?_,?_⟩
  · change ∀ (g : Γ) x, f (g • x) = g • f x
    intro g x
    by_cases h : x ∈ D
    · rw [onD _ (inv g x h),onD _ h,eu]
    · have h' : g • x ∉ D := fun hx => h (by simpa using inv g⁻¹ _ hx)
      apply iw
      rw [off _ h',ew,off _ h]
  · change ∀ x, q (f x) = p x
    intro x
    by_cases h : x ∈ D
    · rw [onD _ h,pu]
    · rw [← pw,off _ h]

end Paper6
