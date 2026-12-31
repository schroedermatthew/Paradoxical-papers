import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Paper7.Amplification

/-! # Paper 7, §2.1. Borel Schröder–Bernstein with finitely many moves -/

open Function Set Classical
namespace Paper7

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- A* is the union of the successive forward images of the omissions of g. -/
theorem spare {f : A → B} {g : B → A} (hf : MeasurableEmbedding f)
    (hg : MeasurableEmbedding g) :
    ∃ s : Set A, MeasurableSet s ∧ sᶜ ⊆ range g ∧ ∀ y, g y ∈ s ↔ y ∈ f '' s := by
  let u := fun n : ℕ => (g ∘ f)^[n] '' (range g)ᶜ
  let s := ⋃ n, u n
  have step (n : ℕ) : u (n+1) = g '' (f '' u n) := by
    simp only [u, iterate_succ', image_comp]
  have h0 : u 0 = (range g)ᶜ := image_id _
  have hm : ∀ n, MeasurableSet (u n) := by
    intro n
    induction n with
    | zero => rw [h0]; exact hg.measurableSet_range.compl
    | succ n ih => rw [step]; exact hg.measurableSet_image' (hf.measurableSet_image' ih)
  refine ⟨s, MeasurableSet.iUnion hm, ?_, ?_⟩
  · intro x hx
    by_contra h
    exact hx (mem_iUnion.mpr ⟨0, h0.symm ▸ (show x ∈ (range g)ᶜ from h)⟩)
  · intro y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      cases n with
      | zero => rw [h0] at hn; exact (hn (mem_range_self _)).elim
      | succ n =>
        rw [step] at hn
        obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := hn
        exact ⟨x, mem_iUnion.mpr ⟨n,hx⟩, hg.injective e⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n+1, by rw [step]; exact mem_image_of_mem g (mem_image_of_mem f hn)⟩

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {i j : ℕ}

theorem measurable_dispatch (hg : ∀ g : G, Measurable (fun x : X => g • x))
    {l : Code G X i j} (hf : (range l).Finite) (hm : ∀ t, MeasurableSet {p | l p = t}) :
    Measurable (dispatch l) := by
  intro s hs
  have he : dispatch l ⁻¹' s = ⋃ t ∈ range l,
      {p | l p = t} ∩ (fun p : X × Fin i => (t.1 • p.1,t.2)) ⁻¹' s := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨l p,mem_range_self _,rfl,h⟩, by rintro ⟨t,_,ht,h⟩; simp [dispatch,ht,h]⟩
  rw [he]
  exact MeasurableSet.biUnion hf.countable fun t _ =>
    (hm t).inter (((hg t.1).comp measurable_fst).prodMk measurable_const hs)

def BorelEquiv (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] (i j : ℕ) : Prop :=
  ∃ l : Code G X i j, (range l).Finite ∧ (∀ t, MeasurableSet {p | l p = t}) ∧
    Bijective (dispatch l)

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem bijective_splice {f : A → B} {g : B → A} (hi : Injective f) (hg : Injective g)
    (s : Set A) (h : ∀ y, g y ∈ s ↔ y ∈ f '' s) (w : A → B)
    (onS : ∀ x ∈ s, w x = f x) (offS : ∀ x ∉ s, g (w x) = x) : Bijective w := by
  have ho x (hx : x ∉ s) : w x ∉ f '' s := fun e => hx ((offS x hx) ▸ (h _).mpr e)
  constructor
  · intro x y he
    by_cases hx : x ∈ s
    · rw [onS x hx] at he
      by_cases hy : y ∈ s
      · exact hi (he.trans (onS y hy))
      exact (ho y hy ⟨x,hx,he⟩).elim
    · by_cases hy : y ∈ s
      · exact (ho x hx ⟨y,hy,(onS y hy).symm.trans he.symm⟩).elim
      exact (offS x hx).symm.trans ((congrArg g he).trans (offS y hy))
  · intro y
    by_cases hy : g y ∈ s
    · obtain ⟨x,hx,e⟩ := (h y).mp hy
      exact ⟨x,(onS x hx).trans e⟩
    exact ⟨g y,hg (offS (g y) hy)⟩

omit [MulAction G X] in
/-- The inverse label on the image of v restores its input tag. -/
theorem reverse_pieces {v : Code G X j i}
    (hf : (range v).Finite) (hm : ∀ t, MeasurableSet {p | v p = t}) :
    let d := fun q : X × Fin j => ((v q).1⁻¹,q.2)
    (range d).Finite ∧ ∀ t, MeasurableSet {q | d q = t} := by
  let d := fun q : X × Fin j => ((v q).1⁻¹,q.2)
  constructor
  · apply (((hf.image fun p => p.1⁻¹).prod (finite_univ (α := Fin j)))).subset
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨_,mem_range_self _,rfl⟩,mem_univ _⟩
  · rintro ⟨g,a⟩
    have he : {q | d q = (g,a)} =
        (⋃ i, {q | v q = (g⁻¹,i)}) ∩ {q : X × Fin j | q.2 = a} := by
      ext q
      simp [d, Prod.ext_iff, inv_eq_iff_eq_inv]
    change MeasurableSet {q | d q = (g,a)}
    rw [he]
    exact (MeasurableSet.iUnion fun i => hm _).inter
      (measurable_snd (measurableSet_singleton a))

/-- The only moves used are moves of the first packing and inverses of
moves of the second. -/
theorem schroeder_bernstein [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (u : Packs G X i j) (v : Packs G X j i) : BorelEquiv G X i j := by
  obtain ⟨l,lf,lm,li⟩ := u
  obtain ⟨r,rf,rm,ri⟩ := v
  cases isEmpty_or_nonempty (X × Fin j) with
  | inl _ => exact ⟨l,lf,lm,li,fun y => isEmptyElim y⟩
  | inr hne =>
    have hl := (measurable_dispatch hg lf lm).measurableEmbedding li
    have hr := (measurable_dispatch hg rf rm).measurableEmbedding ri
    obtain ⟨s,hs,hc,h⟩ := spare hl hr
    let b := hr.invFun
    let d := fun q : X × Fin j => ((r q).1⁻¹,q.2)
    let m : Code G X i j := fun x => if x ∈ s then l x else d (b x)
    obtain ⟨df,dm⟩ := reverse_pieces rf rm
    refine ⟨m,(lf.union df).subset ?_,?_,bijective_splice li ri s h _ ?_ ?_⟩
    · rintro _ ⟨x,rfl⟩
      by_cases hx : x ∈ s
      · exact Or.inl ⟨x, (ite_eq_left hx).symm⟩
      · exact Or.inr ⟨b x, (ite_eq_right hx).symm⟩
    · intro t
      have he : {x | m x = t} = (s ∩ {x | l x = t}) ∪ (sᶜ ∩ b ⁻¹' {q | d q = t}) := by
        ext x
        by_cases hx : x ∈ s <;> simp [m,hx]
      rw [he]
      exact (hs.inter (lm t)).union (hs.compl.inter ((dm t).preimage hr.measurable_invFun))
    · intro x hx
      simp [dispatch,m,hx]
    · intro x hx
      obtain ⟨q,rfl⟩ := hc hx
      have he : b (dispatch r q) = q := hr.leftInverse_invFun q
      have e : m (dispatch r q) = d q := by simp [m,hx,he]
      have hh : dispatch m (dispatch r q) = q := by
        rw [dispatch,e]
        exact Prod.ext (inv_smul_smul _ _) rfl
      rw [hh]

theorem spare_copy [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : Packs G X i j) (hij : j < i) : BorelEquiv G X j (j+1) := by
  apply schroeder_bernstein hg _ (h.restrict hij)
  let l : Code G X j (j+1) := fun p => (1,p.2.succ)
  have hfin : (range l).Finite :=
    (finite_singleton (1 : G) |>.prod finite_univ).subset (by
      rintro _ ⟨p,rfl⟩
      exact ⟨rfl,mem_univ _⟩)
  refine ⟨l,hfin,?_,?_⟩
  · exact fun t => measurable_snd (Set.toFinite
      {i : Fin j | ((1 : G),i.succ) = t}).measurableSet
  · rintro ⟨x,a⟩ ⟨y,b⟩ he
    simpa [l,dispatch] using he

end Paper7
