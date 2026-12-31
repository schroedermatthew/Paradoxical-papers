import Paper6.FlowInsertion
import Paper6.MarkLabels
import Paper6.MarkNetwork

/-! # §9.3. The tentative values at a single insertion

The labels on the traversals of one row are the values in the witness
translated to a marked center. Either endpoint can require the value.
The outermost prescription agrees with every nested prescription, so
reading every current mark gives exactly the indicated replacement on
new holes and leaves the old values on retained holes.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Filter Topology Relation Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ E Z : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {M : ℕ → Set Γ} {n i j k : ℕ}
  {G : Network Γ E} {W : ℕ → Γ → E → ℤ} {C a : ℤ}

/-- A traversal meets the translated shape, in either direction. -/
def Touch (G : Network Γ E) (J : ℕ → Shape Γ) (g : Γ) (i : ℕ) (e : E) : Prop :=
  G.src e ∈ hole J g i ∨ G.dst e ∈ hole J g i

theorem touch_rev (g : Γ) (i : ℕ) (e : E) :
    G.Touch J g i (G.rev e) ↔ G.Touch J g i e := by
  rw [Touch,Touch,G.reverse,or_comm]
  rfl

/-- All incident slots, including incoming arrows, are prescribed. -/
def Fits (G : Network Γ E) (J : ℕ → Shape Γ) (M : ℕ → Set Γ)
    (n k : ℕ) (W : ℕ → Γ → E → ℤ) (f : E → ℤ) : Prop :=
  ∀ i, k ≤ i → i < n → ∀ g ∈ M i, ∀ e, G.Touch J g i e → f e = W i g e

/-- (E2) and the witness equations at the marks appearing in this row. -/
structure Patterns (G : Network Γ E) (J : ℕ → Shape Γ) (M : ℕ → Set Γ)
    (n k : ℕ) (W : ℕ → Γ → E → ℤ) (C a : ℤ) : Prop where
  valid : ∀ i, k ≤ i → i < n → ∀ g ∈ M i, G.valid C (W i g)
  div : ∀ i, k ≤ i → i < n → ∀ g ∈ M i, ∀ x ∈ hole J g i, G.divergence (W i g) x = a
  listed : ∀ i j, k ≤ i → j < n → ∀ h ∈ M j, ∀ g, (h⁻¹*g,i) ∈ (J j).inner →
    ∀ e, G.Touch J g i e → W j h e = W i g e

variable (G J M n k W) in
def requirements (e : E) : Set ℤ :=
  {b | ∃ i, k ≤ i ∧ i < n ∧ ∃ g ∈ M i, G.Touch J g i e ∧ W i g e = b}

variable (G J M n k W) in
def tentative (f : E → ℤ) (e : E) : ℤ :=
  Labels.read (f e) (G.requirements J M n k W e)

theorem touch_close (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1)
    {g h : Γ} {e : E} (s : G.Touch J g i e) (t : G.Touch J h j e) :
    ∃ x ∈ hole J g i, ∃ y ∈ hole J h j, D.d x y ≤ 1 := by
  rcases s with s|s <;> rcases t with t|t
  · exact ⟨_,s,_,t,by rw [D.self]; omega⟩
  · exact ⟨_,s,_,t,short e⟩
  · exact ⟨_,s,_,t,(D.symm _ _).trans_le (short e)⟩
  · exact ⟨_,s,_,t,by rw [D.self]; omega⟩

theorem Patterns.unique (p : G.Patterns J M n k W C a) (hr : Geometry D J n)
    (hs : Separated D J M n) (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1) (e : E) :
    (G.requirements J M n k W e).Subsingleton := by
  have eq {i j : ℕ} {g h : Γ} (ki : k ≤ i) (le : i ≤ j) (hj : j < n)
      (mg : g ∈ M i) (mh : h ∈ M j) (s : G.Touch J g i e) (t : G.Touch J h j e) :
      W i g e = W j h e := by
    obtain ⟨x,hx,y,hy,d⟩ := touch_close short s t
    exact compatible_edge hr hs (fun g i => W i g e) (fun g i => W i g e)
      mg mh le hj hx hy d rfl (fun listed => p.listed i j ki hj h mh g listed e s)
  rintro _ ⟨i,ki,hi,g,hg,s,rfl⟩ _ ⟨j,kj,hj,h,hh,t,rfl⟩
  rcases le_total i j with le|le
  · exact eq ki le hj hg hh s t
  exact (eq kj le hi hh hg t s).symm

theorem Patterns.fits (p : G.Patterns J M n k W C a) (hr : Geometry D J n)
    (hs : Separated D J M n) (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1) (f : E → ℤ) :
    G.Fits J M n k W (G.tentative J M n k W f) := by
  intro i ki hi g hg e s
  have mem : W i g e ∈ G.requirements J M n k W e := ⟨i,ki,hi,g,hg,s,rfl⟩
  have ne := Set.nonempty_of_mem mem
  simp only [tentative,Labels.read,dite_eq_left ne]
  exact p.unique hr hs short e ne.choose_spec mem

theorem untouched {e : E} (no : ¬(G.requirements J M n k W e).Nonempty) (f : E → ℤ) :
    G.tentative J M n k W f e = f e := by
  simp [tentative,Labels.read,no]

theorem Patterns.bounded (p : G.Patterns J M n k W C a)
    {f : E → ℤ} (hf : G.valid C f)
    (fit : G.Fits J M n k W (G.tentative J M n k W f)) :
    G.valid C (G.tentative J M n k W f) := by
  intro e
  by_cases he : (G.requirements J M n k W e).Nonempty
  · obtain ⟨_,i,ki,hi,g,hg,s,_⟩ := he
    rw [fit i ki hi g hg e s,fit i ki hi g hg (G.rev e) ((touch_rev g i e).mpr s)]
    exact p.valid i ki hi g hg e
  have hn : ¬ (G.requirements J M n k W (G.rev e)).Nonempty := by
    rintro ⟨_,i,ki,hi,g,hg,s,rfl⟩
    exact he ⟨_,i,ki,hi,g,hg,(touch_rev g i e).mp s,rfl⟩
  rw [untouched he,untouched hn]
  exact hf e

theorem Patterns.inside (p : G.Patterns J M n k W C a)
    {f : E → ℤ} (fit : G.Fits J M n k W f) :
    ∀ x ∈ protectedAt J M k n, G.divergence f x = a := by
  rintro x ⟨i,ki,hi,g,hg,hx⟩
  rw [← p.div i ki hi g hg x hx]
  exact sum_congr rfl fun e he => fit i ki hi g hg e (.inl (by rwa [(G.mem x e).mp he]))


/-- The window needed for protection and either endpoint of a traversal. -/
theorem touch_near (hr : Geometry D J n)
    (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1)
    {g : Γ} {e : E} (hi : i < n) (s : G.Touch J g i e) : D.d g (G.src e) ≤ span J n + 1 := by
  have := span_le J hi
  rcases s with h|h
  · have := hr.rad hi h
    omega
  have := hr.rad hi h
  have := D.triangle g (G.dst e) (G.src e)
  rw [D.symm (G.dst e)] at this
  have := short e
  omega

theorem protected_iff (hr : Geometry D J n) {N : ℕ → Set Γ} (x : Γ)
    (same : ∀ i < n, ∀ g, D.d g x ≤ span J n + 1 → (g ∈ M i ↔ g ∈ N i)) :
    x ∈ protectedAt J M k n ↔ x ∈ protectedAt J N k n := by
  have ht (i) (hi : i < n) (g) (h : x ∈ hole J g i) := same i hi g
    (by have := span_le J hi; have := hr.rad hi h; omega)
  constructor
  · rintro ⟨i,ki,hi,g,hg,h⟩
    exact ⟨i,ki,hi,g,(ht i hi g h).mp hg,h⟩
  rintro ⟨i,ki,hi,g,hg,h⟩
  exact ⟨i,ki,hi,g,(ht i hi g h).mpr hg,h⟩

theorem requirements_eq (hr : Geometry D J n) {N : ℕ → Set Γ}
    (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1)
    {G' : Network Γ E} {e : E} (hs : G'.src e = G.src e) (hd : G'.dst e = G.dst e)
    (same : ∀ i < n, ∀ g, D.d g (G.src e) ≤ span J n + 1 → (g ∈ M i ↔ g ∈ N i)) :
    G'.requirements J M n k W e = G.requirements J N n k W e := by
  have ht (i) (g) : G'.Touch J g i e ↔ G.Touch J g i e := by rw [Touch,hs,hd,Touch]
  ext b
  constructor
  · rintro ⟨i,ki,hi,g,hg,h,rfl⟩
    have s := (ht i g).mp h
    exact ⟨i,ki,hi,g,(same i hi g (touch_near hr short hi s)).mp hg,s,rfl⟩
  rintro ⟨i,ki,hi,g,hg,h,rfl⟩
  exact ⟨i,ki,hi,g,(same i hi g (touch_near hr short hi h)).mpr hg,(ht i g).mpr h,rfl⟩

/-- Away from the changed marks the tentative values are the old ones. -/
theorem unchanged (hr : Geometry D J n)
    (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1)
    {N : ℕ → Set Γ} {f : E → ℤ} (old : G.Fits J M n k W f)
    (fit : G.Fits J N n k W (G.tentative J N n k W f))
    (e : E) (same : ∀ i < n, ∀ g, D.d g (G.src e) ≤ span J n + 1 → (g ∈ M i ↔ g ∈ N i)) :
    G.tentative J N n k W f e = f e := by
  by_cases h : (G.requirements J N n k W e).Nonempty
  · obtain ⟨_,i,ki,hi,g,hg,s,_⟩ := h
    exact (fit i ki hi g hg e s).trans
      (old i ki hi g ((same i hi g (touch_near hr short hi s)).mpr hg) e s).symm
  exact untouched h f

variable [TopologicalSpace Z] {N : Z → ℕ → Set Γ}

theorem marked_near (D : Proper S) (cl : ∀ i g, IsClopen {z | g ∈ N z i})
    (z : Z) (x : Γ) (r n : ℕ) :
    ∀ᶠ t in 𝓝 z, ∀ i < n, ∀ g, D.d g x ≤ r → (g ∈ N t i ↔ g ∈ N z i) := by
  let A : Z → Set (Mark Γ) := fun t => {p | p.1 ∈ N t p.2}
  have ca (p : Mark Γ) : IsClopen {t | p ∈ A t} := cl _ _
  exact (near_eq D ca z x r n).mono fun _ h i hi g d => h (g,i) hi d

theorem protected_local (hr : Geometry D J n) (cl : ∀ i g, IsClopen {z | g ∈ N z i})
    (x : Γ) : IsLocallyConstant fun z => x ∈ protectedAt J (N z) k n := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun z => (marked_near D cl z x (span J n + 1) n).mono
    fun _ h => propext (protected_iff hr x h)

theorem tentative_local (hr : Geometry D J n) (cl : ∀ i g, IsClopen {z | g ∈ N z i})
    {A : Z → Network Γ E} (short : ∀ z e, D.d ((A z).src e) ((A z).dst e) ≤ 1)
    (rev : ∀ z t, (A z).rev = (A t).rev)
    (src : ∀ e, IsLocallyConstant fun z => (A z).src e)
    {f : Z → E → ℤ} (cf : Continuous f) (e : E) :
    IsLocallyConstant fun z => (A z).tentative J (N z) n k W (f z) e := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ev := (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply e).comp cf)
  filter_upwards [marked_near D cl z ((A z).src e) (span J n + 1) n,
    (src e).eventually_eq z,(src ((A z).rev e)).eventually_eq z,ev.eventually_eq z] with t h s d q
  have hd : (A t).dst e = (A z).dst e := by rw [dst,rev t z]; exact d
  rw [tentative,tentative,requirements_eq hr (short z) s hd h]
  exact congrArg (fun b => Labels.read b _) q

/-- (14) also bounds the components for the network with all formal
loop slots. Loops contribute only a repeated point to a walk. -/
theorem small_marks (hr : Geometry D J n) (hs : Separated D J M n)
    (short : ∀ e, D.d (G.src e) (G.dst e) ≤ 1) (k : ℕ) :
    G.small (protectedAt J M k n) (max 1 ((range n).sup fun i => (J i).B.card)) := by
  intro x hx
  obtain ⟨i,ki,g,hg,hx'⟩ := (byOuter hr hs).mp hx
  refine ⟨hole J g i,?_,fun y hy => ?_⟩
  · rw [hole_card]
    exact le_max_of_le_right (le_sup (f := fun i => (J i).B.card) (mem_range.mpr hg.1))
  change ReflTransGen _ _ _ at hy
  induction hy with
  | refl => exact hx'
  | @tail u v _ step ih =>
    obtain ⟨⟨e,he,hd⟩,_,hv⟩ := step
    obtain ⟨j,_,w,hw,hy⟩ := (byOuter hr hs).mp hv
    have d := short e
    rw [he,hd] at d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outer_close hr hs hg hw ih hy (d.trans (by decide)))
    exact hy

end Paper6.Flow.Network
