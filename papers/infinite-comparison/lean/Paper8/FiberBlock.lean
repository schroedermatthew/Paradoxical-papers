import Paper8.FiberModels

/-! §8.5. A block of three-power many shifts supplies a clopen packing.
A projected destination determines its copy. A second index remembers
the return move until clopen comparison removes this multiplicity. -/

open Set
namespace Paper8.Fiber
variable {H Z L D : Type} [Group H] [MetricSpace Z] [CompactSpace Z]
    [ZeroDimensionalSpace Z] [MulAction H Z] [ContinuousConstSMul H Z]

theorem pack_block {k : ℕ} (B : L → Set Z) (ho : ∀ j, IsOpen (B j))
    (color : D ↪ Fin (2^k)) (label : Fin (3^k) → D → L) (g : Fin (3^k) → D → H)
    (cover : ∀ i x, ∃ d, g i d • x ∈ B (label i d))
    (sep : ∀ i j d e, label i d = label j e → i = j) :
    Pack H B (3^k) (2^k) := by
  let A (i : Fin (3^k)) (d : D) := (fun z => g i d • z) ⁻¹' B (label i d)
  choose n W d hw cov dis sub using fun i =>
    clopen_refinement (A i) (fun _ => (ho _).preimage (continuous_const_smul _)) (cover i)
  let J := (Σ i, Fin (n i))
  refine ⟨J,inferInstance,fun p => W p.1 p.2,Sigma.fst,fun p => g p.1 (d p.1 p.2),
    fun p => label p.1 (d p.1 p.2),fun p => color (d p.1 p.2),
    fun p => hw _ _,?_,?_,fun p _ hz => sub _ _ hz,?_⟩
  · intro i z
    obtain ⟨a,ha⟩ := cov i z
    exact ⟨⟨i,a⟩,rfl,ha⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ z he hx hy
    change i = j at he
    subst j
    exact congrArg (Sigma.mk i) (dis i a b z hx hy)
  · rintro ⟨i,a⟩ ⟨j,b⟩ x y hl hc hx hy he
    have h := sep _ _ _ _ hl
    change i = j at h
    subst j
    have hd : d i a = d i b := color.injective hc
    change g i (d i a) • x = g i (d i b) • y at he
    rw [hd] at he
    have ex := smul_left_cancel _ he
    subst y
    exact congrArg (Sigma.mk i) (dis i a b x hx hy)


variable {G X Y P : Type} [Group G] [MulAction G X]
    [MetricSpace P] [MulAction H P]

/-- The map e is usually the inclusion of the fiber in X. A source
point needs to have a singleton fiber only in this one model. -/
def Block (G : Type) [Group G] [MulAction G X] (e : P → X) (ρ : X → Y)
    (S : Set P) (V : Set X) (R : Set Y) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (U : J → Set P) (f : J → G),
    (∀ j, IsOpen (U j)) ∧ (∀ x ∈ S, ∃ j, x ∈ U j) ∧
    (∀ j x, x ∈ U j → f j • e x ∈ V ∧ ρ (f j • e x) ∈ R) ∧
    ∀ i j x y, x ∈ U i → y ∈ U j → f i • e x = f j • e y → i = j

theorem descend_pack (M : Model H P) (e : P → X) (hei : Function.Injective e)
    (φ : H →* G) (he : ∀ h p, e (h • p) = φ h • e p)
    {ρ : X → Y} {V : Set X} {R : Set Y} (r : L → G) (w : L → Y)
    (hin : ∀ i, w i ∈ R) (hi : Function.Injective w)
    (target : ∀ i p, ρ (r i • e p) = w i)
    (pack : Pack H (fun j => (fun z => r j • e (M.proj z)) ⁻¹' V) 1 1) :
    Block G e ρ {x | M.single x} V R := by
  obtain ⟨J,fj,U,a,h,b,c,op,cov,_,into,sep⟩ := pack
  let g (j : J) := r (b j) * φ (h j)
  have eq (j : J) (x : P) : g j • e x = r (b j) • e (h j • x) := by
    simp only [g,mul_smul,he]
  refine ⟨J,fj,fun j => descend M.proj (U j),g,fun j =>
    open_descend M.continuous (op j).2,?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz⟩ := M.onto x
    obtain ⟨j,_,hj⟩ := cov 0 z
    exact ⟨j,descends hj hz hx⟩
  · intro j x hx
    obtain ⟨z,hz⟩ := M.onto x
    have hh : r (b j) • e (M.proj (h j • z)) ∈ V := into j z (whole hx hz)
    rw [M.equiv,hz] at hh
    rw [eq,target]
    exact ⟨hh,hin _⟩
  · intro i j x y hx hy hxy
    rw [eq,eq] at hxy
    have lab : b i = b j := hi (by rw [← target _ (h i • x),← target _ (h j • y),hxy])
    rw [lab] at hxy
    have e₁ := hei (smul_left_cancel _ hxy)
    obtain ⟨z,hz⟩ := M.onto (h i • x)
    exact sep i j _ _ lab (Subsingleton.elim _ _) (M.move_whole _ hx hz)
      (M.move_whole _ hy (hz.trans e₁)) (by rw [smul_inv_smul,smul_inv_smul])

end Paper8.Fiber
