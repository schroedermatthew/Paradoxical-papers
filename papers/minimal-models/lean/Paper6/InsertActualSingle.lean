import Paper6.InsertActualWitness

/-! # §9.3. Uniform bounds on the compact admissible domain

Extend the insertion by the original map off the clopen test. Only
its restriction to the test can be used at a chosen center. The
support radius is chosen before bounding the paths for finite pairs.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv)) [ContinuousConstSMul Γ B] (C : ℕ → ℕ)
  {k h n : ℕ} {big : 6 < m-ℓ}
  {room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h}
  {J : ℕ → Shape Γ} {Y : ℕ → Set B}
  {ws : ℕ → (A.rulesI hs H inc stay C).space} {t : ℕ → Test Γ B}
  [TopologicalSpace Z]

local notation "G" => A.network S hs H inc stay
local notation "W" => A.copyI hs H inc stay C
local notation "R" => A.setupI hs H inc stay D C big room

private theorem extend_off {L : Type} [TopologicalSpace L] {V : Set Z}
    (hV : IsClopen V) (f : C(Z,L)) (u : V → L) (cu : Continuous u) :
    ∃ v : C(Z,L), (∀ z : V, v z.val = u z) ∧ ∀ z ∉ V, v z = f z := by
  let v (z : Z) := if h : z ∈ V then u ⟨z,h⟩ else f z
  have eq (z : V) : v z.val = u z := by simp [v,z.property]
  have off (z : Z) (h : z ∉ V) : v z = f z := by simp [v,h]
  refine ⟨⟨v,continuous_iff_continuousAt.mpr fun z => ?_⟩,eq,off⟩
  by_cases h : z ∈ V
  · have hv : Continuous (fun z : V => v z.val) := (funext eq).symm ▸ cu
    exact (continuousOn_iff_continuous_domRestrict.mpr hv).continuousAt (hV.isOpen.mem_nhds h)
  exact f.continuous.continuousAt.congr
    (Filter.eventuallyEq_of_mem (hV.isClosed.isOpen_compl.mem_nhds h) fun y hy => (off y hy).symm)

/-- Single-insertion data common to every divisor using this row.
The free-path bound is available after any enlargement of the support
radius and the original path bound. -/
theorem singleI [Countable Γ] [CompactSpace Z]
    (hist : (R).History J Y ws t (n+1)) (one : Ambient S)
    (gen : H = Subgroup.closure (S : Set Γ))
    (hl : 1 < ((m-ℓ : ℕ) : ℝ) - 2*h) (cap : k+1 ≤ C k)
    (base : C(Z,B)) {N M : B → ℕ → Set Γ} {F : Finset Γ} {p : ℕ}
    (prev : ∀ b, Separated D J (M b) n) (empty : ∀ b, M b n = ∅)
    (adm : ∀ b ∈ Y n, ∀ i < n+1, N b i ⊆ Paper6.sites Γ Y b i)
    (hs' : ∀ b ∈ Y n, Separated D J (N b) (n+1))
    (cl : ∀ i g, IsClopen {b | g ∈ N b i})
    (same : ∀ b ∈ Y n, ∀ i < n+1, ∀ g ∉ F, g ∈ M b i ↔ g ∈ N b i)
    (f : C(Z,Traversal Γ S m → ℤ))
    (old : ∀ z, (G (base z)).Solution J (M (base z)) n k (W ws k) (C k) ((k:ℤ)+1) (f z))
    (paths : ∀ z, (G (base z)).short (C k) (protectedAt J (M (base z)) k n) (f z)
      (max 1 ((range n).sup fun i => (J i).B.card)) p) :
    let Q := fun z => protectedAt J (N (base z)) k (n+1)
    ∃ (u : C(Z,Traversal Γ S m → ℤ)) (r : ℕ),
      (∀ z, base z ∈ Y n → (G (base z)).Solution J (N (base z)) (n+1)
        k (W ws k) (C k) ((k:ℤ)+1) (u z)) ∧
      (∀ z, base z ∈ Y n → ∀ x, r < D.d x 1 → (G (base z)).agree
        (protectedAt J (M (base z)) k n) (Q z) (f z) (u z) x) ∧
      ∀ ρ p' d : ℕ, ∃ l, ∀ z, base z ∈ Y n → ∀ x ∉ Q z,
        D.d x 1 ≤ ρ + p' + (d+1) → ∀ y ∉ Q z, Reach (G (base z)).adj (d+1) x y →
          Reach ((G (base z)).free (C k) (Q z) (u z)) l x y := by
  let V := base ⁻¹' Y n
  have hv : IsClopen V := (hist.data.clopen n (Nat.lt_succ_self _)).preimage base.continuous
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp hv.isClosed.isCompact
  let b : C(V,B) := ⟨fun z => base z.val,base.continuous.comp continuous_subtypeVal⟩
  let f' : C(V,Traversal Γ S m → ℤ) := ⟨fun z => f z.val,f.continuous.comp continuous_subtypeVal⟩
  obtain ⟨u,cu,ok,⟨K,_,away⟩,near⟩ := A.repairI hs H inc stay D C hist one gen hl cap b
    (M := fun z => M (b z)) (N := fun z => N (b z)) (fun z => prev _) (fun z => empty _)
    (fun z => adm _ z.property) (fun z => hs' _ z.property) (fun i g => (cl i g).preimage b.continuous)
    (fun z => same _ z.property) f' (fun z => old z.val) (fun z => paths z.val)
  obtain ⟨v,eq,_⟩ := extend_off hv f u cu
  have inside (z : Z) (h : base z ∈ Y n) : v z = u ⟨z,h⟩ := eq ⟨z,h⟩
  refine ⟨v,K.sup (fun x => D.d x 1),?_,?_,?_⟩
  · intro z hz
    rw [inside z hz]
    exact ok ⟨z,hz⟩
  · intro z hz x hx
    rw [inside z hz]
    exact away ⟨z,hz⟩ x (fun mem => hx.not_ge (le_sup (f := fun a => D.d a 1) mem))
  intro ρ p' d
  let L := ρ+p'+(d+1)
  obtain ⟨l,hl⟩ := near ((D.finite 1 L).toFinset ×ˢ (D.finite 1 (L+(d+1))).toFinset)
  refine ⟨l,?_⟩
  intro z hz x hx dx y hy path
  have dx' : D.d 1 x ≤ L := (D.symm _ _).trans_le dx
  have dy := (D.triangle 1 x y).trans (Nat.add_le_add dx'
    ((A.distance S hs H inc stay (base z) D).distance path))
  rw [inside z hz]
  exact hl ⟨z,hz⟩ (x,y) (mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr dx',
    (Set.Finite.mem_toFinset _).mpr dy⟩) hx ⟨((G (base z)).reach_component path).symm,hy⟩

end Paper6.Flow.Graph
