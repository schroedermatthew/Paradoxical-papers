import Paper11.Parts
import Paper11.SliceLinks

/-!
# Paper 11: Lemma 16 (Section 10.3)

Near every choice of the arms there is a choice for which the links connect all cells of a fine partition of the new coordinate. We take a basic neighborhood that prescribes the images
of small clopen sets. By formula (7) the pairs of cells that these prescriptions join connect all cells. For each such pair we reserve small rectangles over the whole cells, two at each
end, and prescribe thin rectangles in them.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges Word

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

theorem rho_cyl_pos {m : ℕ} (w : Word m) : 0 < X.N.ρ (cyl w) := X.N.fills.pos _ (subset_univ _) (isClopen_cyl w) (cyl_nonempty w)

/-- A rectangle over a cell has a part of small mass that is a rectangle over the whole cell. -/
theorem exists_thin {E : Set (Fin (X.S.L + 1) × X.S.B.P)} (hE : IsClopen E) (hne : E.Nonempty) {m : ℕ} (w : Word m) {ε : X.K} (hε : 0 < ε) (r : X.K) :
    ∃ E' ⊆ E, IsClopen E' ∧ E'.Nonempty ∧ (X.cellVal r (E' ×ˢ cyl w)).1 < ε := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨E', h1, h2, h3, h4⟩ := X.S.fillsOn_kkPair.exists_small (subset_univ E) hE hx (div_pos hε (X.rho_cyl_pos w))
  refine ⟨E', h1, h2, ⟨x, h3⟩, ?_⟩
  rw [X.cellVal_fst r h2]
  exact (lt_div_iff₀ (X.rho_cyl_pos w)).1 h4

theorem cs_nonempty {U : Set X.Cell} (hU : U ⊆ X.arm false 0) (hne : U.Nonempty) : (X.cs false U).Nonempty := by
  obtain ⟨c, hc⟩ := hne
  exact ⟨X.ce false ⟨c, hU hc⟩, ⟨c, hU hc⟩, hc, rfl⟩

/-- **One reserved pair.** Rectangles over whole cells on the two sides contain parts with equal values, and one of the two parts, as we choose, is a rectangle over the whole cell. -/
theorem exists_reserved (r : X.K) (b : Bool) {m : ℕ} (w w' : Word m) {E E' : Set (Fin (X.S.L + 1) × X.S.B.P)} (hE : IsClopen E) (hE' : IsClopen E')
    (hne : E.Nonempty) (hne' : E'.Nonempty) (hEs : E ×ˢ cyl w ⊆ X.arm false 0) :
    ∃ S ⊆ X.cs false (E ×ˢ cyl w), ∃ T ⊆ X.la false '' (E' ×ˢ cyl w'), IsClopen S ∧ IsClopen T ∧ X.val r S = X.val 0 T ∧
      (b = false → ∃ x, X.cs false ({x} ×ˢ cyl w) ⊆ S ∧ x ∈ E) ∧ (b = true → ∃ x, X.la false '' ({x} ×ˢ cyl w') ⊆ T) := by
  have hcE := hE.prod (isClopen_cyl w)
  have hcE' := hE'.prod (isClopen_cyl w')
  have hS : IsClopen (X.cs false (E ×ˢ cyl w)) := X.isClopen_cs false hcE
  have hT : IsClopen (X.la false '' (E' ×ˢ cyl w')) := (X.emb_la false).isClopen_image hcE'
  have hSpos : 0 < (X.val r (X.cs false (E ×ˢ cyl w))).1 := (X.fillsOn_val r).pos _ (subset_univ _) hS (X.cs_nonempty hEs (hne.prod (cyl_nonempty w)))
  have hTpos : 0 < (X.val 0 (X.la false '' (E' ×ˢ cyl w'))).1 := (X.fillsOn_val 0).pos _ (subset_univ _) hT ((hne'.prod (cyl_nonempty w')).image _)
  cases b
  · obtain ⟨E₁, h1, h2, h3, h4⟩ := X.exists_thin hE hne w hTpos r
    have h5 : E₁ ×ˢ cyl w ⊆ E ×ˢ cyl w := prod_mono h1 Subset.rfl
    have hc := h2.prod (isClopen_cyl w)
    have h6 : (X.val r (X.cs false (E₁ ×ˢ cyl w))).1 = (X.cellVal r (E₁ ×ˢ cyl w)).1 := by rw [val_cs, inter_eq_right.2 (h5.trans hEs)]; rfl
    have h7 : 0 < (X.val r (X.cs false (E₁ ×ˢ cyl w))).1 := (X.fillsOn_val r).pos _ (subset_univ _) (X.isClopen_cs false hc) (X.cs_nonempty (h5.trans hEs) (h3.prod (cyl_nonempty w)))
    obtain ⟨T, hT', hTc, hTv⟩ := (X.fillsOn_val 0).fill _ (subset_univ _) hT _ h7 (by rw [h6]; exact h4) (X.val r (X.cs false (E₁ ×ˢ cyl w))).2
    obtain ⟨x, hx⟩ := h3
    exact ⟨_, X.cs_mono false h5, T, hT', X.isClopen_cs false hc, hTc, hTv.symm, fun _ => ⟨x, X.cs_mono false (prod_mono (singleton_subset_iff.2 hx) Subset.rfl), h1 hx⟩, fun h => Bool.noConfusion h⟩
  · obtain ⟨E₁, h1, h2, h3, h4⟩ := X.exists_thin hE' hne' w' hSpos 0
    have h5 : E₁ ×ˢ cyl w' ⊆ E' ×ˢ cyl w' := prod_mono h1 Subset.rfl
    have hc := h2.prod (isClopen_cyl w')
    have hTc : IsClopen (X.la false '' (E₁ ×ˢ cyl w')) := (X.emb_la false).isClopen_image hc
    have h6 : (X.val 0 (X.la false '' (E₁ ×ˢ cyl w'))).1 = (X.cellVal 0 (E₁ ×ˢ cyl w')).1 := by rw [X.val_la 0 false hc]
    have h7 : 0 < (X.val 0 (X.la false '' (E₁ ×ˢ cyl w'))).1 := (X.fillsOn_val 0).pos _ (subset_univ _) hTc ((h3.prod (cyl_nonempty w')).image _)
    obtain ⟨S, hS', hSc, hSv⟩ := (X.fillsOn_val r).fill _ (subset_univ _) hS _ h7 (by rw [h6]; exact h4) (X.val 0 (X.la false '' (E₁ ×ˢ cyl w'))).2
    obtain ⟨x, hx⟩ := h3
    exact ⟨S, hS', _, image_mono h5, hSc, hTc, hSv, fun h => Bool.noConfusion h, fun _ => ⟨x, image_mono (prod_mono (singleton_subset_iff.2 hx) Subset.rfl)⟩⟩

/-- The pairs of cells that a prescription joins. -/
def Joined {ι : Type*} {m : ℕ} (U W : ι → Set X.Cell) (w w' : Word m) : Prop :=
  ∃ i, (∃ x, {x} ×ˢ cyl w ⊆ U i) ∧ ∃ x, {x} ×ˢ cyl w' ⊆ W i

theorem subset_of_resolves {m : ℕ} {U : Set X.Cell} (h : ∀ x, Resolves m {ω | (x, ω) ∈ U}) {c : X.Cell} (hc : c ∈ U) : {c.1} ×ˢ cyl (pre m c.2) ⊆ U := by
  rintro ⟨x, ω⟩ ⟨hx, hω⟩
  obtain rfl : x = c.1 := hx
  exact (h c.1 c.2 ω (Eq.symm hω)).1 hc

/-- **The joined pairs connect all cells.** Otherwise a proper union of slices is closed under the arm. -/
theorem joined_connected {σ : X.V → X.V} (hsw : IsSwap (X.src X.farArm) (X.tgt X.farArm) σ) (hσ : Carries (X.val (X.shift false X.farIdx)) (X.val 0) (X.src X.farArm) σ)
    {ι : Type*} {P : ι → Set X.V} (hPU : ⋃ i, P i = X.src X.farArm) {m : ℕ}
    (hU : ∀ i x, Resolves m {ω | (x, ω) ∈ Subtype.val '' (X.ce false ⁻¹' P i)}) (hW : ∀ i x, Resolves m {ω | (x, ω) ∈ X.la false ⁻¹' (σ ⁻¹' P i)}) (w₀ w : Word m) :
    Relation.EqvGen (X.Joined (fun i => Subtype.val '' (X.ce false ⁻¹' P i)) fun i => X.la false ⁻¹' (σ ⁻¹' P i)) w₀ w := by
  let R : Word m → Word m → Prop := X.Joined (fun i => Subtype.val '' (X.ce false ⁻¹' P i)) fun i => X.la false ⁻¹' (σ ⁻¹' P i)
  let C : Set Cube := {ω | Relation.EqvGen R w₀ (pre m ω)}
  have hC : IsClopen C := ⟨isOpen_compl_iff.1 (isLocallyConstant_pre m {w | Relation.EqvGen R w₀ w}ᶜ), isLocallyConstant_pre m {w | Relation.EqvGen R w₀ w}⟩
  obtain ⟨ω₀, hω₀⟩ := exists_pre w₀
  have hne : C.Nonempty := ⟨ω₀, by change Relation.EqvGen R w₀ (pre m ω₀); rw [hω₀]; exact .refl _⟩
  -- a center and its end lie over joined cells
  have hj : ∀ (c : X.Ctr false) (x : X.Cell), σ (X.ce false c) = X.la false x → (c.1.2 ∈ C ↔ x.2 ∈ C) := fun c x h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (show X.ce false c ∈ ⋃ i, P i by rw [hPU]; exact ⟨c, rfl⟩)
    have h1 : c.1 ∈ Subtype.val '' (X.ce false ⁻¹' P i) := ⟨c, hi, rfl⟩
    have h2 : x ∈ X.la false ⁻¹' (σ ⁻¹' P i) := by
      change σ (X.la false x) ∈ P i
      rw [← h, hsw.invol]; exact hi
    have h3 : R (pre m c.1.2) (pre m x.2) := ⟨i, ⟨c.1.1, X.subset_of_resolves (hU i) h1⟩, x.1, X.subset_of_resolves (hW i) h2⟩
    exact ⟨fun h4 => .trans _ _ _ h4 (.rel _ _ h3), fun h4 => .trans _ _ _ h4 (.symm _ _ (.rel _ _ h3))⟩
  have hall : C = univ := by
    by_contra hprop
    refine X.no_closed_class hσ hC hne hprop ?_
    ext v
    constructor
    · rintro ⟨c, hc, h⟩
      have h1 : v = σ (X.ce false c) := by rw [h, hsw.invol]
      obtain ⟨x, hx, h2⟩ := hsw.left _ (⟨c, rfl⟩ : X.ce false c ∈ X.src X.farArm)
      exact ⟨x, ⟨hx, mem_univ _, (hj c x h2.symm).1 hc.2⟩, h2.trans h1.symm⟩
    · rintro ⟨x, ⟨hx, -, hxC⟩, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : X.Ctr false, X.ce false c = σ (X.la false x) := hsw.right _ (⟨x, hx, rfl⟩ : X.la false x ∈ X.tgt X.farArm)
      have h1 : σ (X.ce false c) = X.la false x := by rw [hc, hsw.invol]
      exact ⟨c, ⟨mem_univ _, (hj c x h1).2 hxC⟩, hc⟩
  obtain ⟨ω, hω⟩ := exists_pre w
  have h1 : ω ∈ C := hall ▸ mem_univ ω
  have h2 : Relation.EqvGen R w₀ (pre m ω) := h1
  rwa [hω] at h2

/-- **The refinement.** Near every map of the arm there is a map whose links connect all cells of some level above a given one. -/
theorem exists_connected (τ : X.ArmSpace X.farArm) {N : Set (X.ArmSpace X.farArm)} (hN : N ∈ nhds τ) (m₀ : ℕ) :
    ∃ σ ∈ N, ∃ m, m₀ ≤ m ∧ X.Connects σ.1 m := by
  classical
  obtain ⟨sm, hmono, hloc, hsm⟩ := exists_small_cells τ hN
  obtain ⟨k, P, hP, -, hPd, hPU, hPs⟩ := exists_clopen_partition (X.isClopen_src X.farArm) hmono fun x _ => hloc x
  have hsw := τ.2.1
  have hσ := τ.2.2
  let R : Fin k → Set X.V := fun i => τ.1 ⁻¹' P i
  have hR : ∀ i, IsClopen (R i) := fun i => (hP i).preimage τ.1.continuous
  have hRd : Pairwise (Disjoint on R) := fun i j hij => (hPd hij).preimage _
  have hRV : ⋃ i, R i = X.tgt X.farArm := by rw [← preimage_iUnion, hPU]; exact hsw.preimage_left
  let U : Fin k → Set X.Cell := fun i => Subtype.val '' (X.ce false ⁻¹' P i)
  let W : Fin k → Set X.Cell := fun i => X.la false ⁻¹' R i
  have hU : ∀ i, IsClopen (U i) := fun i => (X.emb_val false).isClopen_image ((hP i).preimage (X.emb_ce false).cont)
  have hW : ∀ i, IsClopen (W i) := fun i => (hR i).preimage (X.emb_la false).cont
  -- the level
  obtain ⟨m₁, hm₁⟩ := exists_level_prod hU
  obtain ⟨m₂, hm₂⟩ := exists_level_prod hW
  let m := max m₀ (max m₁ m₂)
  have hUr : ∀ i x, Resolves m {ω | (x, ω) ∈ U i} := fun i x => (hm₁ i x).mono ((le_max_left _ _).trans (le_max_right _ _))
  have hWr : ∀ i x, Resolves m {ω | (x, ω) ∈ W i} := fun i x => (hm₂ i x).mono ((le_max_right _ _).trans (le_max_right _ _))
  have hUs : ∀ i, U i ⊆ X.arm false 0 := fun i => by rintro _ ⟨c, -, rfl⟩; exact c.2
  have hWs : ∀ i, W i ⊆ X.arm false X.farIdx := fun i x hx => by
    obtain ⟨x', hx', h⟩ : X.la false x ∈ X.tgt X.farArm := by rw [← hRV]; exact mem_iUnion.2 ⟨i, hx⟩
    exact (X.emb_la false).inj h ▸ hx'
  have hcsU : ∀ i, X.cs false (U i) ⊆ P i := fun i => by
    rintro _ ⟨c, ⟨c', hc', h⟩, rfl⟩
    exact Subtype.ext h ▸ hc'
  -- the reservations
  let I := {v : Word m × Word m // X.Joined U W v.1 v.2} × Bool
  have hI : ∀ r : I, ∃ i x x', {x} ×ˢ cyl r.1.1.1 ⊆ U i ∧ {x'} ×ˢ cyl r.1.1.2 ⊆ W i := fun r => by
    obtain ⟨i, ⟨x, hx⟩, x', hx'⟩ := r.1.2
    exact ⟨i, x, x', hx, hx'⟩
  choose t x x' hx hx' using hI
  let G : I → Set (Fin (X.S.L + 1) × X.S.B.P) := fun r => {y | {y} ×ˢ cyl r.1.1.1 ⊆ U (t r)}
  let G' : I → Set (Fin (X.S.L + 1) × X.S.B.P) := fun r => {y | {y} ×ˢ cyl r.1.1.2 ⊆ W (t r)}
  have hGc : ∀ {Q : Set X.Cell} (_ : IsClopen Q) (_ : ∀ x, Resolves m {ω | (x, ω) ∈ Q}) (w : Word m), IsClopen {y | {y} ×ˢ cyl w ⊆ Q} := fun {Q} hQ hQr w => by
    obtain ⟨ω, hω⟩ := cyl_nonempty w
    have h1 : {y | {y} ×ˢ cyl w ⊆ Q} = {y | (y, ω) ∈ Q} := by
      ext y
      constructor
      · exact fun h => h ⟨rfl, hω⟩
      · rintro h ⟨y', ω'⟩ ⟨hy, hω'⟩
        obtain rfl : y' = y := hy
        exact (hQr y' ω ω' (Eq.trans hω (Eq.symm hω'))).1 h
    rw [h1]; exact hQ.preimage (Continuous.prodMk_left ω)
  obtain ⟨E, hEG, hE, hEne, hEd⟩ := X.S.fillsOn_kkPair.exists_disjoint_parts (G := G) (fun _ => subset_univ _) (fun r => hGc (hU _) (hUr _) _) fun r => ⟨x r, hx r⟩
  obtain ⟨E', hEG', hE', hEne', hEd'⟩ := X.S.fillsOn_kkPair.exists_disjoint_parts (G := G') (fun _ => subset_univ _) (fun r => hGc (hW _) (hWr _) _) fun r => ⟨x' r, hx' r⟩
  have hEU : ∀ r, E r ×ˢ cyl r.1.1.1 ⊆ U (t r) := fun r ⟨y, ω⟩ hy => hEG r hy.1 ⟨rfl, hy.2⟩
  have hEW : ∀ r, E' r ×ˢ cyl r.1.1.2 ⊆ W (t r) := fun r ⟨y, ω⟩ hy => hEG' r hy.1 ⟨rfl, hy.2⟩
  choose S hS T hT hSc hTc hST h1 h2 using fun r : I =>
    X.exists_reserved (X.shift false X.farIdx) r.2 r.1.1.1 r.1.1.2 (hE r) (hE' r) (hEne r) (hEne' r) ((hEU r).trans (hUs _))
  have hSd : Pairwise (Disjoint on S) := fun r r' hr => by
    refine Disjoint.mono (hS r) (hS r') (disjoint_left.2 ?_)
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    obtain rfl := (X.emb_ce false).inj h
    exact disjoint_left.1 (hEd hr) hc.1 hc'.1
  have hTd : Pairwise (Disjoint on T) := fun r r' hr => by
    refine Disjoint.mono (hT r) (hT r') (disjoint_left.2 ?_)
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    obtain rfl := (X.emb_la false).inj h
    exact disjoint_left.1 (hEd' hr) hc.1 hc'.1
  have hPv : ∀ i, X.val (X.shift false X.farIdx) (P i) = X.val 0 (R i) := fun i => (hσ (P i) (by rw [← hPU]; exact subset_iUnion P i) (hP i)).symm
  obtain ⟨σ, h3, h4, h5, h6⟩ := exists_refined_swap (X.disjoint_arm X.farArm) ((X.fillsOn_val (X.shift false X.farIdx)).mono (subset_univ _)) ((X.fillsOn_val 0).mono (subset_univ _))
    hP hR hPd hRd hPU hRV hPv t hSc hTc hSd hTd (fun r => (hS r).trans ((X.cs_mono false (hEU r)).trans (hcsU _)))
    (fun r => (hT r).trans (image_subset_iff.2 (hEW r))) hST
  let σ' : X.ArmSpace X.farArm := ⟨⟨σ, h3.cont⟩, h3, h4⟩
  refine ⟨σ', hsm P hPU hPs σ' h5, m, le_max_left _ _, fun w w' => ?_⟩
  -- the reservations link the joined cells
  refine Relation.EqvGen.mono (fun v v' hv => ?_) w w' (X.joined_connected hsw hσ hPU hUr hWr w w')
  have hback : ∀ r, ∀ v ∈ S r, σ v ∈ T r := fun r v hv => by rw [← h6 r]; change σ (σ v) ∈ S r; rwa [h3.invol]
  constructor
  · intro ω hω
    obtain ⟨y, hy, hyE⟩ := h1 (⟨(v, v'), hv⟩, false) rfl
    have h7 : ((y, ω) : X.Cell) ∈ X.arm false 0 := hUs _ (hEU (⟨(v, v'), hv⟩, false) ⟨hyE, hω⟩)
    refine ⟨⟨(y, ω), h7⟩, rfl, ?_⟩
    obtain ⟨z, hz, h8⟩ := hT _ (hback _ _ (hy ⟨⟨(y, ω), h7⟩, ⟨rfl, hω⟩, rfl⟩))
    exact ⟨z, ⟨hWs _ (hEW _ hz), mem_univ _, hz.2⟩, h8⟩
  · intro ω hω
    obtain ⟨y, hy⟩ := h2 (⟨(v, v'), hv⟩, true) rfl
    have h7 : X.la false (y, ω) ∈ σ ⁻¹' S (⟨(v, v'), hv⟩, true) := by rw [h6]; exact hy ⟨(y, ω), ⟨rfl, hω⟩, rfl⟩
    exact ⟨(y, ω), rfl, X.cs_mono false (prod_mono (subset_univ _) Subset.rfl) (hS _ h7)⟩

/-- **Lemma 16, the sets of choices.** For each level the choices whose links connect the cells of some larger level form a dense open set. Every choice in all these sets gives dense components. -/
theorem lemma16_connects : (∀ m₀, IsOpen {θ : X.Choices | ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m} ∧ Dense {θ : X.Choices | ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m}) ∧
    ∀ θ : X.Choices, (∀ m₀, ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m) → ∀ A : Set X.V, IsClosed A → A.Nonempty →
      (∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) → A = univ := by
  classical
  refine ⟨fun m₀ => ⟨?_, ?_⟩, fun θ hθ A hA hne hinv => X.eq_univ_of_connects hθ hA hne hinv⟩
  · have h1 : {θ : X.Choices | ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m} = ⋃ m, ⋃ _ : m₀ ≤ m, {θ | X.Connects (θ X.farArm).1 m} := by
      ext θ; simp
    rw [h1]
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ => X.isOpen_connects m
  · intro θ
    rw [mem_closure_iff]
    intro O hO hθ
    have hc : Continuous fun σ : X.ArmSpace X.farArm => update θ X.farArm σ := continuous_const.update _ continuous_id
    have h1 : (fun σ : X.ArmSpace X.farArm => update θ X.farArm σ) ⁻¹' O ∈ nhds (θ X.farArm) :=
      (hO.preimage hc).mem_nhds (by change update θ X.farArm (θ X.farArm) ∈ O; rwa [update_eq_self])
    obtain ⟨σ, hσ, m, hm, h2⟩ := X.exists_connected (θ X.farArm) h1 m₀
    refine ⟨update θ X.farArm σ, hσ, m, hm, ?_⟩
    rw [update_self]; exact h2

/-- **Lemma 16.** The choices of the arms for which every nonempty closed union of components is the whole space contain a dense countable intersection of open sets. -/
theorem lemma16 : ∃ G : Set X.Choices, IsGδ G ∧ Dense G ∧ ∀ θ ∈ G, ∀ A : Set X.V, IsClosed A → A.Nonempty →
    (∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) → A = univ := by
  have := (X.choices_space).2
  obtain ⟨h1, h2⟩ := X.lemma16_connects
  exact ⟨⋂ m₀, {θ | ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m}, IsGδ.iInter_of_isOpen fun m => (h1 m).1, dense_iInter_of_isOpen (fun m => (h1 m).1) fun m => (h1 m).2,
    fun θ hθ => h2 θ fun m₀ => mem_iInter.1 hθ m₀⟩

end Star

end Paper11
