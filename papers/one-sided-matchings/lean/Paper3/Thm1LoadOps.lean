import Paper3.Assembly
import Paper3.Necessity

/-!
# Paper 3, §8.1: Generic load operations (`matchingLoad`, `embedOldLoad`, `pullbackOldLoad`)

Formalizes §§8.1–8.3 and the full **Theorem 1** of
*Borel Perfect Matchings Without Clopen Coverage of Either Side*:
- Generic load algebra (`matchingLoad`, `embedOldLoad`, `pullbackOldLoad`, `ValidLoad.add`).
- **§8.1 (`clopenSide_eq`, `borelSide_eq`, `borelPerfect_eq`)**:
  - One-sided auxiliary routing (`Θ₀ → R₁`, `R₀ ⊔ J₀ → J₁`, `Q₀ → Q₁` for side 0;
    `Θ₁ → R₀`, `R₁ ⊔ J₁ → Q₀`, `Q₁ → J₀` for side 1).
  - Source-level exclusion on `A`-levels via `lemma6_source_test_U` and `lemma6_source_test_T`.
  - `B(G) = T₀ ∩ T₁` via Borel Cantor–Bernstein (`ColorGraph.borelPerfect_eq_inter`).
- **§8.2 (`clopenPerfect_eq`)**:
  - Double counting via `AssembledForest.hDoubleCount` + `TableAlgebra.monoid_of_exact_box` → `C(G) ⊆ M`.
  - Generator perfect loads on the last block (`g`-block) + unit loads + addition → `M ⊆ C(G)`.
- **§8.3 (`baireSide_eq`, `bairePerfect_eq`)**:
  - Partition of `U`-spaces into closed `U_lim` (limit orbit) and open `U_pt` (isolated orbit),
    invariant under old edges, on which `borelPhaseLoadU` is relatively locally constant.
  - Countable `F_σ` partition of `AssembledV` by first old hit along predecessors, showing the
    Cantor–Bernstein perfect matching and both one-sided matchings have `F_σ` fibers and hence
    are Baire class 1 via `baireOne_of_fSigma_fibers`.
- **`theorem1_sufficient`** and **`theorem1`**: full iff characterization of the six spectra
  `(C, C₀, C₁, B₀, B₁, B)` on minimal `d`-regular `(d+1)`-colored Cantor forests with no
  invariant probability on clopens.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

/-- Homeomorphism `A ≃ₜ Set.range e.toFun` induced by a clopen embedding `e : ClopenEmb A V`. -/
def _root_.Paper3.Assembly.ClopenEmb.homeoRange {A V : Type*} [TopologicalSpace A] [TopologicalSpace V]
    (e : ClopenEmb A V) : A ≃ₜ Set.range e.toFun where
  toFun a := ⟨e.toFun a, a, rfl⟩
  invFun y := Classical.choose y.2
  left_inv a := e.inj (Classical.choose_spec (⟨a, rfl⟩ : e.toFun a ∈ Set.range e.toFun))
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  continuous_toFun := e.cont.subtype_mk _
  continuous_invFun := by
    rw [continuous_def]; intro U hU
    have h1 : (fun y : Set.range e.toFun => Classical.choose y.2) ⁻¹' U = Subtype.val ⁻¹' (e.toFun '' U) := by
      ext ⟨y, a, rfl⟩; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro h; exact ⟨_, h, Classical.choose_spec (⟨a, rfl⟩ : e.toFun a ∈ Set.range e.toFun)⟩
      · rintro ⟨b, hb, hba⟩
        rwa [e.inj ((Classical.choose_spec (⟨a, rfl⟩ : e.toFun a ∈ Set.range e.toFun)).trans hba.symm)]
    rw [h1]; exact (e.openMap U hU).preimage continuous_subtypeVal

/-! ### 1. Generic Load Constructors (`add`, `matchingLoad`, `embedOldLoad`, `pullbackOldLoad`) -/

section LoadOps

variable {V I : Type*} [TopologicalSpace V]

theorem validLoad_zero (G : ColorGraph V I) : G.ValidLoad (fun _ _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem validLoad_add {G : ColorGraph V I} {ℓ₁ ℓ₂ : V → I → ℕ}
    (h1 : G.ValidLoad ℓ₁) (h2 : G.ValidLoad ℓ₂) :
    G.ValidLoad (fun x i => ℓ₁ x i + ℓ₂ x i) :=
  ⟨fun x i hn => by rw [h1.off x i hn, h2.off x i hn, add_zero],
   fun x i ha => by rw [h1.symm x i ha, h2.symm x i ha]⟩

theorem validLoad_sum {α : Type*} {G : ColorGraph V I} (s : Finset α) (f : α → V → I → ℕ)
    (hf : ∀ a ∈ s, G.ValidLoad (f a)) :
    G.ValidLoad (fun x i => ∑ a ∈ s, f a x i) :=
  ⟨fun x i hn => Finset.sum_eq_zero fun a ha => (hf a ha).off x i hn,
   fun x i ha => Finset.sum_congr rfl fun a ha' => (hf a ha').symm x i ha⟩

theorem locallyConstant_add_load {ℓ₁ ℓ₂ : V → I → ℕ}
    (h1 : IsLocallyConstant ℓ₁) (h2 : IsLocallyConstant ℓ₂) :
    IsLocallyConstant (fun x i => ℓ₁ x i + ℓ₂ x i) :=
  (h1.prodMk h2).comp fun p i => p.1 i + p.2 i

theorem locallyConstant_sum_load {α : Type*} [Finite α] (s : Finset α) (f : α → V → I → ℕ)
    (hf : ∀ a ∈ s, IsLocallyConstant (f a)) :
    IsLocallyConstant (fun x i => ∑ a ∈ s, f a x i) := by
  induction s using Finset.induction_on with
  | empty => exact IsLocallyConstant.const (fun _ => 0)
  | insert a s ha ih =>
    have hEq : (fun x i => ∑ b ∈ insert a s, f b x i) =
        (fun x i => f a x i + ∑ b ∈ s, f b x i) := by
      funext x i; exact Finset.sum_insert ha
    rw [hEq]
    exact locallyConstant_add_load (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

omit [TopologicalSpace V] in
theorem isBorelMap_add_load [Finite I] [MeasurableSpace V] {ℓ₁ ℓ₂ : V → I → ℕ}
    (h1 : IsBorelMap ℓ₁) (h2 : IsBorelMap ℓ₂) :
    IsBorelMap (fun x i => ℓ₁ x i + ℓ₂ x i) := by
  have hpair : IsBorelMap (fun x => (ℓ₁ x, ℓ₂ x)) := by
    rintro ⟨a, b⟩
    have hEq : (fun x => (ℓ₁ x, ℓ₂ x)) ⁻¹' {(a, b)} = (ℓ₁ ⁻¹' {a}) ∩ (ℓ₂ ⁻¹' {b}) := by ext x; simp
    rw [hEq]; exact (h1 a).inter (h2 b)
  exact hpair.comp_of_lc fun p i => p.1 i + p.2 i

/-- Load supported on a single clopen partial matching `f : U ≃ₜ W` from `U ⊆ V₀` to `W ⊆ V₁`
using edge color `col : U → I` and weight `w : U → ℕ`. -/
def matchingLoad (_G : ColorGraph V I) {U W : Set V}
    (f : U ≃ₜ W) (col : U → I) (w : U → ℕ) (x : V) (i : I) : ℕ :=
  if hx : x ∈ U then
    if col ⟨x, hx⟩ = i then w ⟨x, hx⟩ else 0
  else if hy : x ∈ W then
    if col (f.symm ⟨x, hy⟩) = i then w (f.symm ⟨x, hy⟩) else 0
  else 0

theorem matchingLoad_valid (G : ColorGraph V I) {U W : Set V}
    (hU0 : U ⊆ G.sideSet false) (hW1 : W ⊆ G.sideSet true)
    (f : U ≃ₜ W) (col : U → I)
    (hedge : ∀ u : U, u.1 ∈ G.active (col u) ∧ G.turn (col u) u.1 = (f u).1)
    (w : U → ℕ) :
    G.ValidLoad (matchingLoad G f col w) := by
  have hdisj : Disjoint U W := (G.sideSet_disjoint false).mono hU0 hW1
  refine ⟨fun x i hnot => ?_, fun x i hact => ?_⟩
  · unfold matchingLoad
    by_cases hx : x ∈ U
    · simp only [hx, ↓reduceDIte]
      split_ifs with hc
      · exact (hnot (hc ▸ (hedge ⟨x, hx⟩).1)).elim
      · rfl
    · simp only [hx, ↓reduceDIte]
      by_cases hy : x ∈ W
      · simp only [hy, ↓reduceDIte]
        split_ifs with hc
        · let u := f.symm ⟨x, hy⟩
          have h1 := hedge u
          have hu_eq : G.turn i u.1 = x := by
            rw [← hc, h1.2]; exact congrArg Subtype.val (f.apply_symm_apply ⟨x, hy⟩)
          have hxact : x ∈ G.active i := hu_eq ▸ G.stays i u.1 (hc ▸ h1.1)
          exact (hnot hxact).elim
        · rfl
      · simp [hy]
  · by_cases hx : x ∈ U
    · have hnotW : x ∉ W := Set.disjoint_left.mp hdisj hx
      by_cases hc : col ⟨x, hx⟩ = i
      · have hturn : G.turn i x = (f ⟨x, hx⟩).1 := hc ▸ (hedge ⟨x, hx⟩).2
        have hyW : G.turn i x ∈ W := hturn ▸ (f ⟨x, hx⟩).2
        have hyNotU : G.turn i x ∉ U := Set.disjoint_right.mp hdisj hyW
        have hsymm : f.symm ⟨G.turn i x, hyW⟩ = ⟨x, hx⟩ := by
          apply f.injective; rw [f.apply_symm_apply]; exact Subtype.ext hturn
        simp only [matchingLoad, hx, hyNotU, hyW, hsymm, hc, ↓reduceDIte, ↓reduceIte]
      · have hLHS : matchingLoad G f col w x i = 0 := by simp [matchingLoad, hx, hc]
        rw [hLHS]
        have hside : G.side (G.turn i x) = true := by
          rw [G.changes i x hact, show G.side x = false from hU0 hx]; rfl
        have hyNotU : G.turn i x ∉ U := fun h => by have := hU0 h; simp [ColorGraph.sideSet, hside] at this
        simp only [matchingLoad, hyNotU, ↓reduceDIte]
        by_cases hyW : G.turn i x ∈ W
        · simp only [hyW, ↓reduceDIte]
          split_ifs with hc'
          · let u := f.symm ⟨G.turn i x, hyW⟩
            have hcu : col u = i := hc'
            have hu1 := hedge u
            have htx : G.turn i u.1 = G.turn i x :=
              calc G.turn i u.1 = G.turn (col u) u.1 := by rw [hcu]
                _ = (f u).1 := hu1.2
                _ = G.turn i x := congrArg Subtype.val (f.apply_symm_apply ⟨G.turn i x, hyW⟩)
            have hux : u.1 = x := by
              have := congrArg (G.turn i) htx; rwa [G.invol, G.invol] at this
            have huEq : u = ⟨x, hx⟩ := Subtype.ext hux
            rw [huEq] at hcu; exact (hc hcu).elim
          · rfl
        · simp [hyW]
    · by_cases hy : x ∈ W
      · by_cases hc : col (f.symm ⟨x, hy⟩) = i
        · let u := f.symm ⟨x, hy⟩
          have hcu : col u = i := hc
          have hu1 := hedge u
          have hfu : G.turn i u.1 = x := by
            rw [← hcu, hu1.2]; exact congrArg Subtype.val (f.apply_symm_apply ⟨x, hy⟩)
          have hturn : G.turn i x = u.1 := by rw [← hfu, G.invol]
          have htuU : G.turn i x ∈ U := hturn ▸ u.2
          have hsub : (⟨G.turn i x, htuU⟩ : U) = u := Subtype.ext hturn
          simp only [matchingLoad, hx, hy, htuU, hsub, ↓reduceDIte]
          change (if col u = i then w u else 0) = if col u = i then w u else 0
          rfl
        · have hLHS : matchingLoad G f col w x i = 0 := by simp [matchingLoad, hx, hy, hc]
          rw [hLHS]
          have hside : G.side (G.turn i x) = false := by
            rw [G.changes i x hact, show G.side x = true from hW1 hy]; rfl
          have hyNotW : G.turn i x ∉ W := fun h => by have := hW1 h; simp [ColorGraph.sideSet, hside] at this
          simp only [matchingLoad]
          by_cases htuU : G.turn i x ∈ U
          · simp only [htuU, ↓reduceDIte]
            split_ifs with hc'
            · have hu1 := hedge ⟨G.turn i x, htuU⟩
              have hfx : (f ⟨G.turn i x, htuU⟩).1 = x := by
                rw [← hu1.2, hc', G.invol]
              have hsub : f.symm ⟨x, hy⟩ = ⟨G.turn i x, htuU⟩ := by
                apply f.injective; rw [f.apply_symm_apply]; exact Subtype.ext hfx.symm
              rw [hsub] at hc; exact (hc hc').elim
            · rfl
          · simp [htuU, hyNotW]
      · have hLHS : matchingLoad G f col w x i = 0 := by simp [matchingLoad, hx, hy]
        rw [hLHS]
        unfold matchingLoad
        by_cases htuU : G.turn i x ∈ U
        · simp only [htuU, ↓reduceDIte]
          split_ifs with hc'
          · have hu1 := hedge ⟨G.turn i x, htuU⟩
            have hfx : (f ⟨G.turn i x, htuU⟩).1 = x := by rw [← hu1.2, hc', G.invol]
            exact (hy (hfx ▸ (f ⟨G.turn i x, htuU⟩).2)).elim
          · rfl
        · simp only [htuU, ↓reduceDIte]
          by_cases htuW : G.turn i x ∈ W
          · simp only [htuW, ↓reduceDIte]
            split_ifs with hc'
            · let u := f.symm ⟨G.turn i x, htuW⟩
              have hcu : col u = i := hc'
              have hu1 := hedge u
              have hfu : G.turn i u.1 = G.turn i x :=
                calc G.turn i u.1 = G.turn (col u) u.1 := by rw [hcu]
                  _ = (f u).1 := hu1.2
                  _ = G.turn i x := congrArg Subtype.val (f.apply_symm_apply ⟨G.turn i x, htuW⟩)
              have hux : u.1 = x := by
                have := congrArg (G.turn i) hfu; rwa [G.invol, G.invol] at this
              exact (hx (hux ▸ u.2)).elim
            · rfl
          · simp [htuW]

theorem matchingLoad_lc (G : ColorGraph V I) {U W : Set V}
    (hU : IsClopen U) (hW : IsClopen W) (hdisj : Disjoint U W)
    (f : U ≃ₜ W) {col : U → I} (hcol : IsLocallyConstant col)
    {w : U → ℕ} (hw : IsLocallyConstant w) :
    IsLocallyConstant (matchingLoad G f col w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ U
  · have hcw : IsLocallyConstant (fun u : U => (col u, w u)) := hcol.prodMk hw
    have hev := (IsLocallyConstant.iff_eventually_eq _).mp hcw ⟨x, hx⟩
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
    filter_upwards [hU.isOpen.mem_nhds hx, hev] with y hy hEq
    have hEq' := hEq ⟨y, hy⟩ rfl
    have hcEq : col ⟨y, hy⟩ = col ⟨x, hx⟩ := congrArg Prod.fst hEq'
    have hwEq : w ⟨y, hy⟩ = w ⟨x, hx⟩ := congrArg Prod.snd hEq'
    funext i
    simp only [matchingLoad, hx, hy, ↓reduceDIte, hcEq, hwEq]
  · by_cases hy : x ∈ W
    · have hcw : IsLocallyConstant (fun z : W => (col (f.symm z), w (f.symm z))) :=
        (hcol.comp_continuous f.symm.continuous).prodMk (hw.comp_continuous f.symm.continuous)
      have hev := (IsLocallyConstant.iff_eventually_eq _).mp hcw ⟨x, hy⟩
      rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
      filter_upwards [hW.isOpen.mem_nhds hy, hev] with y hyW hEq
      have hyNotU : y ∉ U := Set.disjoint_right.mp hdisj hyW
      have hEq' := hEq ⟨y, hyW⟩ rfl
      have hcEq : col (f.symm ⟨y, hyW⟩) = col (f.symm ⟨x, hy⟩) := congrArg Prod.fst hEq'
      have hwEq : w (f.symm ⟨y, hyW⟩) = w (f.symm ⟨x, hy⟩) := congrArg Prod.snd hEq'
      funext i
      simp only [matchingLoad, hx, hy, hyNotU, hyW, ↓reduceDIte, hcEq, hwEq]
    · have hopen : IsOpen (U ∪ W)ᶜ := (hU.union hW).isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds (by simp [hx, hy])] with y hy'
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hy'
      funext i
      simp only [matchingLoad, hx, hy, hy'.1, hy'.2, ↓reduceDIte]

theorem sum_matchingLoad_of_mem_dom [Fintype I] (G : ColorGraph V I) {U W : Set V}
    (f : U ≃ₜ W) (col : U → I) (w : U → ℕ) {x : V} (hx : x ∈ U) :
    ∑ i : I, matchingLoad G f col w x i = w ⟨x, hx⟩ := by
  simp only [matchingLoad, hx, ↓reduceDIte, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sum_matchingLoad_of_mem_rng [Fintype I] (G : ColorGraph V I) {U W : Set V}
    (hdisj : Disjoint U W) (f : U ≃ₜ W) (col : U → I) (w : U → ℕ) {x : V} (hy : x ∈ W) :
    ∑ i : I, matchingLoad G f col w x i = w (f.symm ⟨x, hy⟩) := by
  have hx : x ∉ U := Set.disjoint_right.mp hdisj hy
  simp only [matchingLoad, hx, hy, ↓reduceDIte, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sum_matchingLoad_of_notMem [Fintype I] (G : ColorGraph V I) {U W : Set V}
    (f : U ≃ₜ W) (col : U → I) (w : U → ℕ) {x : V} (hx : x ∉ U) (hy : x ∉ W) :
    ∑ i : I, matchingLoad G f col w x i = 0 := by
  simp [matchingLoad, hx, hy]

/-- Embed a valid load from a clopen summand `A` into `V` via `e : ClopenEmb A V`. -/
def embedOldLoad {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V) (ℓ : A → I → ℕ)
    (x : V) (i : I) : ℕ :=
  if h : ∃ a : A, e.toFun a = x then ℓ (Classical.choose h) i else 0

theorem embedOldLoad_apply_mem {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (ℓ : A → I → ℕ) (a : A) (i : I) :
    embedOldLoad e ℓ (e.toFun a) i = ℓ a i := by
  have hex : ∃ a' : A, e.toFun a' = e.toFun a := ⟨a, rfl⟩
  simp only [embedOldLoad, hex, ↓reduceDIte, e.inj (Classical.choose_spec hex)]

theorem embedOldLoad_apply_notMem {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (ℓ : A → I → ℕ) {x : V} (hx : ∀ a : A, e.toFun a ≠ x) (i : I) :
    embedOldLoad e ℓ x i = 0 := by
  have hno : ¬ ∃ a : A, e.toFun a = x := by rintro ⟨a, ha⟩; exact hx a ha
  simp [embedOldLoad, hno]

theorem embedOldLoad_valid {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) (G : ColorGraph V I)
    (hact : ∀ a i, a ∈ GA.active i → e.toFun a ∈ G.active i)
    (hturn : ∀ a i, a ∈ GA.active i → G.turn i (e.toFun a) = e.toFun (GA.turn i a))
    {ℓ : A → I → ℕ} (hvalid : GA.ValidLoad ℓ) :
    G.ValidLoad (embedOldLoad e ℓ) := by
  refine ⟨fun x i hnot => ?_, fun x i hactx => ?_⟩
  · by_cases hx : ∃ a : A, e.toFun a = x
    · rcases hx with ⟨a, rfl⟩
      rw [embedOldLoad_apply_mem]
      exact hvalid.off a i fun ha => hnot (hact a i ha)
    · push Not at hx
      exact embedOldLoad_apply_notMem e ℓ hx i
  · by_cases hx : ∃ a : A, e.toFun a = x
    · rcases hx with ⟨a, rfl⟩
      by_cases ha : a ∈ GA.active i
      · rw [hturn a i ha, embedOldLoad_apply_mem, embedOldLoad_apply_mem]
        exact hvalid.symm a i ha
      · rw [embedOldLoad_apply_mem, hvalid.off a i ha]
        by_cases hy : ∃ b : A, e.toFun b = G.turn i (e.toFun a)
        · rcases hy with ⟨b, hb⟩
          rw [← hb, embedOldLoad_apply_mem]
          by_cases hba : b ∈ GA.active i
          · have h1 := hturn b i hba
            rw [hb, G.invol] at h1
            have hab : a = GA.turn i b := e.inj h1
            exact (ha (hab ▸ GA.stays i b hba)).elim
          · exact hvalid.off b i hba
        · push Not at hy
          exact embedOldLoad_apply_notMem e ℓ hy i
    · push Not at hx
      rw [embedOldLoad_apply_notMem e ℓ hx i]
      by_cases hy : ∃ b : A, e.toFun b = G.turn i x
      · rcases hy with ⟨b, hb⟩
        rw [← hb, embedOldLoad_apply_mem]
        by_cases hba : b ∈ GA.active i
        · have h1 := hturn b i hba
          rw [hb, G.invol] at h1
          exact (hx (GA.turn i b) h1.symm).elim
        · exact hvalid.off b i hba
      · push Not at hy
        exact embedOldLoad_apply_notMem e ℓ hy i

theorem embedOldLoad_lc {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    {ℓ : A → I → ℕ} (hlc : IsLocallyConstant ℓ) :
    IsLocallyConstant (embedOldLoad e ℓ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : ∃ a : A, e.toFun a = x
  · rcases hx with ⟨a, rfl⟩
    have hev := (IsLocallyConstant.iff_eventually_eq _).mp hlc a
    obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hev
    have hImgOpen : IsOpen (e.toFun '' U) := e.openMap U hUopen
    filter_upwards [hImgOpen.mem_nhds ⟨a, haU, rfl⟩] with y hy
    rcases hy with ⟨b, hbU, rfl⟩
    funext i
    rw [embedOldLoad_apply_mem, embedOldLoad_apply_mem]
    exact congrFun (hUsub hbU) i
  · have hopen : IsOpen (Set.range e.toFun)ᶜ := e.rangeClopen.2.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    funext i
    have hx' : ∀ a, e.toFun a ≠ x := fun a h => hx ⟨a, h⟩
    have hy' : ∀ a, e.toFun a ≠ y := fun a h => hy ⟨a, h⟩
    rw [embedOldLoad_apply_notMem e ℓ hx' i, embedOldLoad_apply_notMem e ℓ hy' i]

theorem embedOldLoad_borel {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace V] [BorelSpace V] (e : ClopenEmb A V)
    {ℓ : A → I → ℕ} (hb : IsBorelMap ℓ) :
    IsBorelMap (embedOldLoad e ℓ) := by
  let hhomeo := e.homeoRange
  intro v
  have hrange : MeasurableSet (Set.range e.toFun) := e.rangeClopen.2.isOpen.measurableSet
  have hin : MeasurableSet (Set.range e.toFun ∩ embedOldLoad e ℓ ⁻¹' {v}) := by
    have hEq : Set.range e.toFun ∩ embedOldLoad e ℓ ⁻¹' {v} = e.toFun '' (ℓ ⁻¹' {v}) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨a, rfl⟩, hv⟩
        refine ⟨a, ?_, rfl⟩
        funext i; exact (embedOldLoad_apply_mem e ℓ a i).symm.trans (congrFun hv i)
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        funext i; exact (embedOldLoad_apply_mem e ℓ a i).trans (congrFun ha i)
    rw [hEq]
    have hsub : e.toFun '' (ℓ ⁻¹' {v}) = Subtype.val '' (hhomeo '' (ℓ ⁻¹' {v})) := by
      ext x; simp only [Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨e.toFun a, ⟨a, rfl⟩, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, _, ⟨a, ha, hEq'⟩, rfl⟩; exact ⟨a, ha, congrArg Subtype.val hEq'⟩
    rw [hsub]
    have himg : MeasurableSet (hhomeo '' (ℓ ⁻¹' {v})) := by
      have h1 : hhomeo '' (ℓ ⁻¹' {v}) = hhomeo.symm ⁻¹' (ℓ ⁻¹' {v}) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨a, ha, hEq⟩ => by rw [← hEq, hhomeo.symm_apply_apply]; exact ha,
               fun h => ⟨hhomeo.symm z, h, hhomeo.apply_symm_apply z⟩⟩
      rw [h1]
      exact hhomeo.symm.continuous.measurable (hb v)
    exact (MeasurableEmbedding.subtypeVal hrange).measurableSet_image.mpr himg
  by_cases hv0 : v = fun _ => 0
  · subst hv0
    have hEq : embedOldLoad e ℓ ⁻¹' {fun _ => 0} =
        (Set.range e.toFun ∩ embedOldLoad e ℓ ⁻¹' {fun _ => 0}) ∪ (Set.range e.toFun)ᶜ := by
      ext x
      by_cases hx : x ∈ Set.range e.toFun
      · simp [hx]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hx, false_and, false_or, not_false_eq_true, iff_true]
        funext i; exact embedOldLoad_apply_notMem e ℓ (fun a h => hx ⟨a, h⟩) i
    rw [hEq]; exact hin.union hrange.compl
  · have hEq : embedOldLoad e ℓ ⁻¹' {v} = Set.range e.toFun ∩ embedOldLoad e ℓ ⁻¹' {v} := by
      ext x
      by_cases hx : x ∈ Set.range e.toFun
      · simp [hx]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, hx, false_and, iff_false]
        intro hEq
        apply hv0; funext i
        exact (congrFun hEq i).symm.trans (embedOldLoad_apply_notMem e ℓ (fun a h => hx ⟨a, h⟩) i)
    rw [hEq]; exact hin

/-- Pull back a valid load on `G` to a clopen summand `A` via `e : ClopenEmb A V`, restricting to
old edges `GA.active i`. -/
def pullbackOldLoad {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V) (GA : ColorGraph A I)
    (ℓ : V → I → ℕ) (a : A) (i : I) : ℕ :=
  if a ∈ GA.active i then ℓ (e.toFun a) i else 0

theorem pullbackOldLoad_valid {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) (G : ColorGraph V I)
    (hact : ∀ a i, a ∈ GA.active i → e.toFun a ∈ G.active i)
    (hturn : ∀ a i, a ∈ GA.active i → G.turn i (e.toFun a) = e.toFun (GA.turn i a))
    {ℓ : V → I → ℕ} (hvalid : G.ValidLoad ℓ) :
    GA.ValidLoad (pullbackOldLoad e GA ℓ) := by
  refine ⟨fun a i hn => by simp [pullbackOldLoad, hn], fun a i ha => ?_⟩
  simp only [pullbackOldLoad, ha, GA.stays i a ha, ↓reduceIte]
  rw [← hturn a i ha]
  exact hvalid.symm (e.toFun a) i (hact a i ha)

theorem pullbackOldLoad_lc [Finite I] {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) {ℓ : V → I → ℕ} (hlc : IsLocallyConstant ℓ) :
    IsLocallyConstant (pullbackOldLoad e GA ℓ) :=
  locallyConstant_pi fun i =>
    locallyConstant_if (GA.active_clopen i) ((hlc.comp_continuous e.cont).comp fun f => f i) (.const 0)

theorem pullbackOldLoad_borel [Finite I] {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace V] [BorelSpace V] (e : ClopenEmb A V)
    (GA : ColorGraph A I) {ℓ : V → I → ℕ} (hb : IsBorelMap ℓ) :
    IsBorelMap (pullbackOldLoad e GA ℓ) := by
  apply isBorelMap_pi
  intro i n
  have hA : MeasurableSet (GA.active i) := (GA.active_clopen i).isOpen.measurableSet
  have h1 : IsBorelMap (fun a => ℓ (e.toFun a) i) := fun m =>
    (hb.comp_of_lc (fun f => f i) m).preimage e.cont.measurable
  have hpre : (fun a => pullbackOldLoad e GA ℓ a i) ⁻¹' {n} =
      (GA.active i ∩ (fun a => ℓ (e.toFun a) i) ⁻¹' {n}) ∪
      ((GA.active i)ᶜ ∩ if (0 : ℕ) = n then Set.univ else ∅) := by
    ext a; by_cases ha : a ∈ GA.active i <;> simp [pullbackOldLoad, ha]
  rw [hpre]
  refine (hA.inter (h1 n)).union (hA.compl.inter ?_)
  split_ifs <;> simp

theorem pullbackOldLoad_le {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) {ℓ : V → I → ℕ} {k : ℕ} (hle : ∀ x i, ℓ x i ≤ k) (a : A) (i : I) :
    pullbackOldLoad e GA ℓ a i ≤ k := by
  simp only [pullbackOldLoad]; split_ifs
  · exact hle (e.toFun a) i
  · exact Nat.zero_le k

theorem sum_pullbackOldLoad_le [Fintype I] {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) (ℓ : V → I → ℕ) (a : A) :
    ∑ i : I, pullbackOldLoad e GA ℓ a i ≤ ∑ i : I, ℓ (e.toFun a) i :=
  Finset.sum_le_sum fun i _ => by simp only [pullbackOldLoad]; split_ifs <;> omega

theorem sum_pullbackOldLoad_eq [Fintype I] {A : Type*} [TopologicalSpace A] (e : ClopenEmb A V)
    (GA : ColorGraph A I) (G : ColorGraph V I) {ℓ : V → I → ℕ} (hvalid : G.ValidLoad ℓ)
    {a : A} (honly : ∀ i, e.toFun a ∈ G.active i → a ∈ GA.active i) :
    ∑ i : I, pullbackOldLoad e GA ℓ a i = ∑ i : I, ℓ (e.toFun a) i :=
  Finset.sum_congr rfl fun i _ => by
    simp only [pullbackOldLoad]
    by_cases ha : a ∈ GA.active i
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      exact (hvalid.off (e.toFun a) i (fun hg => ha (honly i hg))).symm

end LoadOps

end Theorem1
end Paper3
