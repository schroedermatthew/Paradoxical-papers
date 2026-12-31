import Paper3.MarkovStars

/-!
# Paper 3, §6.2: Uniform proper distance markings and bare-subtree Markov masses
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeMarkov
open TreeSpec

namespace BalancedStars
variable {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)

/-! ### 3. Leaf-deletion counting for uniform proper distance markings (§6.2) -/

def ValidMarks (Act : Finset (RWord spec.Col)) (j : ℕ) :
    Finset (Act → Fin (RWord.paletteSize d (j + 1))) :=
  Finset.univ.filter fun m =>
    ∀ u v : Act, 0 < RWord.dist u.1 v.1 → RWord.dist u.1 v.1 ≤ j + 1 → m u ≠ m v

theorem dist_le_of_max_depth {Col : Type*} [DecidableEq Col]
    {Act : Finset (RWord Col)} {u : RWord Col} (hmax : ∀ z ∈ Act, z.1.length ≤ u.1.length)
    {v w : RWord Col} (hv : v ∈ Act) (hw : w ∈ Act) {r : ℕ}
    (hvu : RWord.dist v u ≤ r) (hwu : RWord.dist w u ≤ r) :
    RWord.dist v w ≤ r := by
  have hlv : v.1.length ≤ u.1.length := hmax v hv
  have hlw : w.1.length ≤ u.1.length := hmax w hw
  have htri : min (RWord.lcp v.1 u.1) (RWord.lcp u.1 w.1) ≤ RWord.lcp v.1 w.1 :=
    RWord.lcp_triangle v.1 u.1 w.1
  have hcomm1 : RWord.lcp u.1 w.1 = RWord.lcp w.1 u.1 := RWord.lcp_comm u.1 w.1
  have h1 := RWord.lcp_le_left v.1 u.1
  have h2 := RWord.lcp_le_right v.1 u.1
  have h3 := RWord.lcp_le_left w.1 u.1
  have h4 := RWord.lcp_le_right w.1 u.1
  have h5 := RWord.lcp_le_left v.1 w.1
  have h6 := RWord.lcp_le_right v.1 w.1
  simp only [RWord.dist] at hvu hwu ⊢
  omega

def markNbhd (Act : Finset (RWord spec.Col)) (u : RWord spec.Col) (j : ℕ) :
    Finset (RWord spec.Col) :=
  Act.filter fun v => 0 < RWord.dist u v ∧ RWord.dist u v ≤ j + 1

theorem card_mark_extensions {Act : Finset (RWord spec.Col)} {u : RWord spec.Col}
    (hu_not : u ∉ Act) (hmax : ∀ z ∈ Act, z.1.length ≤ u.1.length) (j : ℕ)
    (m : Act → Fin (RWord.paletteSize d (j + 1))) (hm : m ∈ ValidMarks (d := d) Act j) :
    ((ValidMarks (d := d) (insert u Act) j).filter fun m' =>
      ∀ (v : Act), m' ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = m v).card =
    RWord.paletteSize d (j + 1) - (markNbhd Act u j).card := by
  have hm_prop := (Finset.mem_filter.mp hm).2
  let nbhd := markNbhd Act u j
  let used : Finset (Fin (RWord.paletteSize d (j + 1))) :=
    nbhd.attach.image fun v => m ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
  have hused_card : used.card = nbhd.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro v₁ v₂ heq
      by_contra hne
      have hv1 := Finset.mem_filter.mp v₁.2
      have hv2 := Finset.mem_filter.mp v₂.2
      have hne_val : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
      have hpos : 0 < RWord.dist v₁.1 v₂.1 :=
        Nat.pos_of_ne_zero (fun h => hne_val ((RWord.dist_eq_zero_iff _ _).mp h))
      have hle : RWord.dist v₁.1 v₂.1 ≤ j + 1 :=
        dist_le_of_max_depth hmax hv1.1 hv2.1 (by rw [RWord.dist_symm]; exact hv1.2.2)
          (by rw [RWord.dist_symm]; exact hv2.2.2)
      exact hm_prop ⟨v₁.1, hv1.1⟩ ⟨v₂.1, hv2.1⟩ hpos hle heq
  let extSet := (ValidMarks (d := d) (insert u Act) j).filter fun m' =>
    ∀ (v : Act), m' ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = m v
  have hbij : extSet.card = (Finset.univ \ used).card := by
    refine Finset.card_bij (fun m' _ => m' ⟨u, Finset.mem_insert_self u Act⟩) ?_ ?_ ?_
    · intro m' hm'
      simp only [extSet, ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and] at hm'
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      simp only [used, Finset.mem_image, Finset.mem_attach, true_and] at hmem
      rcases hmem with ⟨⟨v, hv⟩, hmeq⟩
      have hvf := Finset.mem_filter.mp hv
      have hmv := hm'.2 ⟨v, hvf.1⟩
      exact hm'.1 ⟨u, Finset.mem_insert_self u Act⟩ ⟨v, Finset.mem_insert_of_mem hvf.1⟩
        hvf.2.1 hvf.2.2 (hmeq.symm.trans hmv.symm)
    · intro m₁ hm₁ m₂ hm₂ hEq
      simp only [extSet, Finset.mem_filter] at hm₁ hm₂
      funext ⟨w, hw⟩
      by_cases hwu : w = u
      · subst hwu; exact hEq
      · have hwA : w ∈ Act := (Finset.mem_insert.mp hw).resolve_left hwu
        exact (hm₁.2 ⟨w, hwA⟩).trans (hm₂.2 ⟨w, hwA⟩).symm
    · intro c hc
      have hcnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
      let m' : ↥(insert u Act) → Fin (RWord.paletteSize d (j + 1)) := fun w =>
        if h : w.1 = u then c else m ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
      refine ⟨m', ?_, by simp [m']⟩
      simp only [extSet, ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun w₁ w₂ hpos hle => ?_, fun v => ?_⟩
      · by_cases h1 : w₁.1 = u <;> by_cases h2 : w₂.1 = u
        · rw [h1, h2, RWord.dist_self] at hpos; omega
        · have hv2 : w₂.1 ∈ Act := (Finset.mem_insert.mp w₂.2).resolve_left h2
          simp only [m', h1, h2, ↓reduceDIte]
          intro hEq; apply hcnot
          have hnb : w₂.1 ∈ nbhd := Finset.mem_filter.mpr
            ⟨hv2, by rw [h1] at hpos; exact hpos, by rw [h1] at hle; exact hle⟩
          exact Finset.mem_image.mpr ⟨⟨w₂.1, hnb⟩, Finset.mem_attach _ _, hEq.symm⟩
        · have hv1 : w₁.1 ∈ Act := (Finset.mem_insert.mp w₁.2).resolve_left h1
          simp only [m', h1, h2, ↓reduceDIte]
          intro hEq; apply hcnot
          have hnb : w₁.1 ∈ nbhd := Finset.mem_filter.mpr
            ⟨hv1, by rw [h2, RWord.dist_symm] at hpos; exact hpos,
                  by rw [h2, RWord.dist_symm] at hle; exact hle⟩
          exact Finset.mem_image.mpr ⟨⟨w₁.1, hnb⟩, Finset.mem_attach _ _, hEq⟩
        · simp only [m', h1, h2, ↓reduceDIte]
          exact hm_prop ⟨w₁.1, (Finset.mem_insert.mp w₁.2).resolve_left h1⟩
            ⟨w₂.1, (Finset.mem_insert.mp w₂.2).resolve_left h2⟩ hpos hle
      · have hne : v.1 ≠ u := fun h => hu_not (h ▸ v.2)
        simp [m', hne]
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin, hused_card]

theorem card_validMarks_insert {Act : Finset (RWord spec.Col)} {u : RWord spec.Col}
    (hu_not : u ∉ Act) (hmax : ∀ z ∈ Act, z.1.length ≤ u.1.length) (j : ℕ) :
    (ValidMarks (d := d) (insert u Act) j).card =
    (RWord.paletteSize d (j + 1) - (markNbhd Act u j).card) * (ValidMarks (d := d) Act j).card := by
  let restr : (↥(insert u Act) → Fin (RWord.paletteSize d (j + 1))) →
      (Act → Fin (RWord.paletteSize d (j + 1))) :=
    fun m' v => m' ⟨v.1, Finset.mem_insert_of_mem v.2⟩
  have hmaps : ∀ m' ∈ ValidMarks (d := d) (insert u Act) j, restr m' ∈ ValidMarks (d := d) Act j := by
    intro m' hm'
    simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
    intro v₁ v₂ hpos hle
    exact hm' ⟨v₁.1, Finset.mem_insert_of_mem v₁.2⟩ ⟨v₂.1, Finset.mem_insert_of_mem v₂.2⟩ hpos hle
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcongr : (∑ m ∈ ValidMarks (d := d) Act j,
      ((ValidMarks (d := d) (insert u Act) j).filter fun m' => restr m' = m).card) =
    ∑ _m ∈ ValidMarks (d := d) Act j, (RWord.paletteSize d (j + 1) - (markNbhd Act u j).card) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hEq : ((ValidMarks (d := d) (insert u Act) j).filter fun m' => restr m' = m) =
        ((ValidMarks (d := d) (insert u Act) j).filter fun m' =>
          ∀ (v : Act), m' ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = m v) := by
      ext m'; simp [restr, funext_iff]
    rw [hEq]; exact card_mark_extensions hu_not hmax j m hm
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_validMarks_step (Act : Finset (RWord spec.Col)) (c : spec.Col) (j : ℕ) :
    (ValidMarks (d := d) (Act.image (RWord.step c)) j).card = (ValidMarks (d := d) Act j).card := by
  refine Finset.card_bij (fun m _ v => m ⟨v.1.step c, Finset.mem_image_of_mem _ v.2⟩) ?_ ?_ ?_
  · intro m hm
    simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    intro u v hpos hle
    exact hm ⟨u.1.step c, Finset.mem_image_of_mem _ u.2⟩ ⟨v.1.step c, Finset.mem_image_of_mem _ v.2⟩
      (by rwa [RWord.dist_step]) (by rwa [RWord.dist_step])
  · intro m₁ _ m₂ _ hEq
    funext ⟨w, hw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact congrFun hEq ⟨v, hv⟩
  · intro m hm
    let m' : (Act.image (RWord.step c)) → Fin (RWord.paletteSize d (j + 1)) := fun w =>
      m ⟨w.1.step c, by
        obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp w.2
        rw [← hvw, RWord.step_invol]; exact hv⟩
    refine ⟨m', ?_, ?_⟩
    · simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      intro u v hpos hle
      exact hm ⟨u.1.step c, _⟩ ⟨v.1.step c, _⟩ (by rwa [RWord.dist_step]) (by rwa [RWord.dist_step])
    · funext v; simp [m']

/-! ### 4. Finite bare assignments, weights, extension, and consistency -/

def ValidBareAssign (S : Finset (RWord spec.Col))
    (f : S → Option {s : spec.StarData // s ∈ B.stars}) : Prop :=
  (∃ hnil : RWord.nil ∈ S, (f ⟨RWord.nil, hnil⟩).isSome) ∧
  (∀ (w : S), w.1 ≠ RWord.nil → (f w).isSome →
    ∃ hp : w.1.parent ∈ S, (f ⟨w.1.parent, hp⟩).isSome) ∧
  (∀ (w : S) (s : {s // s ∈ B.stars}), f w = some s →
    ∀ (c : spec.Col) (hnb : w.1.neighbor c ∈ S),
      match s.1.2 c with
      | Sum.inl () => f ⟨w.1.neighbor c, hnb⟩ = none
      | Sum.inr (t', e) =>
        ∃ s' : {s // s ∈ B.stars}, f ⟨w.1.neighbor c, hnb⟩ = some s' ∧
          s'.1.1 = t' ∧ s'.1.2 c = Sum.inr (s.1.1, e))

abbrev BareAssign (S : Finset (RWord spec.Col)) :=
  {f : S → Option {s : spec.StarData // s ∈ B.stars} // B.ValidBareAssign S f}

def activeSet {S : Finset (RWord spec.Col)} (f : B.BareAssign S) : Finset (RWord spec.Col) :=
  S.filter fun w => ∃ hw : w ∈ S, (f.1 ⟨w, hw⟩).isSome

theorem mem_activeSet {S : Finset (RWord spec.Col)} {f : B.BareAssign S} {w : RWord spec.Col} :
    w ∈ B.activeSet f ↔ ∃ hw : w ∈ S, (f.1 ⟨w, hw⟩).isSome := by
  simp [activeSet]

theorem activeSet_subset {S : Finset (RWord spec.Col)} (f : B.BareAssign S) :
    B.activeSet f ⊆ S := Finset.filter_subset _ _

def starOf {S : Finset (RWord spec.Col)} (f : B.BareAssign S) (w : RWord spec.Col)
    (hw : w ∈ B.activeSet f) : {s : spec.StarData // s ∈ B.stars} :=
  Option.get (f.1 ⟨w, B.activeSet_subset f hw⟩) (B.mem_activeSet.mp hw).2

theorem starOf_spec {S : Finset (RWord spec.Col)} (f : B.BareAssign S) {w : RWord spec.Col}
    (hw : w ∈ B.activeSet f) :
    f.1 ⟨w, B.activeSet_subset f hw⟩ = some (B.starOf f w hw) := by
  simp [starOf]

/-- Extend any valid bare assignment on a finite subtree `S` to an actual `BareTree B.subSpec`. -/
theorem exists_bareTree_of_bareAssign {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    (f : B.BareAssign S) (b : RWord spec.Col → Bool) :
    ∃ bx : BareTree B.subSpec,
      (∀ w (hw : w ∈ S),
        match f.1 ⟨w, hw⟩ with
        | none => (bx.1 w).1 = false
        | some s => (bx.1 w).1 = true ∧ spec.bareStarAt bx.1 w = s.1) ∧
      (∀ w, (bx.1 w).1 = true → (bx.1 w).2.2.2 = b w) := by
  let init : RWord spec.Col → Option (spec.StarData × spec.E) := fun w =>
    if hw : w ∈ S then
      match f.1 ⟨w, hw⟩ with
      | none => none
      | some s =>
        if h0 : w = RWord.nil then some (s.1, default)
        else
          match s.1.2 (lastColor w h0) with
          | Sum.inl () => some (s.1, default)
          | Sum.inr (_, e) => some (s.1, e)
    else none
  obtain ⟨hnil, hnil_some⟩ := f.2.1
  obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hnil_some
  have hroot : init RWord.nil = some (s₀.1, default) := by simp [init, hnil, hs₀]
  have hmem_init : ∀ w st e, init w = some (st, e) → st ∈ B.subSpec.allowedStar := by
    intro w st e h
    by_cases hw : w ∈ S
    · simp only [init, hw, ↓reduceDIte] at h
      cases hfw : f.1 ⟨w, hw⟩ with
      | none => rw [hfw] at h; cases h
      | some s =>
        rw [hfw] at h
        by_cases h0 : w = RWord.nil
        · simp only [h0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ s.2
        · simp only [h0, ↓reduceDIte] at h
          cases hsc : s.1.2 (lastColor w h0) with
          | inl u => cases u; rw [hsc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ s.2
          | inr te => rw [hsc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ s.2
    · simp [init, hw] at h
  have hpar_init : ∀ w st e c, w ≠ RWord.nil → init w = some (st, e) → w.1.getLast? = some c →
      ∃ sPar ePar, init w.parent = some (sPar, ePar) ∧
        sPar.2 c = Sum.inr (st.1, e) ∧ st.2 c = Sum.inr (sPar.1, e) := by
    intro w st e c hw0 hinit hlast
    have hc_eq : lastColor w hw0 = c := Option.some.inj ((lastColor_spec w hw0).symm.trans hlast)
    by_cases hwS : w ∈ S
    · simp only [init, hwS, ↓reduceDIte] at hinit
      cases hfw : f.1 ⟨w, hwS⟩ with
      | none => rw [hfw] at hinit; cases hinit
      | some s =>
        rw [hfw] at hinit
        simp only [hw0, ↓reduceDIte, hc_eq] at hinit
        obtain ⟨hpS, hpsome⟩ := f.2.2.1 ⟨w, hwS⟩ hw0 (by simp [hfw])
        obtain ⟨sPar, hsPar⟩ := Option.isSome_iff_exists.mp hpsome
        have hnb := neighbor_getLast_eq_parent hlast
        have hcompat := f.2.2.2 ⟨w, hwS⟩ s hfw c (hnb.1.symm ▸ hpS)
        cases hsc : s.1.2 c with
        | inl u =>
          cases u; rw [hsc] at hcompat
          have : f.1 ⟨w.parent, hpS⟩ = none := by convert hcompat using 2; exact Subtype.ext hnb.1.symm
          rw [hsPar] at this; cases this
        | inr te =>
          rcases te with ⟨tPar, ePar⟩
          rw [hsc] at hinit hcompat
          simp only [Option.some.injEq, Prod.mk.injEq] at hinit
          rcases hinit with ⟨rfl, rfl⟩
          rcases hcompat with ⟨s', hs', ht', hs'c⟩
          have hs'_eq : s' = sPar := by
            have h1 : f.1 ⟨w.parent, hpS⟩ = some s' := by convert hs' using 2; exact Subtype.ext hnb.1.symm
            rw [hsPar] at h1; exact (Option.some.inj h1).symm
          subst s'
          have hinit_par : ∃ e0, init w.parent = some (sPar.1, e0) := by
            simp only [init, hpS, ↓reduceDIte, hsPar]
            split_ifs with hp0
            · exact ⟨default, rfl⟩
            · cases sPar.1.2 (lastColor w.parent hp0) with
              | inl _ => exact ⟨default, rfl⟩
              | inr p => exact ⟨p.2, rfl⟩
          obtain ⟨e0, he0⟩ := hinit_par
          exact ⟨sPar.1, e0, he0, hs'c, ht' ▸ hsc⟩
    · simp [init, hwS] at hinit
  obtain ⟨bx, hbx_init, hbx_bits⟩ :=
    B.subSpec.exists_bareTree_extending init s₀.1 hroot hmem_init hpar_init b
  refine ⟨bx, fun w hwS => ?_, hbx_bits⟩
  cases hfw : f.1 ⟨w, hwS⟩ with
  | some s =>
    have hinit_w : ∃ e0, init w = some (s.1, e0) := by
      simp only [init, hwS, ↓reduceDIte, hfw]
      split_ifs with hw0
      · exact ⟨default, rfl⟩
      · cases s.1.2 (lastColor w hw0) with
        | inl _ => exact ⟨default, rfl⟩
        | inr p => exact ⟨p.2, rfl⟩
    obtain ⟨e0, he0⟩ := hinit_w
    have h := hbx_init w s.1 e0 he0
    exact ⟨h.1, h.2.1⟩
  | none =>
    by_contra htrue
    have hpres : (bx.1 w).1 = true := by cases h : (bx.1 w).1 <;> simp_all
    have hno : ∀ (u : RWord spec.Col) (huS : u ∈ S), f.1 ⟨u, huS⟩ = none → (bx.1 u).1 = true → False := by
      intro u
      induction hu_len : u.1.length generalizing u with
      | zero =>
        intro huS hfu _
        have hu0 : u = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hu_len)
        subst hu0; rw [hs₀] at hfu; cases hfu
      | succ k ih =>
        intro huS hfu hupres
        have hu0 : u ≠ RWord.nil := fun h => by rw [h] at hu_len; simp [RWord.nil] at hu_len
        have hpS : u.parent ∈ S := hS.2 u huS hu0
        have hp_pres : (bx.1 u.parent).1 = true := bx.2.2.2.1 u hu0 hupres
        cases hfp : f.1 ⟨u.parent, hpS⟩ with
        | none => exact ih u.parent (by rw [RWord.parent_length, hu_len]; simp) hpS hfp hp_pres
        | some sPar =>
          have hinit_p : ∃ e0, init u.parent = some (sPar.1, e0) := by
            simp only [init, hpS, ↓reduceDIte, hfp]
            split_ifs with hp0
            · exact ⟨default, rfl⟩
            · cases sPar.1.2 (lastColor u.parent hp0) with
              | inl _ => exact ⟨default, rfl⟩
              | inr p => exact ⟨p.2, rfl⟩
          obtain ⟨e0, he0⟩ := hinit_p
          have hstar_p : spec.bareStarAt bx.1 u.parent = sPar.1 := (hbx_init u.parent sPar.1 e0 he0).2.1
          let c := lastColor u hu0
          have hnb := neighbor_getLast_eq_parent (lastColor_spec u hu0)
          have hcompat := f.2.2.2 ⟨u.parent, hpS⟩ sPar hfp c (hnb.2.symm ▸ huS)
          have hright : ((sPar.1).2 c).isRight = true := by
            rw [← hstar_p]
            change (if (bx.1 (u.parent.neighbor c)).1 = true then Sum.inr _ else Sum.inl ()).isRight = true
            rw [hnb.2]; simp [hupres]
          cases hsc : sPar.1.2 c with
          | inl _ => simp [hsc] at hright
          | inr te =>
            rw [hsc] at hcompat
            rcases hcompat with ⟨s', hs', _, _⟩
            have h1 : f.1 ⟨u, huS⟩ = some s' := by convert hs' using 2; exact Subtype.ext hnb.2.symm
            rw [hfu] at h1; cases h1
    exact hno w hwS hfw hpres

theorem exists_fullTree_of_bareAssign {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    (f : B.BareAssign S) (bits0 : RWord spec.Col → ℕ → Bool)
    (dm0 : (j : ℕ) → RWord spec.Col → Fin (RWord.paletteSize d (j + 1)))
    (hdm0 : ∀ (j : ℕ) (u v : RWord spec.Col), u ∈ B.activeSet f → v ∈ B.activeSet f →
      0 < RWord.dist u v → RWord.dist u v ≤ j + 1 → dm0 j u ≠ dm0 j v) :
    ∃ x : FullTree spec, x ∈ B.Supp ∧
      (∀ w (hw : w ∈ S),
        match f.1 ⟨w, hw⟩ with
        | none => (x.1.1 w).1 = false
        | some s => (x.1.1 w).1 = true ∧ spec.bareStarAt x.1.1 w = s.1) ∧
      (∀ w ∈ B.activeSet f, x.1.2.1 w = bits0 w) ∧
      (∀ w ∈ B.activeSet f, ∀ j, x.1.2.2 w j = dm0 j w) := by
  obtain ⟨bx, hbx_match, hbx_bits⟩ := B.exists_bareTree_of_bareAssign hS f (fun w => bits0 w 0)
  obtain ⟨fx, hfg, hfx_bits, hfx_dm⟩ :=
    B.subSpec.exists_fullTree_over_bareTree_extending bx (B.activeSet f) bits0
      (fun w hw => (hbx_bits w hw).symm) dm0
      (fun j u v hu hv _ _ hpos hle => hdm0 j u v hu hv hpos hle)
  have hfx_raw : fx.1.1 = bx.1 := congrArg Subtype.val hfg
  let x : FullTree spec := ⟨fx.1,
    ⟨⟨fx.2.1.1, fx.2.1.2.1, fx.2.1.2.2.1, fx.2.1.2.2.2.1,
      fun w hw => B.allowed _ (fx.2.1.2.2.2.2 w hw)⟩, fx.2.2⟩⟩
  refine ⟨x, fun w hw => fx.2.1.2.2.2.2 w hw, fun w hwS => ?_, fun w hwA => ?_, fun w hwA j => ?_⟩
  · have h := hbx_match w hwS
    cases hfw : f.1 ⟨w, hwS⟩ with
    | none => rw [hfw] at h; exact hfx_raw.symm ▸ h
    | some s => rw [hfw] at h; exact ⟨hfx_raw.symm ▸ h.1, hfx_raw.symm ▸ h.2⟩
  · have hwS : w ∈ S := B.activeSet_subset f hwA
    have h := hbx_match w hwS
    rw [B.starOf_spec f hwA] at h
    exact hfx_bits w h.1
  · have hwS : w ∈ S := B.activeSet_subset f hwA
    have h := hbx_match w hwS
    rw [B.starOf_spec f hwA] at h
    exact hfx_dm w hwA h.1 j

theorem validMarks_pos_of_bareAssign {S : Finset (RWord spec.Col)} (hS : IsFinSubtree S)
    (f : B.BareAssign S) (j : ℕ) :
    0 < (ValidMarks (d := d) (B.activeSet f) j).card := by
  obtain ⟨bx, hbx_match, hbx_bits⟩ := B.exists_bareTree_of_bareAssign hS f (fun _ => false)
  obtain ⟨fx, hfg, _⟩ := B.subSpec.exists_fullTree_over_bareTree bx (fun _ _ => false)
    (fun w hw => (hbx_bits w hw).symm)
  have hfx_raw : fx.1.1 = bx.1 := congrArg Subtype.val hfg
  refine Finset.card_pos.mpr ⟨fun w => fx.1.2.2 w.1 j, ?_⟩
  simp only [ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
  intro u v hpos hle
  have hu : (fx.1.1 u.1).1 = true := by
    have h := hbx_match u.1 (B.activeSet_subset f u.2); rw [B.starOf_spec f u.2] at h; exact hfx_raw.symm ▸ h.1
  have hv : (fx.1.1 v.1).1 = true := by
    have h := hbx_match v.1 (B.activeSet_subset f v.2); rw [B.starOf_spec f v.2] at h; exact hfx_raw.symm ▸ h.1
  exact fx.2.2.2.2 u.1 v.1 j hu hv hpos hle

/-- Bare-tree mass of a valid bare assignment `f` on `S`: product of star weights divided by
product of edge slot masses. -/
def edgeMassOf {S : Finset (RWord spec.Col)} (f : B.BareAssign S) (w : RWord spec.Col) : ℚ :=
  if hw : w ∈ B.activeSet f then
    if hw0 : w = RWord.nil then 1
    else
      let c := lastColor w hw0
      let s := B.starOf f w hw
      match s.1.2 c with
      | Sum.inl () => 1
      | Sum.inr (tPar, e) => slotMass spec B.stars B.wStar s.1.1 c tPar e
  else 1

theorem edgeMassOf_pos {S : Finset (RWord spec.Col)} (f : B.BareAssign S) (w : RWord spec.Col) :
    0 < B.edgeMassOf f w := by
  unfold edgeMassOf
  by_cases hw : w ∈ B.activeSet f
  · simp only [hw, ↓reduceDIte]
    by_cases hw0 : w = RWord.nil
    · simp only [hw0, ↓reduceDIte]; exact zero_lt_one
    · simp only [hw0, ↓reduceDIte]
      generalize hsc : (B.starOf f w hw).1.2 (lastColor w hw0) = val
      cases val with
      | inl u => cases u; exact zero_lt_one
      | inr te => exact B.slotMass_pos_of_mem (B.starOf f w hw).2 hsc
  · simp only [hw, ↓reduceDIte]; exact zero_lt_one

def bareMass {S : Finset (RWord spec.Col)} (f : B.BareAssign S) : ℚ :=
  (∏ w ∈ (B.activeSet f).attach, B.wStar (B.starOf f w.1 w.2).1) /
  (∏ w ∈ (B.activeSet f).erase RWord.nil, B.edgeMassOf f w)

theorem bareMass_pos {S : Finset (RWord spec.Col)} (f : B.BareAssign S) :
    0 < B.bareMass f :=
  div_pos (Finset.prod_pos fun w _ => B.wStar_pos _ (B.starOf f w.1 w.2).2)
    (Finset.prod_pos fun w _ => B.edgeMassOf_pos f w)

/-- Restrict a bare assignment from `S₂` to a subset `S₁ ⊆ S₂` (`IsFinSubtree S₁`). -/
def restrictBare {S₁ S₂ : Finset (RWord spec.Col)} (hS₁ : IsFinSubtree S₁) (hsub : S₁ ⊆ S₂)
    (f : B.BareAssign S₂) : B.BareAssign S₁ :=
  ⟨fun w => f.1 ⟨w.1, hsub w.2⟩, by
    refine ⟨⟨hS₁.1, by
      obtain ⟨hnil₂, hsome⟩ := f.2.1; exact hsome⟩, fun w hw0 hsome => ?_, fun w s hfw c hnb => ?_⟩
    · have hp₁ : w.1.parent ∈ S₁ := hS₁.2 w.1 w.2 hw0
      obtain ⟨hp₂, hpsome⟩ := f.2.2.1 ⟨w.1, hsub w.2⟩ hw0 hsome
      exact ⟨hp₁, hpsome⟩
    · exact f.2.2.2 ⟨w.1, hsub w.2⟩ s hfw c (hsub hnb)⟩

end BalancedStars
end TreeMarkov
end Paper3
