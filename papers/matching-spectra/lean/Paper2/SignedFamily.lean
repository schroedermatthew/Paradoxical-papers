import Mathlib.Basic.Finite.Sum
import Paper2.Adjoin

/-!
# The signed matchings in §7.2

Orient each pair from the left to the right. A zero discrepancy gives
an ordinary map. A nonzero discrepancy can be concentrated at any
specified point in the source. Add the maps successively to the current
forest, keeping the old maps and all earlier choices fixed.
-/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph
open Named Cells Filling

variable {V I J K : Type*} [TopologicalSpace V]

/-- The result records names before the final coloring. A single name
may be split among several colors in §7.3. -/
structure SignedExtension (G : Graph V I) (H : Graph V (I ⊕ J))
    (μ : K → Set V → ℚ) (A B : J → Set V) (p : J → V) (w : J → K → ℚ) : Prop where
  acyclic : H.graph.IsAcyclic
  left : H.left = G.left
  old : ∀ i, H.active (.inl i) = G.active i
  oldTurn : ∀ i, H.turn (.inl i) = G.turn i
  source : ∀ j, H.active (.inr j) ∩ H.left = A j
  target : ∀ j, H.active (.inr j) ∩ H.leftᶜ = B j
  image : ∀ j, H.turn (.inr j) '' A j = B j
  law : ∀ j U, IsClopen U → U ⊆ A j → ∀ k,
    μ k U - μ k (H.turn (.inr j) '' U) = if p j ∈ U then w j k else 0

namespace SignedExtension

/-- Restrict and rename a palette, allowing vacant names. -/
private def select (G : Graph V I) (name : J → Option I)
    (hinj : ∀ j l i, name j = some i → name l = some i → j = l) : Graph V J where
  left := G.left
  left_clopen := G.left_clopen
  active j := (name j).elim ∅ G.active
  clopen j := by cases name j with
    | none => exact isClopen_empty
    | some i => exact G.clopen i
  turn j := (name j).elim (Homeomorph.refl V) G.turn
  invol j := by cases name j with
    | none => exact fun _ => rfl
    | some i => exact G.invol i
  stays j := by cases name j with
    | none => exact fun _ h => h
    | some i => exact G.stays i
  changes j := by cases name j with
    | none => exact fun _ h => False.elim h
    | some i => exact G.changes i
  unique := by
    intro x j l hj hl he
    cases ej : name j with
    | none => rw [ej] at hj; exact False.elim hj
    | some i =>
      cases el : name l with
      | none => rw [el] at hl; exact False.elim hl
      | some k =>
        rw [ej] at hj he
        rw [el] at hl he
        have eq := G.unique x i k hj hl he
        exact hinj j l k (eq ▸ ej) el

private theorem select_le (G : Graph V I) (name : J → Option I)
    (hinj : ∀ j l i, name j = some i → name l = some i → j = l) :
    (select G name hinj).graph ≤ G.graph := by
  rintro x y ⟨j, hj, he⟩
  change x ∈ (name j).elim ∅ G.active at hj
  change ((name j).elim (Homeomorph.refl V) G.turn) x = y at he
  cases h : name j with
  | none => rw [h] at hj; exact False.elim hj
  | some i =>
    rw [h] at hj he
    exact ⟨i, hj, he⟩

private def rename (k i : I) : Option (Option I) := some (if i = k then none else some i)

private theorem rename_inj (k j l : I) (i : Option I) (hj : rename k j = some i)
    (hl : rename k l = some i) : j = l := by
  have e := Option.some.inj (hj.trans hl.symm)
  clear hj hl
  by_cases h : j = k <;> by_cases h' : l = k <;> simp_all

variable {μ : K → Set V → ℚ} {A B : Set V} {p : V} {w : K → ℚ}

private theorem equation (f : A ≃ₜ B)
    (law : ∀ U, IsClopen U → ∀ i, value (μ i) A U - value (μ i) B (f '' U) =
      if p ∈ Subtype.val '' U then w i else 0)
    (U : Set V) (hu : IsClopen U) (hs : U ⊆ A) (k : K) :
    μ k U - μ k (exchange f '' U) = if p ∈ U then w k else 0 := by
  let D := (Subtype.val : A → V) ⁻¹' U
  have hD : Subtype.val '' D = U := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_eq_self_of_subset_left hs]
  have he : exchange f '' U = Subtype.val '' (f '' D) := by
    rw [← hD, Set.image_image, Set.image_image]
    exact congrArg (fun g : A → V => g '' D) (funext (from_left f))
  have h := law D (hu.preimage continuous_subtypeVal) k
  unfold value at h
  rwa [hD, ← he] at h

variable [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V] [Finite I]

private theorem add_one (G : Graph V I) (j : I) (hj : G.active j = ∅)
    (hg : G.graph.IsAcyclic) (hμ : ∀ k, ClopenCharge (μ k)) (hf : Fills μ)
    (ha : IsClopen A) (hb : IsClopen B) (hl : A ⊆ G.left) (hr : B ⊆ G.leftᶜ)
    (hne : A.Nonempty ↔ B.Nonempty) (hp : w ≠ 0 → p ∈ A)
    (he : ∀ k, μ k A - μ k B = w k) :
    ∃ H : Graph V I, H.graph.IsAcyclic ∧ H.left = G.left ∧
      (∀ i, i ≠ j → H.active i = G.active i ∧ H.turn i = G.turn i) ∧
      H.active j = A ∪ B ∧ H.turn j '' A = B ∧
      ∀ U, IsClopen U → U ⊆ A → ∀ k,
        μ k U - μ k (H.turn j '' U) = if p ∈ U then w k else 0 := by
  by_cases hn : A.Nonempty
  · have : Nonempty A := hn.to_subtype
    have : Nonempty B := (hne.mp hn).to_subtype
    have hd : Disjoint A B := Set.disjoint_left.mpr fun _ a b => hr b (hl a)
    let x : A := if hx : p ∈ A then ⟨p,hx⟩ else ⟨hn.choose, hn.choose_spec⟩
    obtain ⟨f, safe, law⟩ := exceptional (G := ofGraph G) hg ha hb hd
      (fun k => charge_value (hμ k) ha) (fun k => charge_value (hμ k) hb)
      (fills_value hf ha) (fills_value hf hb) x w (fun k => by simpa using he k)
    have cross (u : A) : (f.map u).val ∈ G.left ↔ u.val ∉ G.left :=
      iff_of_false (hr (f.map u).property) (not_not.mpr (hl u.property))
    let M := adjoinGraph ha hb hd safe cross
    refine ⟨select M (rename j) (rename_inj j),
      (adjoinGraph_acyclic ha hb hd safe cross).anti (select_le _ _ _), rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [select, rename, hi]
      exact ⟨rfl,rfl⟩
    · simp [select, rename]
      rfl
    · simp [select, rename]
      change exchange f.map '' A = B
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [from_left _ ⟨u,hu⟩]
        exact (f.map ⟨u,hu⟩).property
      · intro hv
        refine ⟨_, (f.map.symm ⟨v,hv⟩).property, ?_⟩
        rw [from_left, f.map.apply_symm_apply]
    · simp only [select, rename, Option.elim_some]
      apply equation f.map
      intro D hD k
      rw [law D hD k]
      by_cases hw : w = 0
      · simp [hw]
      · have hxp : x.val = p := by simp [x, hp hw]
        rw [← hxp]
        simp
  · have hA := Set.not_nonempty_iff_eq_empty.mp hn
    have hB := Set.not_nonempty_iff_eq_empty.mp (mt hne.mpr hn)
    refine ⟨G, hg, rfl, fun _ _ => ⟨rfl,rfl⟩, by simp [hj,hA,hB], by simp [hA,hB], ?_⟩
    intro U _ hu k
    have hU : U = ∅ := Set.eq_empty_of_subset_empty (hA ▸ hu)
    simp [hU]

end SignedExtension
open SignedExtension

/-- Choose a finite family of ordinary and exceptional maps at once.
A zero vector requires no distinguished point in its source. Empty
pairs are allowed as long as both ends are empty. -/
theorem adjoin_signed_family [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
    [Finite I] [Finite J] (G : Graph V I) (hg : G.graph.IsAcyclic)
    {μ : K → Set V → ℚ} (hμ : ∀ k, ClopenCharge (μ k)) (hf : Fills μ)
    (A B : J → Set V) (p : J → V) (w : J → K → ℚ)
    (ha : ∀ j, IsClopen (A j)) (hb : ∀ j, IsClopen (B j))
    (hl : ∀ j, A j ⊆ G.left) (hr : ∀ j, B j ⊆ G.leftᶜ)
    (hne : ∀ j, (A j).Nonempty ↔ (B j).Nonempty)
    (hp : ∀ j, w j ≠ 0 → p j ∈ A j)
    (he : ∀ j k, μ k (A j) - μ k (B j) = w j k) :
    ∃ H : Graph V (I ⊕ J), SignedExtension G H μ A B p w := by
  let := Fintype.ofFinite J
  have build (S : Finset J) :
      ∃ H : Graph V (I ⊕ J), H.graph.IsAcyclic ∧ H.left = G.left ∧
        (∀ i, H.active (.inl i) = G.active i ∧ H.turn (.inl i) = G.turn i) ∧
        (∀ j ∈ S, H.active (.inr j) = A j ∪ B j ∧ H.turn (.inr j) '' A j = B j ∧
          ∀ U, IsClopen U → U ⊆ A j → ∀ k,
            μ k U - μ k (H.turn (.inr j) '' U) = if p j ∈ U then w j k else 0) ∧
        (∀ j ∉ S, H.active (.inr j) = ∅) := by
    induction S using Finset.induction_on with
    | empty =>
      let name : I ⊕ J → Option I := Sum.elim some fun _ => none
      have hi : ∀ j l i, name j = some i → name l = some i → j = l := by
        rintro (u | u) (v | v) i <;> simp [name]
        grind
      exact ⟨select G name hi, hg.anti (select_le _ _ _), rfl, fun _ => ⟨rfl,rfl⟩,
        by simp, fun _ _ => rfl⟩
    | @insert j S hj ih =>
      obtain ⟨H,hH,hleft,hold,hfilled,hempty⟩ := ih
      obtain ⟨L,hL,hle,hkeep,hnew,hmap,hlaw⟩ :=
        add_one H (.inr j) (hempty j hj) hH hμ hf (ha j) (hb j)
          (by rw [hleft]; exact hl j) (by rw [hleft]; exact hr j) (hne j) (hp j) (he j)
      refine ⟨L, hL, hle.trans hleft, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨h₁,h₂⟩ := hkeep (.inl i) (by simp)
        exact ⟨h₁.trans (hold i).1,h₂.trans (hold i).2⟩
      · intro l h
        rcases Finset.mem_insert.mp h with rfl | hm
        · exact ⟨hnew,hmap,hlaw⟩
        have hn : (Sum.inr l : I ⊕ J) ≠ .inr j := fun e => hj (Sum.inr.inj e ▸ hm)
        rw [(hkeep _ hn).1, (hkeep _ hn).2]
        exact hfilled l hm
      · intro l h
        have hn : (Sum.inr l : I ⊕ J) ≠ .inr j :=
          fun e => h (Finset.mem_insert.mpr (.inl (Sum.inr.inj e)))
        exact (hkeep _ hn).1.trans (hempty l (fun m => h (Finset.mem_insert_of_mem m)))
  obtain ⟨H, hH, heq, hold, hnew, _⟩ := build Finset.univ
  have hj j := hnew j (Finset.mem_univ j)
  refine ⟨H, hH, heq, fun i => (hold i).1, fun i => (hold i).2, ?_, ?_,
    fun j => (hj j).2.1, fun j => (hj j).2.2⟩
  · intro j
    rw [(hj j).1, heq]
    ext x
    exact ⟨fun hx => hx.1.resolve_right (fun hm => hr j hm hx.2),
      fun hx => ⟨.inl hx, hl j hx⟩⟩
  · intro j
    rw [(hj j).1, heq]
    ext x
    exact ⟨fun hx => hx.1.resolve_left (fun hm => hx.2 (hl j hm)),
      fun hx => ⟨.inr hx, hr j hx⟩⟩

section Recolor

variable [T2Space V] [Finite I]

/-- Restrict a new color to the places where it follows each old name.
The finite disjoint cover by closed equalizers makes these places clopen. -/
theorem charge_of_named_pieces (G : Graph V I) {μ : Set V → ℚ}
    (hμ : ClopenCharge μ) (f : V ≃ₜ V) (U : Set V) (hu : IsClopen U)
    (hcov : ∀ x ∈ U, G.graph.Adj x (f x))
    (hpres : ∀ i D, IsClopen D → D ⊆ U → D ⊆ G.active i →
      Set.EqOn (G.turn i) f D → μ D = μ (G.turn i '' D)) :
    μ U = μ (f '' U) := by
  let := Fintype.ofFinite I
  let E (i : I) := G.active i ∩ {x | G.turn i x = f x}
  have closed (i) : IsClosed (E i) :=
    (G.clopen i).1.inter (isClosed_eq (G.turn i).continuous f.continuous)
  have step (s : Finset I) (D : Set V) (hd : IsClopen D)
      (hs : D ⊆ U) (hc : ∀ x ∈ D, ∃ i ∈ s, x ∈ E i) : μ D = μ (f '' D) := by
    induction s using Finset.induction_on generalizing D with
    | empty =>
      have he : D = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨i, hi, _⟩ := hc x hx
        exact Finset.notMem_empty i hi
      rw [he, Set.image_empty]
    | @insert i s hi ih =>
      let A := D ∩ E i
      have ha : IsClopen A := by
        refine ⟨hd.1.inter (closed i), ?_⟩
        have he : A = D \ ⋃ j ∈ s, E j := by
          ext x
          constructor
          · rintro ⟨hx, ha, he⟩
            refine ⟨hx, fun h => ?_⟩
            obtain ⟨j,hj,haj,hej⟩ := Set.mem_iUnion₂.mp h
            exact hi (G.unique x i j ha haj (he.trans hej.symm) ▸ hj)
          · rintro ⟨hx, hn⟩
            obtain ⟨j,hj,hm⟩ := hc x hx
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact ⟨hx,hm⟩
            exact (hn (Set.mem_iUnion₂.mpr ⟨j,hj,hm⟩)).elim
        rw [he]
        exact hd.2.sdiff (isClosed_biUnion_finset fun j _ => closed j)
      have hang : Set.EqOn (G.turn i) f A := fun _ hx => hx.2.2
      have he : μ A = μ (f '' A) := by
        rw [← Set.EqOn.image_eq hang]
        exact hpres i A ha (Set.inter_subset_left.trans hs) (fun _ hx => hx.2.1) hang
      have hrest : μ (D \ A) = μ (f '' (D \ A)) := by
        refine ih _ (hd.diff ha) (Set.sdiff_subset.trans hs) ?_
        intro x hx
        obtain ⟨j,hj,hm⟩ := hc x hx.1
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hx.2 ⟨hx.1,hm⟩).elim
        · exact ⟨j,hj,hm⟩
      have him (C : Set V) (h : IsClopen C) : IsClopen (f '' C) :=
        ⟨f.isClosedMap _ h.1, f.isOpenMap _ h.2⟩
      rw [← hμ D A hd ha, ← hμ _ _ (him D hd) (him A ha),
        ← Set.image_inter f.injective, ← Set.image_sdiff f.injective,
        Set.inter_eq_self_of_subset_right (show A ⊆ D from Set.inter_subset_left), he, hrest]
  apply step Finset.univ U hu Set.Subset.rfl
  intro x hx
  obtain ⟨i,hi,he⟩ := hcov x hx
  exact ⟨i, Finset.mem_univ i, hi, he⟩

end Recolor

/-- After recoloring, it suffices to track the pieces containing the
specified points. Away from these pieces the final color preserves the
charge, even if it uses different names on different clopens. -/
theorem SignedExtension.chargeLaw {C β : Type*} [T2Space V] [Finite I] [Finite J]
    [Fintype β] {G : Graph V I} {H : Graph V (I ⊕ J)}
    {μ : K → Set V → ℚ} {A B : J → Set V} {p : J → V} {w : J → K → ℚ}
    (extn : SignedExtension G H μ A B p w) (L : Graph V C)
    (hl : L.left = H.left) (hsub : L.graph ≤ H.graph)
    {d : ℕ} {g : β → ℕ} (n : (β → ℕ) → J)
    (c : (β → ℕ) → C) (P : (β → ℕ) → Set V)
    (hn : ∀ z ≤ g, ∀ u ≤ g, n z = n u → z = u)
    (hP : ∀ z ≤ g, IsClopen (P z) ∧ p (n z) ∈ P z ∧ P z ⊆ A (n z))
    (hmatch : ∀ z ≤ g, P z ⊆ L.active (c z) ∧
      Set.EqOn (H.turn (.inr (n z))) (L.turn (c z)) (P z))
    (hcoord : ∀ F : Fin d → β → ℕ, ∑ r, F r = g → ∃ k : K,
      Invariant G.pairs (μ k) ∧ μ k G.left - μ k G.leftᶜ = 1 ∧
      (∀ z ≤ g, w (n z) k = occurrences F z) ∧
      ∀ j, w j k ≠ 0 → ∃ z ≤ g, n z = j) :
    L.ChargeLaw d g c (fun z => p (n z)) := by
  have src (z) (hz : z ≤ g) : P z ⊆ H.active (.inr (n z)) ∩ H.left := by
    rw [extn.source]
    exact (hP z hz).2.2
  apply ChargeLaw.of_exceptions c _ P
  · intro z hz
    refine ⟨(hP z hz).1, (hP z hz).2.1, fun x hx => ⟨?_, (hmatch z hz).1 hx⟩⟩
    rw [hl]
    exact (src z hz hx).2
  · intro z hz u hu hcu hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have he := (hmatch z hz).2 hx
    rw [hcu] at he
    have hq := H.unique x _ _ (src z hz hx).1 (src u hu hy).1
      (he.trans ((hmatch u hu).2 hy).symm)
    exact hne (hn z hz u hu (Sum.inr.inj hq))
  · intro F hF
    obtain ⟨k, hμ, htotal, hw, honly⟩ := hcoord F hF
    refine ⟨μ k, hμ.1, by rwa [hl, extn.left], ?_, ?_⟩
    · intro z hz U hu hs
      have hEq : Set.EqOn (H.turn (.inr (n z))) (L.turn (c z)) U :=
        fun _ hx => (hmatch z hz).2 (hs hx)
      rw [← hEq.image_eq, extn.law _ U hu (hs.trans (hP z hz).2.2), hw z hz]
    · intro i U hu hs haway
      apply H.charge_of_named_pieces hμ.1 (L.turn i) U hu
      · exact fun x hx => hsub (show L.graph.Adj x _ from ⟨i, (hs hx).1, rfl⟩)
      rintro (j | j) D hd hdu ha he
      · rw [extn.old] at ha
        rw [extn.oldTurn]
        apply hμ.2 (D, G.turn j '' D)
        refine ⟨j, hd, fun x hx => ⟨ha hx, ?_⟩, rfl⟩
        rw [← extn.left, ← hl]
        exact (hs (hdu hx)).2
      · have hD : D ⊆ A j := by
          rw [← extn.source, ← hl]
          exact fun _ hx => ⟨ha hx, (hs (hdu hx)).2⟩
        apply sub_eq_zero.mp
        rw [extn.law j D hd hD]
        by_cases hw' : w j k = 0
        · simp [hw']
        apply ite_eq_right
        intro hx
        obtain ⟨z,hz,rfl⟩ := honly j hw'
        have hp := (hP z hz).2.1
        have hc := L.unique _ (c z) i ((hmatch z hz).1 hp) (hs (hdu hx)).1
          (((hmatch z hz).2 hp).symm.trans (he hx))
        exact Set.disjoint_left.mp (haway z hz hc) (hdu hx) hp

end Paper2.Graph
