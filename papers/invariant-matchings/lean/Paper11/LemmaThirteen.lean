import Paper11.StageTwo

/-!
# Paper 11: Lemma 13 for one cell (Section 7.3)

The construction in `StageTwo` treats all cells together. Here is the lemma as it is printed: for one cell `(c, z)`, for the part of a copy of `S` over `A_e` and for a copy of the terminals
of the forest `i`. The space `P × Q_0(c, z)` is written with the factors exchanged.
-/

namespace Paper11

open Set Function Filter Topology Paper3 PartialForests BlockTreeSpec Charges TopologicalSpace

/-! ### Fans over a clopen part -/

namespace Fan

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] (F : Fan X E)

open Classical in
/-- The part of a fan over a nonempty clopen set of points at infinity. -/
noncomputable def part (C : Set E) (hC : IsClopen C) [Nonempty C] : Fan X C where
  whole := F.over C
  sl n := F.lift C n
  inf e := F.inf e.1
  ret x := if h : F.ret x ∈ C then ⟨F.ret x, h⟩ else Classical.arbitrary C
  isClopen_whole := F.isClopen_over hC
  isClopen_sl n := F.isClopen_lift hC n
  sl_subset n _ hx := ⟨F.sl_subset n hx.1, hx.2⟩
  sl_disjoint i j hij := (F.sl_disjoint hij).mono inter_subset_left inter_subset_left
  inf_mem e := ⟨F.inf_mem e.1, by rw [mem_preimage, F.ret_inf]; exact e.2⟩
  inf_notMem e n h := F.inf_notMem e.1 n h.1
  cover x hx := by
    rcases F.cover x hx.1 with ⟨e, rfl⟩ | ⟨n, hn⟩
    · have h := hx.2
      rw [mem_preimage, F.ret_inf] at h
      exact Or.inl ⟨⟨e, h⟩, rfl⟩
    · exact Or.inr ⟨n, hn, hx.2⟩
  cont_inf := F.cont_inf.comp continuous_subtypeVal
  cont_ret := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : F.over C => (⟨F.ret x.1, x.2.2⟩ : C) := (continuousOn_iff_continuous_domRestrict.1 (F.cont_ret.mono inter_subset_left)).subtype_mk _
    exact h1.congr fun x => (dite_eq_left x.2.2).symm
  ret_inf e := by
    have h : F.ret (F.inf e.1) ∈ C := by rw [F.ret_inf]; exact e.2
    exact (dite_eq_left h).trans (Subtype.ext (F.ret_inf e.1))
  tail U hU := by
    filter_upwards [F.tail U hU] with n hn x hx
    rw [dite_eq_left (show F.ret x ∈ C from hx.2)]
    exact hn x hx.1

variable {C : Set E} {hC : IsClopen C} [Nonempty C]

theorem part_ret {x : X} (h : F.ret x ∈ C) : (F.part C hC).ret x = ⟨F.ret x, h⟩ := dite_eq_left h

theorem part_lift (V : Set C) (n : ℕ) : (F.part C hC).lift V n = F.lift (Subtype.val '' V) n := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [mem_preimage, F.part_ret h2] at h3
    exact ⟨h1, _, h3, rfl⟩
  · rintro ⟨h1, v, h2, h3⟩
    have h4 : F.ret x ∈ C := h3 ▸ v.2
    refine ⟨⟨h1, h4⟩, ?_⟩
    rw [mem_preimage, F.part_ret h4, show (⟨F.ret x, h4⟩ : C) = v from Subtype.ext h3.symm]
    exact h2

theorem part_over (V : Set C) : (F.part C hC).over V = F.over (Subtype.val '' V) := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [mem_preimage, F.part_ret h2] at h3
    exact ⟨h1, _, h3, rfl⟩
  · rintro ⟨h1, v, h2, h3⟩
    have h4 : F.ret x ∈ C := h3 ▸ v.2
    refine ⟨⟨h1, h4⟩, ?_⟩
    rw [mem_preimage, F.part_ret h4, show (⟨F.ret x, h4⟩ : C) = v from Subtype.ext h3.symm]
    exact h2

/-- Swaps of the slices follow `g` exactly when the image of the lift of a clopen set is the lift of its image for all large indices. -/
theorem follows_iff {E' : Type*} [TopologicalSpace E'] {F : Fan X E} {F' : Fan X E'} {g : E ≃ₜ E'} {θ : ℕ → X → X} (hθ : ∀ n, IsSwap (F.sl n) (F'.sl n) (θ n)) :
    Follows F F' g θ ↔ ∀ V : Set E, IsClopen V → ∀ᶠ n in atTop, θ n '' F.lift V n = F'.lift (g '' V) n := by
  have hmem : ∀ (V : Set E) (e : E), g e ∈ g '' V ↔ e ∈ V := fun V e => g.injective.mem_set_image
  constructor
  · intro h V hV
    filter_upwards [h (g '' V) ⟨g.isClosedMap _ hV.1, g.isOpenMap _ hV.2⟩] with n hn
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hθ n).left x h1, (hn x h1).2 ((hmem _ _).2 h2)⟩
    · rintro ⟨h1, h2⟩
      have h3 := (hθ n).right y h1
      refine ⟨θ n y, ⟨h3, ?_⟩, (hθ n).invol y⟩
      have h4 := hn _ h3
      rw [(hθ n).invol] at h4
      exact (hmem _ _).1 (h4.1 h2)
  · intro h W hW
    filter_upwards [h (g ⁻¹' W) (hW.preimage g.continuous)] with n hn x hx
    rw [image_preimage_eq W g.surjective] at hn
    have h1 : θ n x ∈ F'.lift W n ↔ F'.ret (θ n x) ∈ W := and_iff_right ((hθ n).left x hx)
    have h2 : x ∈ F.lift (g ⁻¹' W) n ↔ g (F.ret x) ∈ W := and_iff_right hx
    rw [← h1, ← h2, ← hn]
    constructor
    · rintro ⟨x', hx', h3⟩
      have h4 := congrArg (θ n) h3
      rw [(hθ n).invol, (hθ n).invol] at h4
      rwa [← h4]
    · exact fun h3 => ⟨x, h3, rfl⟩

end Fan

/-! ### The two sets of the lemma -/

namespace Frame

variable {p : Par} (S : Frame p)

/-- The mass and the product term of the charge on the pieces that Lemma 13 joins: `(ν_S, ν_D ⊗ μ_P ⊗ ν_Q)` on the copies of `S` and `(ν, ν_i ⊗ μ_P)` on the copies of the terminals. -/
noncomputable def productPieces : ∀ a, Charge (S.Car a) S.Val
  | .old _ => 0
  | .xx i _ => ((S.oldMass i).pair (chargeProd (p.treeMass i) (S.B.μ 0))).pull (S.emb_incl i).inj fun _ hU => (S.emb_incl i).isClopen_image hU
  | .ss _ => (SSpace.mass S.B p.weights (quMass p false)).pair (SSpace.product S.B p.weights (quMass p false))
  | .kk _ => 0

/-- The mass and the product term on the vertex space. -/
noncomputable def κprod : Charge S.Y S.Val := Charge.sigma S.productPieces

/-- The part of the copy `b` of `S` over `A_e`, as a fan. -/
noncomputable def fanS (e b : Bool) : Fan S.Y (p.Qu false × S.B.P) := (SSpace.fan S.B e).push (S.emb_ss b)

/-- The copy `s` of the terminals of the forest `i`, as a fan. -/
noncomputable def fanT (i s : Bool) : Fan S.Y (p.Qu i × S.B.P) := (S.termFan i).push (S.emb_xx i s)

/-- The part at infinity of a cell: `Q_i(c, z) × P`. -/
def infCell (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : Set (p.Qu i × S.B.P) := {y | y.1.1 ∈ p.cell i c z}

theorem isClopen_infCell (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : IsClopen (S.infCell i c z) :=
  (Par.isClopen_cell c z).preimage (continuous_subtypeVal.comp continuous_fst)

theorem fanS_fanT_disjoint (e b i s : Bool) : Disjoint (S.fanS e b).whole (S.fanT i s).whole := disjoint_left.2 fun y h h' => by
  obtain ⟨u, -, rfl⟩ := h
  obtain ⟨x, -, h1⟩ := h'
  have h2 : Pc.xx i s = Pc.ss b := congrArg Sigma.fst h1
  cases h2

theorem κ_fanS_lift (e b : Bool) (n : ℕ) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) : S.κ ((S.fanS e b).lift V n) =
    ((p.weights.m n : S.B.K) * (S.endPair false V).1, p.weights.m n • (S.endPair false V).2) := by
  rw [fanS, Fan.push_lift, κ_ss]
  exact SSpace.pair_lift p.weights (quMass p false) (quInit p) S.p₀ e n hV

theorem κ_fanT_lift (i s : Bool) (n : ℕ) {V : Set (p.Qu i × S.B.P)} (hV : IsClopen V) : S.κ ((S.fanT i s).lift V n) =
    ((p.weights.m n : S.B.K) * (S.endPair i V).1, p.weights.m n • (S.endPair i V).2) := by
  rw [fanT, Fan.push_lift, κ_xx]
  exact S.xxPair_lift i n hV

theorem κprod_ss (b : Bool) (U : Set (SSpace S.B (p.Qu false))) : S.κprod (S.ss b '' U) =
    (SSpace.mass S.B p.weights (quMass p false) U, SSpace.product S.B p.weights (quMass p false) U) := Charge.sigma_image S.productPieces (Pc.ss b) U

theorem κprod_xx (i s : Bool) (U : Set (p.Th i × S.B.P)) : S.κprod (S.xx i s '' U) = (S.oldMass i (S.incl i '' U), chargeProd (p.treeMass i) (S.B.μ 0) (S.incl i '' U)) :=
  Charge.sigma_image S.productPieces (Pc.xx i s) U

/-- On the clopen subsets of a slice the pair consists of the mass and the product term: the terms `μ_as` and `λ_i` vanish there. -/
theorem κprod_slice_S {e b : Bool} {n : ℕ} {U : Set S.Y} (hU : U ⊆ (S.fanS e b).sl n) : S.κprod U = S.κ U := by
  have h1 : U = S.ss b '' (S.ss b ⁻¹' U) := (image_preimage_eq_of_subset fun y hy => by
    obtain ⟨u, -, rfl⟩ := hU hy; exact mem_range_self u).symm
  rw [h1, κprod_ss, κ_ss]
  refine Prod.ext rfl ?_
  change _ = SSpace.asym (quInit p) S.p₀ _ + SSpace.product S.B p.weights (quMass p false) _
  rw [SSpace.asym_subset_slice (quInit p) S.p₀ (e := e) (n := n), zero_add]
  intro u hu
  obtain ⟨u', h2, h3⟩ := hU hu
  rwa [(S.emb_ss b).inj h3] at h2

theorem κprod_slice_T {i s : Bool} {n : ℕ} {U : Set S.Y} (hU : U ⊆ (S.fanT i s).sl n) : S.κprod U = S.κ U := by
  have h1 : U = S.xx i s '' (S.xx i s ⁻¹' U) := (image_preimage_eq_of_subset fun y hy => by
    obtain ⟨u, -, rfl⟩ := hU hy; exact mem_range_self u).symm
  rw [h1, κprod_xx, κ_xx]
  refine Prod.ext rfl ?_
  change _ = start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.xx i s ⁻¹' U))) + chargeProd (p.treeMass i) (S.B.μ 0) _
  have h2 : (fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.xx i s ⁻¹' U)) = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨⟨t, w⟩, h3, h4⟩ := hx
    obtain ⟨⟨t', w'⟩, h5, h6⟩ := hU h3
    have h7 : (t', w') = (t, w) := (S.emb_xx i s).inj h6
    cases h7
    have h8 : t.1 = Kind.inf x := congrArg Prod.fst h4
    have h9 : Kind.mark t.1 RWord.nil none = markNo n := h5
    rw [h8] at h9
    exact OnePoint.infty_ne_coe _ h9
  rw [h2, Charge.empty, zero_add]

theorem κprod_fanS_over (e b : Bool) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) : S.κprod ((S.fanS e b).over V) = S.endPair false V := by
  rw [fanS, Fan.push_over, κprod_ss]
  have h1 : (SSpace.fan S.B e).over V = SSpace.fiber (D.A (SSpace.sec e)) V := by
    ext u; exact and_congr_left fun _ => SSpace.mem_over
  have h2 : p.weights.M₀ = 1 := rfl
  rw [h1, SSpace.mass_fiber _ _ (D.isClopen_A _) hV, SSpace.product_fiber _ _ (D.isClopen_A _) hV, SSpace.ν_sec, h2, map_one, one_mul, one_smul]
  rfl

theorem κprod_fanT_over (i s : Bool) {V : Set (p.Qu i × S.B.P)} (hV : IsClopen V) : S.κprod ((S.fanT i s).over V) = S.endPair i V := by
  rw [fanT, Fan.push_over, κprod_xx]
  have h1 := S.xxPair_over i hV
  have h3 : S.oldMass i (S.incl i '' (S.termFan i).over V) = massProd (quMass p i) S.B.ν V := congrArg Prod.fst h1
  refine Prod.ext h3 ?_
  have h2 : start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.termFan i).over V)) + chargeProd (p.treeMass i) (S.B.μ 0) (S.incl i '' (S.termFan i).over V) =
      start i (Subtype.val '' {x : p.Qu i | (x, S.p₀) ∈ V}) + chargeProd (quMass p i) (S.B.μ 0) V := congrArg Prod.snd h1
  rw [start_incl] at h2
  exact add_left_cancel h2

/-- **Lemma 13.** Fix a cell `(c, z)`, where `c` is not the color 3, and `i`, `e`. Let `A` be the part over `A_e` of a copy of `S` with the last coordinate in the cell, and `J` a copy of the
terminals of the forest `i` in the cell. Let `g` be a homeomorphism of the parts at infinity that carries the two product values.

1. There are homeomorphisms of the slices that carry the pair, such that for every clopen `V` the image of the lift of `V` is the lift of `g V` for all large `n`.
2. If other homeomorphisms of the slices carry the pair and their uniform distances to those of part 1 tend to zero, then together with `g` they form a homeomorphism from `A` onto `J`. It
carries the mass and the product term on clopen sets.

A homeomorphism from `A` onto `J` and its inverse are stored as one map that exchanges `A` and `J`, so the uniform distance controls both directions. -/
theorem lemma13 (i e b s : Bool) {c : Fin (p.d + 1)} (hc : c ≠ p.three) (z : GBox p.g) :
    let _ : MetricSpace S.Y := metrizableSpaceMetric S.Y
    have : Nonempty (S.infCell false c z) := by
      obtain ⟨x, hx⟩ := Par.cell_nonempty (i := false) hc z
      exact ⟨(⟨x, Par.cell_subset c z hx⟩, S.p₀), hx⟩
    have : Nonempty (S.infCell i c z) := by
      obtain ⟨x, hx⟩ := Par.cell_nonempty (i := i) hc z
      exact ⟨(⟨x, Par.cell_subset c z hx⟩, S.p₀), hx⟩
    let A : Fan S.Y (S.infCell false c z) := (S.fanS e b).part _ (S.isClopen_infCell false c z)
    let J : Fan S.Y (S.infCell i c z) := (S.fanT i s).part _ (S.isClopen_infCell i c z)
    ∀ g : S.infCell false c z ≃ₜ S.infCell i c z, (∀ V, IsClopen V → S.endPair i (Subtype.val '' (g '' V)) = S.endPair false (Subtype.val '' V)) →
      (∃ θ : ℕ → S.Y → S.Y, (∀ n, IsSwap (A.sl n) (J.sl n) (θ n)) ∧ (∀ n, Carries S.κ S.κ (A.sl n) (θ n)) ∧
        ∀ V, IsClopen V → ∀ᶠ n in atTop, θ n '' A.lift V n = J.lift (g '' V) n) ∧
      ∀ θ θ' : ℕ → S.Y → S.Y, (∀ n, IsSwap (A.sl n) (J.sl n) (θ n)) → (∀ V, IsClopen V → ∀ᶠ n in atTop, θ n '' A.lift V n = J.lift (g '' V) n) →
        (∀ n, IsSwap (A.sl n) (J.sl n) (θ' n)) → (∀ n, Carries S.κ S.κ (A.sl n) (θ' n)) → (∀ ε > 0, ∀ᶠ n in atTop, ∀ x, dist (θ' n x) (θ n x) < ε) →
          ∃ σ : S.Y → S.Y, IsSwap A.whole J.whole σ ∧ Carries S.κprod S.κprod A.whole σ ∧ (∀ n, ∀ x ∈ A.sl n, σ x = θ' n x) ∧ ∀ v, σ (A.inf v) = J.inf (g v) := by
  intro _ _ _ A J g hg
  have hd : Disjoint A.whole J.whole := (S.fanS_fanT_disjoint e b i s).mono inter_subset_left inter_subset_left
  have hval : ∀ (i : Bool) {V : Set (S.infCell i c z)}, IsClopen V → IsClopen (Subtype.val '' V) := fun i {V} hV => (ClopenEmb.subtypeVal (S.isClopen_infCell i c z)).isClopen_image hV
  have hgV : ∀ {V}, IsClopen V → IsClopen (g '' V) := fun hV => ⟨g.isClosedMap _ hV.1, g.isOpenMap _ hV.2⟩
  have h1 : ∀ V, IsClopen V → ∀ n, S.κ (J.lift (g '' V) n) = S.κ (A.lift V n) := fun V hV n => by
    rw [Fan.part_lift, Fan.part_lift, S.κ_fanT_lift i s n (hval i (hgV hV)), S.κ_fanS_lift e b n (hval false hV), hg V hV]
  have : CompactSpace (S.infCell false c z) := isCompact_iff_compactSpace.1 (S.isClopen_infCell false c z).1.isCompact
  refine ⟨?_, fun θ θ' h2 h3 h4 h5 h6 => ?_⟩
  · obtain ⟨θ, h2, h3, h4⟩ := Fan.exists_follows (g := g) hd (fun n => S.fillsOn_sub (A.sl n)) (fun n => S.fillsOn_sub (J.sl n)) h1
    exact ⟨θ, h2, h3, (Fan.follows_iff h2).1 h4⟩
  · have h7 : Fan.Follows A J g θ' := ((Fan.follows_iff h2).2 h3).of_close (fun n => (h2 n).left) (fun n => (h4 n).left) fun ε hε => (h6 ε hε).mono fun n hn x _ => hn x
    refine ⟨Fan.join A J g θ', Fan.isSwap_join hd h4 h7, Fan.carries_join hd h4 (fun n U hU hUc => ?_) h7 (fun V hV n => ?_) (fun V hV => ?_),
      fun n x hx => Fan.join_slice hd (Or.inl hx), fun v => Fan.join_inf hd v⟩
    · have h8 : θ' n ⁻¹' U ⊆ (S.fanT i s).sl n := fun x hx => ((h4 n).preimage_subset hU hx).1
      have h9 : U ⊆ (S.fanS e b).sl n := fun x hx => (hU hx).1
      rw [S.κprod_slice_T h8, S.κprod_slice_S h9]
      exact h5 n U hU hUc
    · have h8 : J.lift (g '' V) n ⊆ (S.fanT i s).sl n := fun x hx => hx.1.1
      have h9 : A.lift V n ⊆ (S.fanS e b).sl n := fun x hx => hx.1.1
      rw [S.κprod_slice_T h8, S.κprod_slice_S h9]
      exact h1 V hV n
    · rw [Fan.part_over, Fan.part_over, S.κprod_fanT_over i s (hval i (hgV hV)), S.κprod_fanS_over e b (hval false hV), hg V hV]

/-- **The maps at infinity exist** (Section 7.4, stage 2): for every cell there is a homeomorphism `g` as in Lemma 13. The two product pairs are filling and have equal totals. For `i = 0` the
exchange of the two coordinates is such a map. -/
theorem exists_infCell_homeo (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : ∃ g : S.infCell false c z ≃ₜ S.infCell i c z,
    ∀ V, IsClopen V → S.endPair i (Subtype.val '' (g '' V)) = S.endPair false (Subtype.val '' V) := by
  have hemb : ∀ i, ClopenEmb (Subtype.val : S.infCell i c z → _) := fun i => ClopenEmb.subtypeVal (S.isClopen_infCell i c z)
  have : ∀ i, CompactSpace (S.infCell i c z) := fun i => isCompact_iff_compactSpace.1 (S.isClopen_infCell i c z).1.isCompact
  let κ : ∀ i, Charge (S.infCell i c z) S.Val := fun i => (S.endPair i).pull (hemb i).inj fun _ hU => (hemb i).isClopen_image hU
  have hf : ∀ i, FillsOn (κ i) univ := fun i => FillsOn.pull (hemb i).inj (hemb i).cont (fun _ hU => (hemb i).isClopen_image hU) ((S.fillsOn_endPair i).mono (subset_univ _))
  have htot : ∀ i, κ i univ = (((p.d * p.prop c z : ℚ) : S.B.K), 0) := fun i => by
    have h1 : (Subtype.val '' (univ : Set (S.infCell i c z)) : Set (p.Qu i × S.B.P)) = (Subtype.val ⁻¹' p.cell i c z : Set (p.Qu i)) ×ˢ univ := by
      rw [image_univ, Subtype.range_val]; ext y; exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    have h2 : IsClopen (Subtype.val ⁻¹' p.cell i c z : Set (p.Qu i)) := (Par.isClopen_cell c z).preimage continuous_subtypeVal
    have h3 : quMass p i (Subtype.val ⁻¹' p.cell i c z) = p.d * p.prop c z := by
      change p.baseCharge i (Subtype.val '' _) = _
      rw [Subtype.image_preimage_val, inter_eq_right.2 (Par.cell_subset c z), Par.baseCharge_cell]
    change S.endPair i (Subtype.val '' univ) = _
    rw [h1]
    refine Prod.ext ?_ ?_
    · change massProd _ _ _ = _
      rw [massProd_rect _ _ h2, h3, S.B.ν_univ, mul_one, eq_ratCast]
    · change chargeProd _ _ _ = _
      rw [chargeProd_rect _ _ h2, S.B.μ_univ, smul_zero]
  obtain ⟨g, hg⟩ := FillsOn.exists_homeo (hf false) (hf i) ((htot false).trans (htot i).symm)
  exact ⟨g, fun V hV => hg V hV⟩

end Frame

end Paper11
