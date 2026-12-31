import Paper11.FanTools
import Paper11.Totals

/-!
# Paper 11: the charges on the slices (Section 7.1, formula (2), and Lemma 6)

On a slice both kinds of fans carry the number of the slice times the product pair on the part at infinity. This is formula (2). On the whole fan the mass is
the product mass, and the charge has one more term, which only sees the part at infinity.
-/

namespace Paper11

open Set Function Filter Topology Paper3 PartialForests BlockTreeSpec Charges

/-! ### The space `S` -/

namespace SSpace

variable {𝓕 : Type} {B : Base 𝓕} (w : Weights) {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] (νQ : Charge Q ℚ) (lam : Charge Q (𝓕 → ℚ)) (p₀ : B.P)

/-- The points over a subset `W` of `D` with the other coordinates in `V`. -/
def fiber (W : Set D) (V : Set (Q × B.P)) : Set (SSpace B Q) := {u | u.1.1 ∈ W} ∩ (fun u => (u.1.2, u.2)) ⁻¹' V

omit [CompactSpace Q] in
theorem isClopen_fiber {W : Set D} (hW : IsClopen W) {V : Set (Q × B.P)} (hV : IsClopen V) : IsClopen (fiber W V) :=
  (hW.preimage (continuous_fst.comp continuous_fst)).inter (hV.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

omit [TopologicalSpace Q] [CompactSpace Q] in
theorem fiber_rect (W : Set D) (V₁ : Set Q) (V₂ : Set B.P) : fiber W (V₁ ×ˢ V₂) = (W ×ˢ V₁) ×ˢ V₂ := by
  ext u; simp [fiber, and_assoc]

theorem mass_fiber {W : Set D} (hW : IsClopen W) {V : Set (Q × B.P)} (hV : IsClopen V) :
    mass B w νQ (fiber W V) = algebraMap ℚ B.K (w.ν W) * massProd νQ B.ν V := by
  have hW' : IsClopen {u : SSpace B Q | u.1.1 ∈ W} := hW.preimage (continuous_fst.comp continuous_fst)
  refine Charge.ext_rect (μ := ((mass B w νQ).on _ hW').push (f := fun u => (u.1.2, u.2)) ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (μ' := (massProd νQ B.ν).map (AddMonoidHom.mulLeft (algebraMap ℚ B.K (w.ν W)))) (fun V₁ V₂ h₁ _ => ?_) hV
  change mass B w νQ (fiber W (V₁ ×ˢ V₂)) = algebraMap ℚ B.K (w.ν W) * massProd νQ B.ν (V₁ ×ˢ V₂)
  rw [fiber_rect, mass, massProd_rect _ _ (hW.prod h₁), massProd_rect _ _ h₁, base, mulCharge_rect _ _ hW, map_mul, mul_assoc]

theorem product_fiber {W : Set D} (hW : IsClopen W) {V : Set (Q × B.P)} (hV : IsClopen V) :
    product B w νQ (fiber W V) = w.ν W • chargeProd νQ (B.μ 0) V := by
  have hW' : IsClopen {u : SSpace B Q | u.1.1 ∈ W} := hW.preimage (continuous_fst.comp continuous_fst)
  refine Charge.ext_rect (μ := ((product B w νQ).on _ hW').push (f := fun u => (u.1.2, u.2)) ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (μ' := (chargeProd νQ (B.μ 0)).map (DistribSMul.toAddMonoidHom _ (w.ν W))) (fun V₁ V₂ h₁ _ => ?_) hV
  change product B w νQ (fiber W (V₁ ×ˢ V₂)) = w.ν W • chargeProd νQ (B.μ 0) (V₁ ×ˢ V₂)
  rw [fiber_rect, product, chargeProd_rect _ _ (hW.prod h₁), chargeProd_rect _ _ h₁, base, mulCharge_rect _ _ hW, mul_smul]

/-- The term `μ_as` of a clopen subset of the part over `A₀`. -/
theorem asym_subset_zero {U : Set (SSpace B Q)} (hU : U ⊆ over B Q 0) : asym lam p₀ U = lam {y | ((D.line false 0, y), p₀) ∈ U} := by
  have h2 : ∀ k, section' p₀ D.inf k U = ∅ := fun k => eq_empty_of_forall_notMem fun y hy => by
    have h3 : (2 : Fin 3) = 0 := mem_over.1 (hU hy)
    exact absurd h3 (by decide)
  rw [asym_apply, finsum_eq_single _ (0 : ℤ)]
  · rw [term, h2, lam.empty, sub_zero]; rfl
  · intro k hk
    have h3 : section' p₀ (D.line false k) k U = ∅ := eq_empty_of_forall_notMem fun y hy => hk (line_mem_A_zero.1 (mem_over.1 (hU hy)))
    rw [term, h2, h3, sub_self]

/-- The term `μ_as` vanishes on the subsets of the part over `A₁`. -/
theorem asym_subset_one {U : Set (SSpace B Q)} (hU : U ⊆ over B Q 1) : asym lam p₀ U = 0 := by
  rw [asym_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have h2 : section' p₀ D.inf k U = ∅ := eq_empty_of_forall_notMem fun y hy => by
    have h3 : (2 : Fin 3) = 1 := mem_over.1 (hU hy)
    exact absurd h3 (by decide)
  have h3 : section' p₀ (D.line false k) k U = ∅ := eq_empty_of_forall_notMem fun y hy => by
    rcases D.mem_A_one.1 (mem_over.1 (hU hy)) with h | ⟨n, h⟩
    · exact absurd (D.line.inj h).1 (by decide)
    · exact D.noConfusion h
  rw [term, h2, h3, sub_self]

/-- The term `μ_as` vanishes on the subsets of a slice. -/
theorem asym_subset_slice {U : Set (SSpace B Q)} {e : Bool} {n : ℕ} (hU : U ⊆ (fan B e).sl n) : asym lam p₀ U = 0 := by
  rw [asym_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have h2 : section' p₀ D.inf k U = ∅ := eq_empty_of_forall_notMem fun y hy => D.noConfusion (show D.inf = D.cyc n (pos e n) from hU hy)
  have h3 : section' p₀ (D.line false k) k U = ∅ :=
    eq_empty_of_forall_notMem fun y hy => D.noConfusion (show D.line false k = D.cyc n (pos e n) from hU hy)
  rw [term, h2, h3, sub_self]

/-- **Lemma 6 on a slice**: the number of the slice times the product pair. -/
theorem pair_lift (e : Bool) (n : ℕ) {V : Set (Q × B.P)} (hV : IsClopen V) : (mass B w νQ).pair (charge w νQ lam p₀) ((fan B e).lift V n) =
    ((w.m n : B.K) * massProd νQ B.ν V, w.m n • chargeProd νQ (B.μ 0) V) := by
  have hW : IsClopen ({D.cyc n (pos e n)} : Set D) := ⟨isClosed_singleton, D.isOpen_cyc n _⟩
  have h1 : (fan B e).lift V n = fiber {D.cyc n (pos e n)} V := rfl
  refine Prod.ext ?_ ?_
  · change mass B w νQ ((fan B e).lift V n) = _
    rw [h1, mass_fiber w νQ hW hV, w.ν_cyc, eq_ratCast]
  · change asym lam p₀ ((fan B e).lift V n) + product B w νQ ((fan B e).lift V n) = _
    rw [asym_subset_slice lam p₀ (U := (fan B e).lift V n) inter_subset_left, h1, product_fiber w νQ hW hV, w.ν_cyc, zero_add]

theorem ν_sec (e : Bool) : w.ν (D.A (sec e)) = w.M₀ := by
  cases e
  · exact w.ν_A_zero
  · exact w.ν_A_one

/-- **Lemma 6 on the part over `A_e`.** -/
theorem pair_over (e : Bool) {V : Set (Q × B.P)} (hV : IsClopen V) : (mass B w νQ).pair (charge w νQ lam p₀) ((fan B e).over V) =
    ((w.M₀ : B.K) * massProd νQ B.ν V, (if e = false then lam {y | (y, p₀) ∈ V} else 0) + w.M₀ • chargeProd νQ (B.μ 0) V) := by
  have h1 : (fan B e).over V = fiber (D.A (sec e)) V := by
    ext u; exact and_congr_left fun _ => mem_over
  refine Prod.ext ?_ ?_
  · change mass B w νQ ((fan B e).over V) = _
    rw [h1, mass_fiber w νQ (D.isClopen_A _) hV, ν_sec, eq_ratCast]
  · change asym lam p₀ ((fan B e).over V) + product B w νQ ((fan B e).over V) = _
    rw [h1, product_fiber w νQ (D.isClopen_A _) hV, ν_sec, ← h1]
    congr 1
    cases e
    · rw [asym_subset_zero lam p₀ (U := (fan B false).over V) inter_subset_left, ite_eq_left rfl]
      congr 1
      ext y
      exact ⟨fun h => h.2, fun h => ⟨mem_over.2 (line_mem_A_zero.2 rfl), h⟩⟩
    · rw [asym_subset_one lam p₀ (U := (fan B true).over V) inter_subset_left, ite_eq_right (by decide)]

end SSpace

/-! ### The marked terminals -/

namespace Frame

variable {p : Par} (S : Frame p)

/-- The product pair on the part at infinity. -/
noncomputable def endPair (i : Bool) : Charge (p.Qu i × S.B.P) S.Val := (massProd (quMass p i) S.B.ν).pair (chargeProd (quMass p i) (S.B.μ 0))

/-- The fan of the marked terminals of the forest `i`. -/
def termFan (i : Bool) : Fan (p.Th i × S.B.P) (p.Qu i × S.B.P) := Kind.fan (p.kind i) S.B.P

/-- The charge that only sees the part at infinity. -/
theorem start_incl (i : Bool) (V : Set (p.Qu i × S.B.P)) : start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.termFan i).over V)) =
    start i (Subtype.val '' {x : p.Qu i | (x, S.p₀) ∈ V}) := by
  congr 1
  ext x
  constructor
  · rintro ⟨⟨q, y⟩, ⟨-, h⟩, h1⟩
    have h2 : q.1 = Kind.inf x := congrArg Prod.fst h1
    have h3 : y = S.p₀ := congrArg Prod.snd h1
    have h4 : Kind.forget q.1 = x := by rw [h2]; rfl
    refine ⟨⟨Kind.forget q.1, q.2⟩, ?_, h4⟩
    rw [← h3]; exact h
  · rintro ⟨y, h, rfl⟩
    exact ⟨(⟨Kind.inf y.1, y.2⟩, S.p₀), ⟨mem_univ _, h⟩, rfl⟩

/-- **Formula (2)**: the pair of a lift. -/
theorem xxPair_lift (i : Bool) (n : ℕ) {V : Set (p.Qu i × S.B.P)} (hV : IsClopen V) : S.xxPair i ((S.termFan i).lift V n) =
    ((p.weights.m n : S.B.K) * massProd (quMass p i) S.B.ν V, p.weights.m n • chargeProd (quMass p i) (S.B.μ 0) V) := by
  have h0 := (S.termFan i).isClopen_sl n
  have hc : Continuous (S.termFan i).ret := continuousOn_univ.1 (S.termFan i).cont_ret
  have h1 : ∀ (V₁ : Set (p.Qu i)) (V₂ : Set S.B.P), S.incl i '' (S.termFan i).lift (V₁ ×ˢ V₂) n = Kind.lift (Subtype.val '' V₁) (markNo n) ×ˢ V₂ :=
    fun V₁ V₂ => by
      ext ⟨q, x⟩
      constructor
      · rintro ⟨⟨q', x'⟩, ⟨h, h'⟩, e⟩
        obtain rfl : q'.1 = q := congrArg Prod.fst e
        obtain rfl : x' = x := congrArg Prod.snd e
        exact ⟨⟨⟨_, h'.1, rfl⟩, h⟩, h'.2⟩
      · rintro ⟨⟨⟨y, h, h'⟩, h2⟩, h3⟩
        refine ⟨(⟨q, by rw [← h']; exact y.2⟩, x), ⟨h2, ?_, h3⟩, rfl⟩
        change (⟨Kind.forget q, _⟩ : p.Qu i) ∈ V₁
        rwa [show (⟨Kind.forget q, by rw [← h']; exact y.2⟩ : p.Qu i) = y from Subtype.ext h'.symm]
  have hm : ∀ {V₁ : Set (p.Qu i)}, IsClopen V₁ → p.treeMass i (Kind.lift (Subtype.val '' V₁) (markNo n)) = p.weights.m n * quMass p i V₁ := fun {V₁} h₁ =>
    Par.treeMass_lift ((ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image h₁) (by rintro _ ⟨y, -, rfl⟩; exact y.2) _
  have hl : ∀ {V₁ : Set (p.Qu i)}, IsClopen V₁ → IsClopen (Kind.lift (Subtype.val '' V₁) (markNo n) : Set (p.kind i).H) := fun {V₁} h₁ =>
    Par.isClopen_lift' ((ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image h₁) _
  refine Prod.ext ?_ ?_
  · refine Charge.ext_rect (μ := (((S.xxPair i).map (AddMonoidHom.fst _ _)).on _ h0).push hc)
      (μ' := (massProd (quMass p i) S.B.ν).map (AddMonoidHom.mulLeft (p.weights.m n : S.B.K))) (fun V₁ V₂ h₁ _ => ?_) hV
    change S.oldMass i (S.incl i '' (S.termFan i).lift (V₁ ×ˢ V₂) n) = (p.weights.m n : S.B.K) * massProd (quMass p i) S.B.ν (V₁ ×ˢ V₂)
    rw [h1, oldMass, massProd_rect _ _ (hl h₁), massProd_rect _ _ h₁, hm h₁, map_mul, mul_assoc, eq_ratCast]
  · refine Charge.ext_rect (μ := (((S.xxPair i).map (AddMonoidHom.snd _ _)).on _ h0).push hc)
      (μ' := (chargeProd (quMass p i) (S.B.μ 0)).map (DistribSMul.toAddMonoidHom _ (p.weights.m n))) (fun V₁ V₂ h₁ _ => ?_) hV
    change start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.termFan i).lift (V₁ ×ˢ V₂) n)) +
      chargeProd (p.treeMass i) (S.B.μ 0) (S.incl i '' (S.termFan i).lift (V₁ ×ˢ V₂) n) = p.weights.m n • chargeProd (quMass p i) (S.B.μ 0) (V₁ ×ˢ V₂)
    rw [h1, chargeProd_rect _ _ (hl h₁), chargeProd_rect _ _ h₁, hm h₁, mul_smul]
    rw [show (fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (Kind.lift (Subtype.val '' V₁) (markNo n) ×ˢ V₂) = ∅ from
      eq_empty_of_forall_notMem fun x hx => OnePoint.infty_ne_coe _ hx.1.2, Charge.empty, zero_add]

/-- The pair of the whole fan of the terminals. -/
theorem xxPair_over (i : Bool) {V : Set (p.Qu i × S.B.P)} (hV : IsClopen V) : S.xxPair i ((S.termFan i).over V) =
    (massProd (quMass p i) S.B.ν V, start i (Subtype.val '' {x : p.Qu i | (x, S.p₀) ∈ V}) + chargeProd (quMass p i) (S.B.μ 0) V) := by
  have h0 := (S.termFan i).isClopen_whole
  have hc : Continuous (S.termFan i).ret := continuousOn_univ.1 (S.termFan i).cont_ret
  have h1 : ∀ (V₁ : Set (p.Qu i)) (V₂ : Set S.B.P), S.incl i '' (S.termFan i).over (V₁ ×ˢ V₂) = (Kind.forget ⁻¹' (Subtype.val '' V₁)) ×ˢ V₂ :=
    fun V₁ V₂ => by
      ext ⟨q, x⟩
      constructor
      · rintro ⟨⟨q', x'⟩, ⟨-, h'⟩, e⟩
        obtain rfl : q'.1 = q := congrArg Prod.fst e
        obtain rfl : x' = x := congrArg Prod.snd e
        exact ⟨⟨_, h'.1, rfl⟩, h'.2⟩
      · rintro ⟨⟨y, h, h'⟩, h3⟩
        refine ⟨(⟨q, by rw [← h']; exact y.2⟩, x), ⟨mem_univ _, ?_, h3⟩, rfl⟩
        change (⟨Kind.forget q, _⟩ : p.Qu i) ∈ V₁
        rwa [show (⟨Kind.forget q, by rw [← h']; exact y.2⟩ : p.Qu i) = y from Subtype.ext h'.symm]
  have hm : ∀ {V₁ : Set (p.Qu i)}, IsClopen V₁ → p.treeMass i (Kind.forget ⁻¹' (Subtype.val '' V₁)) = quMass p i V₁ := fun {V₁} h₁ =>
    Par.treeMass_forget ((ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image h₁)
  have hl : ∀ {V₁ : Set (p.Qu i)}, IsClopen V₁ → IsClopen (Kind.forget ⁻¹' (Subtype.val '' V₁) : Set (p.kind i).H) := fun {V₁} h₁ =>
    ((ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image h₁).preimage Kind.continuous_forget
  refine Prod.ext ?_ ?_
  · refine Charge.ext_rect (μ := (((S.xxPair i).map (AddMonoidHom.fst _ _)).on _ h0).push hc)
      (μ' := massProd (quMass p i) S.B.ν) (fun V₁ V₂ h₁ _ => ?_) hV
    change S.oldMass i (S.incl i '' (S.termFan i).over (V₁ ×ˢ V₂)) = massProd (quMass p i) S.B.ν (V₁ ×ˢ V₂)
    rw [h1, oldMass, massProd_rect _ _ (hl h₁), massProd_rect _ _ h₁, hm h₁]
  · change start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (S.incl i '' (S.termFan i).over V)) +
      chargeProd (p.treeMass i) (S.B.μ 0) (S.incl i '' (S.termFan i).over V) = _
    rw [start_incl]
    congr 1
    refine Charge.ext_rect (μ := (((chargeProd (p.treeMass i) (S.B.μ 0)).pull (S.emb_incl i).inj fun _ hU => (S.emb_incl i).isClopen_image hU).on _ h0).push hc)
      (μ' := chargeProd (quMass p i) (S.B.μ 0)) (fun V₁ V₂ h₁ _ => ?_) hV
    change chargeProd (p.treeMass i) (S.B.μ 0) (S.incl i '' (S.termFan i).over (V₁ ×ˢ V₂)) = chargeProd (quMass p i) (S.B.μ 0) (V₁ ×ˢ V₂)
    rw [h1, chargeProd_rect _ _ (hl h₁), chargeProd_rect _ _ h₁, hm h₁]

end Frame

end Paper11
