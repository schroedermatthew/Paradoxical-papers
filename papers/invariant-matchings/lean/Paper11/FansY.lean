import Paper11.FanCharges
import Paper11.ForestOne

/-!
# Paper 11: the fans of stage 2 (Sections 7.3 and 7.4)

For `e = 0` the part of `S¹` over `A₀` is joined to `J₀`, and for `e = 1` the part of `S⁰` over `A₁` is joined to `J₁`. At infinity the first map is the exchange
of the coordinates, and the second map is any homeomorphism that carries the product pair. With this choice corresponding sets have equal pairs.
-/

namespace Paper11

open Set Function Filter Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Frame

variable {p : Par} (S : Frame p)

theorem quot_nonempty (p : Par) (i : Bool) : Nonempty (p.Qu i) := by
  have h1 : p.three ≠ cStar p.d := fun h => by
    have h2 := congrArg Fin.val h
    have h3 := p.three_le
    simp only [cThree, cStar] at h2
    omega
  obtain ⟨x, hx⟩ := Par.cell_nonempty (p := p) (i := i) h1.symm fun j => 0
  exact ⟨⟨x, Par.cell_subset _ _ hx⟩⟩

instance (i : Bool) : Nonempty (p.Qu i) := quot_nonempty p i

/-- The fan in `S`. -/
noncomputable def fS (e : Bool) : Fan S.Y (p.Qu false × S.B.P) := (SSpace.fan S.B e).push (S.emb_ss (!e))

/-- The fan in `J`. -/
noncomputable def fJ (e : Bool) : Fan S.Y (p.Qu e × S.B.P) := (S.termFan e).push (S.emb_xx e e)

theorem fS_whole (e : Bool) : (S.fS e).whole = S.ss (!e) '' SSpace.over S.B (p.Qu false) (SSpace.sec e) := rfl
theorem fJ_whole (e : Bool) : (S.fJ e).whole = range (S.xx e e) := image_univ
theorem fS_sl (e : Bool) (n : ℕ) : (S.fS e).sl n = S.ss (!e) '' {u | u.1.1 = D.cyc n (SSpace.pos e n)} := rfl
theorem fJ_sl (e : Bool) (n : ℕ) : (S.fJ e).sl n = S.xx e e '' {z | Kind.mark z.1.1 RWord.nil none = markNo n} := rfl

theorem fans_disjoint (e : Bool) : Disjoint (S.fS e).whole (S.fJ e).whole := by
  rw [fS_whole, fJ_whole]
  refine disjoint_left.2 ?_
  rintro _ ⟨u, -, rfl⟩ ⟨z, h⟩
  cases congrArg Sigma.fst h

/-- The product pairs on the parts at infinity are filling. -/
theorem fillsOn_endPair (i : Bool) : FillsOn (S.endPair i) univ := by
  refine fillsOn_prod (fun U _ hU hne => ?_) (S.B.fills 0)
  have h1 : 0 < quMass p i U := posOn_quMass p i U (subset_univ _) hU hne
  change (0 : S.B.K) < algebraMap ℚ S.B.K (quMass p i U)
  rw [eq_ratCast]
  exact_mod_cast h1

theorem quMass_univ (p : Par) (i : Bool) : quMass p i univ = p.d := by
  change p.baseCharge i (Subtype.val '' univ) = _
  rw [image_univ, Subtype.range_coe]; exact Par.baseCharge_terminals

theorem endPair_univ (i : Bool) : S.endPair i univ = ((p.d : S.B.K), 0) := by
  refine Prod.ext ?_ ?_
  · change massProd _ _ univ = _
    rw [← univ_prod_univ, massProd_rect _ _ isClopen_univ, quMass_univ, S.B.ν_univ, mul_one, eq_ratCast, Rat.cast_natCast]
  · change chargeProd _ _ univ = _
    rw [← univ_prod_univ, chargeProd_rect _ _ isClopen_univ, S.B.μ_univ, smul_zero]

/-- The map between the parts at infinity: the identity for `e = 0`, in the notation of the text the exchange of the coordinates. -/
noncomputable def gInf : ∀ e, p.Qu false × S.B.P ≃ₜ p.Qu e × S.B.P
  | false => Homeomorph.refl _
  | true => (FillsOn.exists_homeo (S.fillsOn_endPair false) (S.fillsOn_endPair true) ((S.endPair_univ false).trans (S.endPair_univ true).symm)).choose

theorem gInf_false : S.gInf false = Homeomorph.refl _ := rfl

theorem isClopen_gInf (e : Bool) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) : IsClopen (S.gInf e '' V) :=
  ⟨(S.gInf e).isClosedMap _ hV.1, (S.gInf e).isOpenMap _ hV.2⟩

theorem endPair_gInf (e : Bool) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) : S.endPair e (S.gInf e '' V) = S.endPair false V := by
  cases e
  · change S.endPair false (id '' V) = _
    rw [image_id]
  · exact (FillsOn.exists_homeo (S.fillsOn_endPair false) (S.fillsOn_endPair true) ((S.endPair_univ false).trans (S.endPair_univ true).symm)).choose_spec V hV

/-- Corresponding sets in the slices have the same pair. -/
theorem pair_slices (e : Bool) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) (n : ℕ) :
    S.κ ((S.fJ e).lift (S.gInf e '' V) n) = S.κ ((S.fS e).lift V n) := by
  have h1 := S.endPair_gInf e hV
  rw [fJ, fS, Fan.push_lift, Fan.push_lift, κ_xx, κ_ss, S.xxPair_lift e n (S.isClopen_gInf e hV)]
  refine Eq.trans ?_ (SSpace.pair_lift p.weights (quMass p false) (quInit p) S.p₀ e n hV).symm
  exact Prod.ext (congrArg (fun r => (p.weights.m n : S.B.K) * r) (congrArg Prod.fst h1)) (congrArg (fun r => p.weights.m n • r) (congrArg Prod.snd h1))

/-- Corresponding sets in the whole fans have the same pair. -/
theorem pair_wholes (e : Bool) {V : Set (p.Qu false × S.B.P)} (hV : IsClopen V) :
    S.κ ((S.fJ e).over (S.gInf e '' V)) = S.κ ((S.fS e).over V) := by
  have h1 := S.endPair_gInf e hV
  rw [fJ, fS, Fan.push_over, Fan.push_over, κ_xx, κ_ss, S.xxPair_over e (S.isClopen_gInf e hV)]
  refine Eq.trans ?_ (SSpace.pair_over p.weights (quMass p false) (quInit p) S.p₀ e hV).symm
  have h2 : p.weights.M₀ = 1 := rfl
  rw [h2, Rat.cast_one, one_mul, one_smul]
  have h3 : massProd (quMass p e) S.B.ν (S.gInf e '' V) = massProd (quMass p false) S.B.ν V := congrArg Prod.fst h1
  have h4 : chargeProd (quMass p e) (S.B.μ 0) (S.gInf e '' V) = chargeProd (quMass p false) (S.B.μ 0) V := congrArg Prod.snd h1
  refine Prod.ext h3 ?_
  refine congrArg₂ (· + ·) ?_ h4
  cases e
  · rw [ite_eq_left rfl, gInf_false]
    change p.init _ = p.init _
    congr 2
    ext x
    change (x, S.p₀) ∈ id '' V ↔ _
    rw [image_id]; rfl
  · rw [ite_eq_right (by decide)]; rfl

/-- The sections of the space `S` that are not yet joined are filling as well. -/
theorem fillsOn_sub (A : Set S.Y) : FillsOn S.κ A := S.fillsOn.mono (subset_univ _)

end Frame

end Paper11
