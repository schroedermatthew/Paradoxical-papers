import Paper11.Degrees
import Paper11.Probability

/-!
# Paper 11: what the edges of the joined forest preserve (Sections 7.4 and 8.2)

Every edge preserves the pair of mass and charge, with one exception: the map `α` misses the charge `b_z` at the point `x*_z`. This is formula (3). In particular
the mass is preserved by all edges, and it gives an invariant probability with full support.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} (S : Frame p)

/-- A link of two copies with equal pairs preserves the pair. -/
theorem preserves_link {Z : Type*} [TopologicalSpace Z] {f g : Z → S.Y} (hf : ClopenEmb f) (hg : ClopenEmb g) (hd : ∀ z z', f z ≠ g z')
    (h : ∀ V, IsClopen V → S.κ (g '' V) = S.κ (f '' V)) : PreservesOn S.κ (range f ∪ range g) (link f g) :=
  (isSwap_link hf hg hd).preservesOn (carries_link hf hg hd h) hf.isClopen_range

theorem ssPair_turnS (b : Bool) {V : Set (SSpace S.B (p.Qu false))} (hV : IsClopen V) : S.ssPair (S.turnS b '' V) = S.ssPair V := by
  have h1 : IsClopen (S.turnS b '' V) := ⟨(S.turnS b).isClosedMap _ hV.1, (S.turnS b).isOpenMap _ hV.2⟩
  cases b
  · exact congrArg S.ssPair (image_id V)
  · have h2 : SSpace.step S.B (p.Qu false) ⁻¹' (S.turnS true '' V) = V := preimage_image_eq V (S.turnS true).injective
    have h3 := SSpace.mass_step p.weights (quMass p false) h1
    have h4 := SSpace.charge_step p.weights (quMass p false) (quInit p) S.p₀ h1
    rw [h2] at h3 h4
    exact Prod.ext h3.symm h4.symm

theorem kkPair_stepK (b : Bool) {V : Set (Fin (S.L + 1) × S.B.P)} (hV : IsClopen V) : S.kkPair (S.stepK b '' V) = S.kkPair V := by
  have h1 : IsClopen (S.stepK b '' V) := ⟨(S.stepK b).isClosedMap _ hV.1, (S.stepK b).isOpenMap _ hV.2⟩
  cases b
  · exact congrArg S.kkPair (image_id V)
  · have h2 : S.turnK ⁻¹' (S.stepK true '' V) = V := preimage_image_eq V (S.stepK true).injective
    have h3 := S.kkPair_turnK h1
    rw [h2] at h3
    exact h3.symm

/-- The edges of stage 1 preserve the pair. -/
theorem preserves_one (n : N1 p) : PreservesOn S.κ (S.one.act n) (S.one.t n) := by
  match n with
  | .old i c =>
    intro U hU hUc
    have h1 : S.old i '' (S.old i ⁻¹' U) = U := image_preimage_eq_of_subset fun x hx => image_subset_range _ _ (hU hx)
    have h2 := hUc.preimage (S.emb_old i).cont
    have h3 : S.one.t (.old i c) ⁻¹' U = S.old i '' (Prod.map (Kind.turnFun c) id ⁻¹' (S.old i ⁻¹' U)) := by
      rw [← extendBy_preimage (S.emb_old i).inj, h1]; rfl
    rw [h3, κ_old, S.oldPair_turn i c h2, ← κ_old, h1]
  | .term i =>
    refine S.preserves_link (S.emb_term i) (S.emb_xx i _) (S.term_ne i _) fun V _ => ?_
    rw [κ_xx, image_comp, κ_old]; rfl
  | .rj i => exact S.preserves_link (S.emb_xx i _) (S.emb_xx i _) (S.xx_ne i) fun V _ => by rw [κ_xx, κ_xx]
  | .ss b =>
    refine S.preserves_link (S.emb_ss _) (S.emb_ss' b) (S.ss_ne b) fun V hV => ?_
    rw [image_comp, κ_ss, κ_ss]; exact S.ssPair_turnS b hV
  | .kk b =>
    refine S.preserves_link (S.emb_kk _) (S.emb_kk' b) (S.kk_ne b) fun V hV => ?_
    rw [image_comp, κ_kk, κ_kk]; exact S.kkPair_stepK b hV

variable {S} (J : S.Join)

theorem Join.preserves_two (e : Bool) : PreservesOn S.κ (J.two.sys.act e) (J.two.sys.t e) :=
  (J.two.swap e).preservesOn (J.two.carries e) (S.fS e).isClopen_whole

/-- **All edges except `α` preserve the pair.** -/
theorem Join.preserves : ∀ n : NN p, n ≠ .inr .al → PreservesOn S.κ (J.sys.act n) (J.sys.t n)
  | .inl (.inl n), _ => S.preserves_one n
  | .inl (.inr e), _ => J.preserves_two e
  | .inr (.rj i j), _ => (J.swap (.rj i j)).preservesOn (J.carries (.rj i j)) (S.isClopen_A3 (.rj i j))
  | .inr (.ss j), _ => (J.swap (.ss j)).preservesOn (J.carries (.ss j)) (S.isClopen_A3 (.ss j))
  | .inr (.kk j), _ => (J.swap (.kk j)).preservesOn (J.carries (.kk j)) (S.isClopen_A3 (.kk j))
  | .inr (.rs i), _ => (J.swap (.rs i)).preservesOn (J.carries (.rs i)) (S.isClopen_A3 (.rs i))
  | .inr (.ks i), _ => (J.swap (.ks i)).preservesOn (J.carries (.ks i)) (S.isClopen_A3 (.ks i))
  | .inr .al, h => absurd rfl h

/-- **Formula (3).** The map `α` misses the charge `b_z` at the point `x*_z`. -/
theorem Join.formula3 {U : Set S.Y} (hU : U ⊆ range (S.xx false false)) (hUc : IsClopen U) :
    S.κ (J.map .al ⁻¹' U) = S.κ U - ∑ z, Charge.dirac (S.xx false false (S.starPt z)) ((0 : S.B.K), p.b z) U := J.carries .al U hU hUc

/-- The mass on the vertices. -/
noncomputable def mass (S : Frame p) : Charge S.Y S.B.K := S.κ.map (AddMonoidHom.fst _ _)

theorem mass_apply (U : Set S.Y) : S.mass U = (S.κ U).1 := rfl

/-- The point masses have no mass. -/
theorem defect_fst (U : Set S.Y) : (S.defect U).1 = 0 := by
  classical
  change (∑ z, Charge.dirac (S.xx false false (S.starPt z)) ((0 : S.B.K), p.b z) U).1 = 0
  rw [Prod.fst_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : S.xx false false (S.starPt z) ∈ U
  · rw [Charge.dirac_of_mem h]
  · rw [Charge.dirac_of_notMem h]; rfl

/-- **All edges preserve the mass.** -/
theorem Join.preserves_mass (n : NN p) : PreservesOn S.mass (J.sys.act n) (J.sys.t n) := by
  by_cases hn : n = .inr .al
  · subst hn
    refine (J.swap .al).preservesOn (fun U hU hUc => ?_) (S.isClopen_A3 .al)
    change (S.κ (J.map .al ⁻¹' U)).1 = (S.κ U).1
    rw [J.carries .al U hU hUc]
    change (S.κ U).1 - (S.defect U).1 = _
    rw [defect_fst, sub_zero]
  · exact fun U hU hUc => congrArg Prod.fst (J.preserves n hn U hU hUc)

theorem mass_pos (S : Frame p) {U : Set S.Y} (hU : IsClopen U) (hne : U.Nonempty) : 0 < S.mass U := S.fillsOn.pos U (subset_univ _) hU hne

theorem univ_nonempty (S : Frame p) : (univ : Set S.Y).Nonempty := ⟨S.kk false (0, S.p₀), mem_univ _⟩

/-- **Section 8.2.** The graph has an invariant probability with full support. -/
theorem Join.fullSupport : J.graph.HasFullSupportInvariantProb :=
  J.paint.fullSupport J.top J.forest' (fun _ hU hne => S.mass_pos hU hne) S.univ_nonempty J.preserves_mass

end Frame

end Paper11
