import Paper3.ChargesPosT

/-!
# Paper 3, §6.1: Positive old-edge-invariant rational charge for a basic clopen on `U` spaces
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### Helper: finite ball agreement implies membership in any open neighborhood -/

/-- The edge from the parent of a nonempty word `w` in the last color of `w` leads to `w`, and `w` is
its deeper endpoint. -/
theorem edgeWord_parent_lastColor {Col : Type*} [DecidableEq Col]
    (w : RWord Col) (hw : w ≠ RWord.nil) :
    w.parent.neighbor (lastColor w hw) = w ∧
    w.parent.edgeWord (lastColor w hw) = w := by
  have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
  have hsplit : w.1 = w.1.dropLast ++ [lastColor w hw] := by
    unfold lastColor; exact (List.dropLast_append_getLast hne).symm
  have hnb : w.parent.neighbor (lastColor w hw) = w := by
    apply Subtype.ext
    show RWord.neighborList w.1.dropLast (lastColor w hw) = w.1
    cases hdl : w.1.dropLast with
    | nil =>
      rw [hdl, List.nil_append] at hsplit
      simp [RWord.neighborList, RWord.stepList, hsplit]
    | cons a rest =>
      have hlast_ne : w.1.dropLast.getLast (by rw [hdl]; simp) ≠ lastColor w hw := by
        have hch := w.2
        rw [hsplit] at hch
        have hrev := RWord.reverse_isChain hch
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
        have hhead : w.1.dropLast.reverse.head? = some (w.1.dropLast.getLast (by rw [hdl]; simp)) := by
          rw [List.head?_reverse, List.getLast?_eq_some_getLast]
        cases hr : w.1.dropLast.reverse with
        | nil =>
          have : w.1.dropLast = [] := by simpa using congrArg List.reverse hr
          rw [hdl] at this; cases this
        | cons b bs =>
          rw [hr] at hrev hhead
          have hb : b = w.1.dropLast.getLast (by rw [hdl]; simp) := Option.some.inj hhead
          intro heq
          exact (List.isChain_cons_cons.mp hrev).1 (by rw [hb, heq])
      have hdl_ne : w.1.dropLast ≠ [] := by rw [hdl]; simp
      have hrev_cons : ∃ b bs, w.1.dropLast.reverse = b :: bs ∧ b = w.1.dropLast.getLast hdl_ne := by
        cases hr : w.1.dropLast.reverse with
        | nil => exact (hdl_ne (by simpa using congrArg List.reverse hr)).elim
        | cons b bs =>
          have hhead : w.1.dropLast.reverse.head? = some (w.1.dropLast.getLast hdl_ne) := by
            rw [List.head?_reverse, List.getLast?_eq_some_getLast hdl_ne]
          rw [hr] at hhead
          exact ⟨b, bs, rfl, Option.some.inj hhead⟩
      rcases hrev_cons with ⟨b, bs, hrev_eq, hb_eq⟩
      have hne_cb : lastColor w hw ≠ b := by rw [hb_eq]; exact hlast_ne.symm
      rw [← hdl]
      change (RWord.stepList (lastColor w hw) w.1.dropLast.reverse).reverse = w.1
      rw [hrev_eq]
      simp only [RWord.stepList, hne_cb, ↓reduceIte, List.reverse_cons]
      have hback : (b :: bs).reverse = w.1.dropLast := by rw [← hrev_eq, List.reverse_reverse]
      rw [← List.reverse_cons, hback, ← hsplit]
  refine ⟨hnb, ?_⟩
  unfold RWord.edgeWord
  rw [hnb, RWord.parent_length]
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil hne
  have hlt : w.1.length - 1 < w.1.length := by omega
  simp [hlt]

/-- If `y` and `x₀` agree on `ballFinset R` in active vertices, stars at active vertices, and the
first `nbits ≥ 1` bits, then their bare data `y.1.1 w` and `x₀.1.1 w` are identical on `ballFinset R`. -/
theorem bare_eq_on_ball_of_stars {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {R nbits : ℕ} (hnb : 1 ≤ nbits) {x₀ y : FullTree spec}
    (hpres : ∀ w ∈ RWord.ballFinset (Col := spec.Col) R, (y.1.1 w).1 = (x₀.1.1 w).1)
    (hstar : ∀ w ∈ RWord.ballFinset (Col := spec.Col) R, (x₀.1.1 w).1 = true →
      spec.bareStarAt y.1.1 w = spec.bareStarAt x₀.1.1 w)
    (hbits : ∀ w ∈ RWord.ballFinset (Col := spec.Col) R, ∀ k < nbits,
      y.1.2.1 w k = x₀.1.2.1 w k) :
    ∀ w ∈ RWord.ballFinset (Col := spec.Col) R, y.1.1 w = x₀.1.1 w := by
  intro w hw
  have hpres_w := hpres w hw
  by_cases hp : (x₀.1.1 w).1 = true
  · have hpy : (y.1.1 w).1 = true := hpres_w.trans hp
    have hvt : (y.1.1 w).2.1 = (x₀.1.1 w).2.1 := by
      simpa [bareStarAt] using congrArg Prod.fst (hstar w hw hp)
    have hbit0 : (y.1.1 w).2.2.2 = (x₀.1.1 w).2.2.2 := by
      rw [← y.2.2.1 w, ← x₀.2.2.1 w]
      exact hbits w hw 0 (by omega)
    have hedge : (y.1.1 w).2.2.1 = (x₀.1.1 w).2.2.1 := by
      by_cases hw0 : w = RWord.nil
      · subst hw0; rw [y.2.1.2.1, x₀.2.1.2.1]
      · have hpB : w.parent ∈ RWord.ballFinset (Col := spec.Col) R :=
          (isFinSubtree_ballFinset R).2 w hw hw0
        have hp_act : (x₀.1.1 w.parent).1 = true := x₀.2.1.2.2.1 w hw0 hp
        have hst_p := congrFun (congrArg Prod.snd (hstar w.parent hpB hp_act)) (lastColor w hw0)
        obtain ⟨hnb_eq, hew_eq⟩ := edgeWord_parent_lastColor w hw0
        simp only [bareStarAt, hnb_eq, hew_eq, hp, hpy, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hst_p
        exact hst_p.2
    exact Prod.ext hpres_w (Prod.ext hvt (Prod.ext hedge hbit0))
  · have hfx : (x₀.1.1 w).1 = false := Bool.eq_false_iff.mpr hp
    have hfy : (y.1.1 w).1 = false := hpres_w.trans hfx
    have hxdef := x₀.2.1.2.2.2.1 w hfx
    have hydef := y.2.1.2.2.2.1 w hfy
    exact Prod.ext hpres_w (Prod.ext (hydef.1.trans hxdef.1.symm)
      (Prod.ext (hydef.2.1.trans hxdef.2.1.symm) (hydef.2.2.trans hxdef.2.2.symm)))

/-- Any open neighborhood `O` of `x₀ : FullTree spec` contains all trees `y` agreeing with `x₀`
on `ballFinset R` (stars, first `nbits ≥ 1` bits, first `nmarks` distance marks) for some `R, nbits, nmarks`. -/
theorem exists_ball_obs_subset_open {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {O : Set (FullTree spec)} (hO : IsOpen O) {x₀ : FullTree spec} (hx₀ : x₀ ∈ O) :
    ∃ R nbits nmarks : ℕ, 1 ≤ nbits ∧
      ∀ y : FullTree spec,
        (∀ w ∈ RWord.ballFinset (Col := spec.Col) R, (y.1.1 w).1 = (x₀.1.1 w).1) →
        (∀ w ∈ RWord.ballFinset (Col := spec.Col) R, (x₀.1.1 w).1 = true →
          spec.bareStarAt y.1.1 w = spec.bareStarAt x₀.1.1 w) →
        (∀ w ∈ RWord.ballFinset (Col := spec.Col) R, ∀ k < nbits, y.1.2.1 w k = x₀.1.2.1 w k) →
        (∀ w ∈ RWord.ballFinset (Col := spec.Col) R, ∀ j < nmarks, y.1.2.2 w j = x₀.1.2.2 w j) →
        y ∈ O := by
  rw [isOpen_induced_iff] at hO
  rcases hO with ⟨U, hUopen, rfl⟩
  have hmem : x₀.1 ∈ U := hx₀
  have hnhds : U ∈ nhds x₀.1 := hUopen.mem_nhds hmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨U1, hU1, U23, hU23, hsub1⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU23
  rcases hU23 with ⟨U2, hU2, U3, hU3, hsub23⟩
  rw [nhds_pi, Filter.mem_pi'] at hU1 hU2 hU3
  rcases hU1 with ⟨I1, t1, ht1, hsubI1⟩
  rcases hU2 with ⟨I2, t2, ht2, hsubI2⟩
  rcases hU3 with ⟨I3, t3, ht3, hsubI3⟩
  -- For each `w ∈ I2`, `t2 w ∈ nhds (x₀.1.2.1 w)` constrains finitely many bit indices `K2 w`.
  have hI2_fin : ∀ w : I2, ∃ K : Finset ℕ, ∀ f : ℕ → Bool,
      (∀ k ∈ K, f k = x₀.1.2.1 w.1 k) → f ∈ t2 w.1 := fun w => by
    have h := ht2 w.1
    rw [nhds_pi, Filter.mem_pi'] at h
    rcases h with ⟨K, s, hs, hsubK⟩
    exact ⟨K, fun f hf => hsubK (fun k hk => by rw [hf k hk]; exact mem_of_mem_nhds (hs k))⟩
  have hI3_fin : ∀ w : I3, ∃ J : Finset ℕ, ∀ f : (j : ℕ) → Fin (RWord.paletteSize d (j + 1)),
      (∀ j ∈ J, f j = x₀.1.2.2 w.1 j) → f ∈ t3 w.1 := fun w => by
    have h := ht3 w.1
    rw [nhds_pi, Filter.mem_pi'] at h
    rcases h with ⟨J, s, hs, hsubJ⟩
    exact ⟨J, fun f hf => hsubJ (fun j hj => by rw [hf j hj]; exact mem_of_mem_nhds (hs j))⟩
  let R : ℕ := (I1 ∪ I2 ∪ I3).sup (fun w => w.1.length)
  let nbits : ℕ := max 1 ((Finset.univ : Finset I2).sup (fun w => (Classical.choose (hI2_fin w)).sup (· + 1)))
  let nmarks : ℕ := (Finset.univ : Finset I3).sup (fun w => (Classical.choose (hI3_fin w)).sup (· + 1))
  refine ⟨R, nbits, nmarks, le_max_left _ _, fun y hpres hstar hbits hmarks => ?_⟩
  have hbare := bare_eq_on_ball_of_stars (le_max_left _ _) hpres hstar hbits
  have hy1 : y.1.1 ∈ U1 := hsubI1 (fun w hw => by
    have hwB : w ∈ RWord.ballFinset (Col := spec.Col) R := RWord.mem_ballFinset
      (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
        (Finset.mem_union_left _ (Finset.mem_union_left _ hw)))
    rw [hbare w hwB]; exact mem_of_mem_nhds (ht1 w))
  have hy2 : y.1.2.1 ∈ U2 := hsubI2 (fun w hw => by
    have hwB : w ∈ RWord.ballFinset (Col := spec.Col) R := RWord.mem_ballFinset
      (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
        (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))
    refine Classical.choose_spec (hI2_fin ⟨w, hw⟩) (y.1.2.1 w) fun k hk => ?_
    have hklt : k < nbits := by
      have h1 : k + 1 ≤ (Classical.choose (hI2_fin ⟨w, hw⟩)).sup (· + 1) :=
        Finset.le_sup (f := (· + 1)) hk
      have h2 : (Classical.choose (hI2_fin ⟨w, hw⟩)).sup (· + 1) ≤ nbits :=
        (Finset.le_sup (f := fun u : I2 => (Classical.choose (hI2_fin u)).sup (· + 1))
          (Finset.mem_univ ⟨w, hw⟩)).trans (le_max_right _ _)
      omega
    exact hbits w hwB k hklt)
  have hy3 : y.1.2.2 ∈ U3 := hsubI3 (fun w hw => by
    have hwB : w ∈ RWord.ballFinset (Col := spec.Col) R := RWord.mem_ballFinset
      (Finset.le_sup (f := fun u : RWord spec.Col => u.1.length)
        (Finset.mem_union_right _ hw))
    refine Classical.choose_spec (hI3_fin ⟨w, hw⟩) (y.1.2.2 w) fun j hj => ?_
    have hjlt : j < nmarks := by
      have h1 : j + 1 ≤ (Classical.choose (hI3_fin ⟨w, hw⟩)).sup (· + 1) :=
        Finset.le_sup (f := (· + 1)) hj
      have h2 : (Classical.choose (hI3_fin ⟨w, hw⟩)).sup (· + 1) ≤ nmarks :=
        Finset.le_sup (f := fun u : I3 => (Classical.choose (hI3_fin u)).sup (· + 1))
          (Finset.mem_univ (⟨w, hw⟩ : I3))
      omega
    exact hmarks w hwB j hjlt)
  exact hsub1 (Set.mk_mem_prod hy1 (hsub23 (Set.mk_mem_prod hy2 hy3)))

/-- **§6.1 (`U`-spaces)**: For any nonempty clopen `O` in `FullTree (partialBlockSpec ...).kTreeSpec`,
there exists a nonnegative rational clopen charge `ρ`, invariant under all old edges, with `ρ(O) > 0`. -/
theorem exists_pos_invariant_charge_U {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} (i : Bool)
    {O : Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)}
    (hO : IsClopen O) (hOne : O.Nonempty) :
    ∃ ρ : ClopenCharge (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) ℚ,
      (∀ U, 0 ≤ ρ.val U) ∧
      (∀ c, ρ.Preserves ρ ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.fullTurn c)) ∧
      0 < ρ.val ⟨O, hO⟩ := by
  let specB := partialBlockSpec d hd m hm a0 a1 g i
  let spec := specB.kTreeSpec
  obtain ⟨x₀, hx₀O⟩ := hOne
  obtain ⟨R, nbits, nmarks, hnb, hball_sub⟩ := exists_ball_obs_subset_open hO.isOpen hx₀O
  -- Extract the finite nonempty family `K` of witnessing `KMark d` block basepoints on `ballFinset R`!
  let Act0 : Finset (RWord (Fin (d + 1))) :=
    (RWord.ballFinset (Col := Fin (d + 1)) R).filter fun u => (x₀.1.1 u).1 = true
  have hnil0 : RWord.nil ∈ Act0 :=
    Finset.mem_filter.mpr ⟨RWord.mem_ballFinset (by simp [RWord.nil]), x₀.2.1.1⟩
  have hblock_ex : ∀ u : Act0, ∃ (v : KMark d) (pos : Fin (d + 1) → Fin d),
      (∀ c₁ c₂, ((spec.bareStarAt x₀.1.1 u.1).2 c₁).isRight = true →
        ((spec.bareStarAt x₀.1.1 u.1).2 c₂).isRight = true → c₁ ≠ c₂ → pos c₁ ≠ pos c₂) ∧
      (∀ c t' vis km, (spec.bareStarAt x₀.1.1 u.1).2 c = Sum.inr (t', (vis, km)) →
        km = (KMark.shift (d := d))^[pos c] v) := fun u =>
    (x₀.2.1.2.2.2.2 u.1 (Finset.mem_filter.mp u.2).2).2
  let K : Finset (KMark d) := Act0.attach.image fun u => Classical.choose (hblock_ex u)
  let Block := {v : KMark d // v ∈ K}
  have : Nonempty Block :=
    ⟨⟨Classical.choose (hblock_ex ⟨RWord.nil, hnil0⟩),
      Finset.mem_image.mpr ⟨⟨RWord.nil, hnil0⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
  let mkE : ThreeBox a0 a1 g → Block → Fin d → ThreeBox a0 a1 g × KMark d :=
    fun v b p => (v, (KMark.shift (d := d))^[p.1] b.1)
  let w := fullPlusDeficitWeight (m := m) (a0 := a0) (a1 := a1) (g := g) (Block := Block) hd i
  have hpos_ex : ∃ j L, 0 < w j L := by
    obtain ⟨L, hL⟩ := fullLists_nonempty (a0 := a0) (a1 := a1) (g := g) (Block := Block) hd
    exact ⟨⟨0, by omega⟩, L, fullPlusDeficitWeight_pos_of_full hd i ⟨0, by omega⟩ (Finset.mem_filter.mp hL).2⟩
  have hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ spec.allowedStar := fun j L hpos => by
    have hL : isFullList L ∨ isDeficientPair i j L := by
      by_contra hno; push Not at hno
      have := fullPlusDeficitWeight_eq_zero_of_other hd i hno.1 hno.2
      linarith
    have hproj : specB.projStar (ordStar hd hm mkE j L) = mkLevelVisStar hm j L.1.1 L.2.1 (rLast hd) := by
      refine Prod.ext rfl (funext fun c => ?_)
      by_cases hex : ∃ r : Fin d, L.1.1 r = c
      · rcases hex with ⟨r, rfl⟩
        simp only [projStar]
        rw [ordStar_apply hd hm mkE j L r, mkLevelVisStar_apply hm j L.1.2 L.2.1 (rLast hd) r]
        by_cases h0 : j.1 = 0
        · simp [h0, mkE]
        · simp only [h0, ↓reduceDIte]
          by_cases htm : j.1 = 2 * m
          · by_cases hrl : r = rLast hd <;> simp [htm, hrl, mkE]
          · by_cases hrl : r = rLast hd <;> simp [htm, hrl, mkE]
      · push Not at hex
        simp only [projStar]
        rw [ordStar_apply_not_mem hd hm mkE j L hex, mkLevelVisStar_apply_not_mem hm j L.1.1 L.2.1 (rLast hd) hex]
    refine ⟨hproj ▸ ordStar_mem_visTreeSpec hd hm j hL, ?_⟩
    let pos : Fin (d + 1) → Fin d := fun c =>
      if h : ∃ r : Fin d, L.1.1 r = c then L.2.2.2 (Classical.choose h) else rZero hd
    refine ⟨L.2.2.1.1, pos, fun c₁ c₂ h1 h2 hne => ?_, fun c t' vis km hc => ?_⟩
    · have hex1 : ∃ r : Fin d, L.1.1 r = c₁ := by
        by_contra hno; push Not at hno
        rw [ordStar_apply_not_mem hd hm mkE j L hno] at h1; simp at h1
      have hex2 : ∃ r : Fin d, L.1.1 r = c₂ := by
        by_contra hno; push Not at hno
        rw [ordStar_apply_not_mem hd hm mkE j L hno] at h2; simp at h2
      rcases hex1 with ⟨r₁, rfl⟩; rcases hex2 with ⟨r₂, rfl⟩
      have hrne : r₁ ≠ r₂ := fun h => hne (congrArg L.1.1 h)
      have hp1 : pos (L.1.1 r₁) = L.2.2.2 r₁ := by
        have hx : ∃ r : Fin d, L.1.1 r = L.1.1 r₁ := ⟨r₁, rfl⟩
        simp only [pos, dite_eq_left hx, L.1.2 (Classical.choose_spec hx)]
      have hp2 : pos (L.1.1 r₂) = L.2.2.2 r₂ := by
        have hx : ∃ r : Fin d, L.1.1 r = L.1.1 r₂ := ⟨r₂, rfl⟩
        simp only [pos, dite_eq_left hx, L.1.2 (Classical.choose_spec hx)]
      rw [hp1, hp2]
      exact fun heq => hrne (L.2.2.2.injective heq)
    · have hex : ∃ r : Fin d, L.1.1 r = c := by
        by_contra hno; push Not at hno
        rw [ordStar_apply_not_mem hd hm mkE j L hno] at hc; cases hc
      rcases hex with ⟨r, rfl⟩
      have hp : pos (L.1.1 r) = L.2.2.2 r := by
        have hx : ∃ r' : Fin d, L.1.1 r' = L.1.1 r := ⟨r, rfl⟩
        simp only [pos, dite_eq_left hx, L.1.2 (Classical.choose_spec hx)]
      rw [hp]
      rw [ordStar_apply hd hm mkE j L r] at hc
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, mkE] at hc; exact hc.2.2.symm
      · simp only [h0, ↓reduceDIte] at hc
        by_cases htm : j.1 = 2 * m
        · simp only [htm, ↓reduceDIte] at hc
          by_cases hrl : r = rLast hd
          · simp [hrl] at hc
          · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, mkE] at hc
            exact hc.2.2.symm
        · simp only [htm, ↓reduceDIte] at hc
          by_cases hrl : r = rLast hd
          · subst hrl; simp only [↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, mkE] at hc
            exact hc.2.2.symm
          · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, mkE] at hc
            exact hc.2.2.symm
  let B : BalancedStars spec :=
    ordListToBalancedStars hd hm spec.side spec.allowedStar spec.isClosed_allowedStar
      spec.nonempty_allowedStar spec.star_bipartite spec.star_deg spec.star_extend
      mkE w (fullPlusDeficitWeight_nonneg hd i) hpos_ex hallow
      (fullPlusDeficitWeight_balanced hd mkE i)
  -- Show EVERY star of `x₀` at `u ∈ Act0` lies in `B.stars`!
  have hstar_in_B : ∀ u ∈ Act0, spec.bareStarAt x₀.1.1 u ∈ B.stars := fun u hu => by
    let st := spec.bareStarAt x₀.1.1 u
    have hst_allow : st ∈ specB.kAllowedStar := x₀.2.1.2.2.2.2 u (Finset.mem_filter.mp hu).2
    obtain ⟨C, V, hCV, hmk_vis⟩ := exists_ordList_of_partialVisStar hd hm hst_allow.1
    let v : KMark d := Classical.choose (hblock_ex ⟨u, hu⟩)
    have hvK : v ∈ K := Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
    let pos : Fin (d + 1) → Fin d := Classical.choose (Classical.choose_spec (hblock_ex ⟨u, hu⟩))
    have hpos_spec := Classical.choose_spec (Classical.choose_spec (hblock_ex ⟨u, hu⟩))
    -- Build permutation `π : Equiv.Perm (Fin d)` matching `pos (C.1 r)` on every active slot `r`!
    have hpi_ex : ∃ π : Equiv.Perm (Fin d),
        ∀ r : Fin d, (st.2 (C.1 r)).isRight = true → π r = pos (C.1 r) := by
      by_cases htm : st.1.1 = 2 * m
      · obtain ⟨π, hπ⟩ := exists_perm_agreeing_on_erase hd (fun r => pos (C.1 r)) (fun r₁ r₂ h1 h2 heq => by
          have ha1 : (st.2 (C.1 r₁)).isRight = true := by
            have h1' := congrFun (congrArg Prod.snd hmk_vis) (C.1 r₁)
            simp only [projStar] at h1'
            rw [mkLevelVisStar_apply hm st.1 C.2 V (rLast hd) r₁] at h1'
            have h0 : st.1.1 ≠ 0 := by omega
            simp only [h0, ↓reduceDIte] at h1'
            simp only [htm, h1, ↓reduceDIte, ↓reduceIte] at h1'
            cases hst1 : st.2 (C.1 r₁) <;> simp [hst1] at h1' ⊢
          have ha2 : (st.2 (C.1 r₂)).isRight = true := by
            have h2' := congrFun (congrArg Prod.snd hmk_vis) (C.1 r₂)
            simp only [projStar] at h2'
            rw [mkLevelVisStar_apply hm st.1 C.2 V (rLast hd) r₂] at h2'
            have h0 : st.1.1 ≠ 0 := by omega
            simp only [h0, ↓reduceDIte] at h2'
            simp only [htm, h2, ↓reduceDIte, ↓reduceIte] at h2'
            cases hst2 : st.2 (C.1 r₂) <;> simp [hst2] at h2' ⊢
          by_contra hne
          exact hpos_spec.1 (C.1 r₁) (C.1 r₂) ha1 ha2 (fun hc => hne (C.2 hc)) heq)
        refine ⟨π, fun r hr => hπ r (fun hrl => ?_)⟩
        subst hrl
        have h1' := congrFun (congrArg Prod.snd hmk_vis) (C.1 (rLast hd))
        simp only [projStar] at h1'
        rw [mkLevelVisStar_apply hm st.1 C.2 V (rLast hd) (rLast hd)] at h1'
        have h0 : st.1.1 ≠ 0 := by omega
        simp only [h0, ↓reduceDIte] at h1'
        simp only [htm, ↓reduceDIte, ↓reduceIte] at h1'
        cases hst1 : st.2 (C.1 (rLast hd)) <;> simp [hst1] at h1' hr
      · have hinj_all : Function.Injective (fun r : Fin d => pos (C.1 r)) := fun r₁ r₂ heq => by
          have hact : ∀ r : Fin d, (st.2 (C.1 r)).isRight = true := fun r => by
            have h1' := congrFun (congrArg Prod.snd hmk_vis) (C.1 r)
            simp only [projStar] at h1'
            rw [mkLevelVisStar_apply hm st.1 C.2 V (rLast hd) r] at h1'
            by_cases h0 : st.1.1 = 0
            · simp only [h0, ↓reduceDIte] at h1'
              cases hst1 : st.2 (C.1 r) <;> simp [hst1] at h1' ⊢
            · simp only [h0, htm, ↓reduceDIte] at h1'
              by_cases hrl : r = rLast hd
              · subst hrl; simp only [↓reduceIte] at h1'
                cases hst1 : st.2 (C.1 (rLast hd)) <;> simp [hst1] at h1' ⊢
              · simp only [hrl, ↓reduceIte] at h1'
                cases hst1 : st.2 (C.1 r) <;> simp [hst1] at h1' ⊢
          by_contra hne
          exact hpos_spec.1 (C.1 r₁) (C.1 r₂) (hact r₁) (hact r₂) (fun hc => hne (C.2 hc)) heq
        exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj_all), fun _ _ => rfl⟩
    obtain ⟨π, hπ⟩ := hpi_ex
    let L : OrdList d a0 a1 g Block := (C, V, ⟨v, hvK⟩, π)
    have hord_eq : ordStar hd hm mkE st.1 L = st := by
      refine Prod.ext rfl (funext fun c => ?_)
      have hproj_c := congrFun (congrArg Prod.snd hmk_vis) c
      simp only [projStar] at hproj_c
      by_cases hex : ∃ r : Fin d, C.1 r = c
      · rcases hex with ⟨r, rfl⟩
        rw [ordStar_apply hd hm mkE st.1 L r]
        rw [mkLevelVisStar_apply hm st.1 C.2 V (rLast hd) r] at hproj_c
        cases hstc : st.2 (C.1 r) with
        | inl u =>
          cases u; rw [hstc] at hproj_c
          by_cases h0 : st.1.1 = 0
          · simp [h0] at hproj_c
          · simp only [h0, ↓reduceDIte] at hproj_c ⊢
            by_cases htm : st.1.1 = 2 * m
            · simp only [htm, ↓reduceDIte] at hproj_c ⊢
              by_cases hrl : r = rLast hd
              · simp [hrl]
              · simp [hrl] at hproj_c
            · simp only [htm, ↓reduceDIte] at hproj_c ⊢
              by_cases hrl : r = rLast hd <;> simp [hrl] at hproj_c
        | inr p =>
          rcases p with ⟨t', vis, km⟩
          have hkm : km = (KMark.shift (d := d))^[pos (C.1 r)] v := hpos_spec.2 (C.1 r) t' vis km hstc
          have hπr : π r = pos (C.1 r) := hπ r (by simp [hstc])
          rw [hstc] at hproj_c
          by_cases h0 : st.1.1 = 0
          · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hproj_c ⊢
            exact ⟨hproj_c.1, Prod.ext hproj_c.2 (by rw [hkm, hπr])⟩
          · simp only [h0, ↓reduceDIte] at hproj_c ⊢
            by_cases htm : st.1.1 = 2 * m
            · simp only [htm, ↓reduceDIte] at hproj_c ⊢
              by_cases hrl : r = rLast hd
              · simp [hrl] at hproj_c
              · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hproj_c ⊢
                exact ⟨hproj_c.1, Prod.ext hproj_c.2 (by rw [hkm, hπr])⟩
            · simp only [htm, ↓reduceDIte] at hproj_c ⊢
              by_cases hrl : r = rLast hd
              · subst hrl
                simp only [↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hproj_c ⊢
                exact ⟨hproj_c.1, Prod.ext hproj_c.2 (by rw [hkm, hπr])⟩
              · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hproj_c ⊢
                exact ⟨hproj_c.1, Prod.ext hproj_c.2 (by rw [hkm, hπr])⟩
      · push Not at hex
        rw [ordStar_apply_not_mem hd hm mkE st.1 L hex]
        rw [mkLevelVisStar_apply_not_mem hm st.1 C.1 V (rLast hd) hex] at hproj_c
        cases hstc : st.2 c with
        | inl u => cases u; rfl
        | inr _ => simp [hstc] at hproj_c
    have hwpos : 0 < w st.1 L := by
      rcases hCV with hf | hdef
      · exact fullPlusDeficitWeight_pos_of_full hd i st.1 hf
      · exact fullPlusDeficitWeight_pos_of_deficient hd i hdef
    change st ∈ B.stars
    rw [← hord_eq]
    exact mem_ordListToBalancedStars_stars hd hm spec.side spec.allowedStar spec.isClosed_allowedStar
      spec.nonempty_allowedStar spec.star_bipartite spec.star_deg spec.star_extend
      mkE w (fullPlusDeficitWeight_nonneg hd i) hpos_ex hallow
      (fullPlusDeficitWeight_balanced hd mkE i) st.1 L hwpos
  -- Build a `B.FullObs (ballFinset R) nbits nmarks` matching `x₀` on `ballFinset R`!
  let f₀ : B.BareAssign (RWord.ballFinset (Col := Fin (d + 1)) R) :=
    ⟨fun u =>
      if hp : (x₀.1.1 u.1).1 = true then
        some ⟨spec.bareStarAt x₀.1.1 u.1, hstar_in_B u.1 (Finset.mem_filter.mpr ⟨u.2, hp⟩)⟩
      else none, by
      refine ⟨⟨RWord.mem_ballFinset (by simp [RWord.nil]), by simp [x₀.2.1.1]⟩, fun u hu0 hsome => ?_,
        fun u s hfu c hnb => ?_⟩
      · have hp : (x₀.1.1 u.1).1 = true := by by_contra h; simp [h] at hsome
        exact ⟨(isFinSubtree_ballFinset R).2 u.1 u.2 hu0, by simp [x₀.2.1.2.2.1 u.1 hu0 hp]⟩
      · have hp : (x₀.1.1 u.1).1 = true := by by_contra h; simp [h] at hfu
        simp only [hp, ↓reduceDIte, Option.some.injEq] at hfu
        have hst : s.1 = spec.bareStarAt x₀.1.1 u.1 := (congrArg Subtype.val hfu).symm
        rw [hst]
        by_cases hcp : (x₀.1.1 (u.1.neighbor c)).1 = true
        · simp only [bareStarAt, hcp, ↓reduceIte, ↓reduceDIte, Option.some.injEq]
          exact ⟨⟨spec.bareStarAt x₀.1.1 (u.1.neighbor c), hstar_in_B _ (Finset.mem_filter.mpr ⟨hnb, hcp⟩)⟩,
            rfl, rfl, by simp [bareStarAt, hp, RWord.neighbor_invol, RWord.edgeWord_symm]⟩
        · have hcf : (x₀.1.1 (u.1.neighbor c)).1 = false := Bool.eq_false_iff.mpr hcp
          simp [bareStarAt, hcf]⟩
  have hact_f₀ : B.activeSet f₀ = Act0 := by
    ext u; simp only [BalancedStars.mem_activeSet, Act0, Finset.mem_filter, f₀]
    constructor
    · rintro ⟨huB, hne⟩
      refine ⟨huB, by by_contra hp; simp [hp] at hne⟩
    · rintro ⟨huB, hp⟩
      exact ⟨huB, by simp [hp]⟩
  let o₀ : B.FullObs (RWord.ballFinset (Col := Fin (d + 1)) R) nbits nmarks :=
    ⟨f₀,
     (fun u k => x₀.1.2.1 u.1 k.1,
      fun j => ⟨fun u => x₀.1.2.2 u.1 j.1, by
        simp only [BalancedStars.ValidMarks, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u v hpos hle
        have hu0 : u.1 ∈ Act0 := hact_f₀ ▸ u.2
        have hv0 : v.1 ∈ Act0 := hact_f₀ ▸ v.2
        exact x₀.2.2.2.2 u.1 v.1 j.1
          (Finset.mem_filter.mp hu0).2
          (Finset.mem_filter.mp hv0).2 hpos hle⟩)⟩
  obtain ⟨y, hyS, hry⟩ := B.exists_tree_realizing_obs (isFinSubtree_ballFinset R) o₀
  have hpres_y : ∀ u ∈ RWord.ballFinset (Col := Fin (d + 1)) R, (y.1.1 u).1 = (x₀.1.1 u).1 := fun u hu => by
    have hf := congrFun (congrArg Subtype.val (congrArg Sigma.fst hry)) ⟨u, hu⟩
    simp only [BalancedStars.readObs, o₀, f₀] at hf
    by_cases hp : (x₀.1.1 u).1 = true
    · by_cases hpy : (y.1.1 u).1 = true
      · exact hpy.trans hp.symm
      · simp [hp, hpy] at hf
    · by_cases hpy : (y.1.1 u).1 = true
      · simp [hp, hpy] at hf
      · exact (Bool.eq_false_iff.mpr hpy).trans (Bool.eq_false_iff.mpr hp).symm
  have hstar_y : ∀ u ∈ RWord.ballFinset (Col := Fin (d + 1)) R, (x₀.1.1 u).1 = true →
      spec.bareStarAt y.1.1 u = spec.bareStarAt x₀.1.1 u := fun u hu hp => by
    have hf := congrFun (congrArg Subtype.val (congrArg Sigma.fst hry)) ⟨u, hu⟩
    have hpy : (y.1.1 u).1 = true := (hpres_y u hu).trans hp
    simp only [BalancedStars.readObs, o₀, f₀, hp, hpy, ↓reduceDIte, Option.some.injEq] at hf
    exact congrArg Subtype.val hf
  have hbits_y : ∀ u ∈ RWord.ballFinset (Col := Fin (d + 1)) R, ∀ k < nbits,
      y.1.2.1 u k = x₀.1.2.1 u k := fun u hu k hk => by
    by_cases hp : (x₀.1.1 u).1 = true
    · have hpy : (y.1.1 u).1 = true := (hpres_y u hu).trans hp
      have huA : u ∈ B.activeSet f₀ := hact_f₀ ▸ Finset.mem_filter.mpr ⟨hu, hp⟩
      have hro1 : (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks y hyS).1 = f₀ :=
        congrArg Sigma.fst hry
      have hro2 := (Sigma.ext_iff.mp hry).2
      have hb_eq : ∀ (f₁ f₂ : B.BareAssign (RWord.ballFinset R))
          (p₁ : (B.activeSet f₁ → Fin nbits → Bool) × ((j : Fin nmarks) → BalancedStars.ValidMarks (d := d) (B.activeSet f₁) j.1))
          (p₂ : (B.activeSet f₂ → Fin nbits → Bool) × ((j : Fin nmarks) → BalancedStars.ValidMarks (d := d) (B.activeSet f₂) j.1)),
          f₁ = f₂ → HEq p₁ p₂ →
          ∀ (u1 : B.activeSet f₁) (u2 : B.activeSet f₂), u1.1 = u2.1 → p₁.1 u1 ⟨k, hk⟩ = p₂.1 u2 ⟨k, hk⟩ := by
        rintro f₁ _ p₁ p₂ rfl hp' u1 u2 hu'
        cases eq_of_heq hp'; cases Subtype.ext hu'; rfl
      exact hb_eq _ _ _ _ hro1 hro2
        ⟨u, B.mem_activeSet.mpr ⟨hu, by simp [BalancedStars.readObs, hpy]⟩⟩ ⟨u, huA⟩ rfl
    · have hfx : (x₀.1.1 u).1 = false := Bool.eq_false_iff.mpr hp
      have hfy : (y.1.1 u).1 = false := (hpres_y u hu).trans hfx
      rw [(y.2.2.2.1 u hfy).1 k, (x₀.2.2.2.1 u hfx).1 k]
  have hmarks_y : ∀ u ∈ RWord.ballFinset (Col := Fin (d + 1)) R, ∀ j < nmarks,
      y.1.2.2 u j = x₀.1.2.2 u j := fun u hu j hj => by
    by_cases hp : (x₀.1.1 u).1 = true
    · have hpy : (y.1.1 u).1 = true := (hpres_y u hu).trans hp
      have huA : u ∈ B.activeSet f₀ := hact_f₀ ▸ Finset.mem_filter.mpr ⟨hu, hp⟩
      have hro1 : (B.readObs (RWord.ballFinset R) (isFinSubtree_ballFinset R) nbits nmarks y hyS).1 = f₀ :=
        congrArg Sigma.fst hry
      have hro2 := (Sigma.ext_iff.mp hry).2
      have hm_eq : ∀ (f₁ f₂ : B.BareAssign (RWord.ballFinset R))
          (p₁ : (B.activeSet f₁ → Fin nbits → Bool) × ((j : Fin nmarks) → BalancedStars.ValidMarks (d := d) (B.activeSet f₁) j.1))
          (p₂ : (B.activeSet f₂ → Fin nbits → Bool) × ((j : Fin nmarks) → BalancedStars.ValidMarks (d := d) (B.activeSet f₂) j.1)),
          f₁ = f₂ → HEq p₁ p₂ →
          ∀ (u1 : B.activeSet f₁) (u2 : B.activeSet f₂), u1.1 = u2.1 →
          (p₁.2 ⟨j, hj⟩).1 u1 = (p₂.2 ⟨j, hj⟩).1 u2 := by
        rintro f₁ _ p₁ p₂ rfl hp' u1 u2 hu'
        cases eq_of_heq hp'; cases Subtype.ext hu'; rfl
      exact hm_eq _ _ _ _ hro1 hro2
        ⟨u, B.mem_activeSet.mpr ⟨hu, by simp [BalancedStars.readObs, hpy]⟩⟩ ⟨u, huA⟩ rfl
    · have hfx : (x₀.1.1 u).1 = false := Bool.eq_false_iff.mpr hp
      have hfy : (y.1.1 u).1 = false := (hpres_y u hu).trans hfx
      rw [(y.2.2.2.1 u hfy).2 j, (x₀.2.2.2.1 u hfx).2 j]
  have hyO : y ∈ O := hball_sub y hpres_y hstar_y hbits_y hmarks_y
  exact ⟨B.mkTreeMarkovCharge, B.mkTreeMarkovCharge_nonneg, B.mkTreeMarkovCharge_invariant,
    B.mkTreeMarkovCharge_pos_of_mem_supp hO hyO hyS⟩


end Charges
end Paper3
