import Paper3.AssemblyEmb

/-!
# Paper 3, §7.1: Forest-family proofs for `TreeSpec` and the central minimal space `Q₀ ↔ Q₁`
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

/-! ### 2. Forest-family lemmas for `TreeSpec` and the central `Q₀ ↔ Q₁` forest -/

/-- Any `TreeSpec d` presented as color-matchings is an `IsForestFamily`. -/
theorem isForestFamily_treeSpec {d : ℕ} [NeZero d] (spec : TreeSpec d) :
    IsForestFamily (fun c : spec.Col => ClopenEmb.matchingOfColor (ClopenEmb.id _) spec.toColorGraph c) := by
  let M : spec.Col → NamedMatching (FullTree spec) :=
    fun c => ClopenEmb.matchingOfColor (ClopenEmb.id _) spec.toColorGraph c
  have hstep : ∀ (ℓ : spec.Col × Bool) (x : FullTree spec) (hx : x ∈ (stepMap M ℓ).dom.1),
      x ∈ spec.toColorGraph.active ℓ.1 ∧ ((stepMap M ℓ).equiv ⟨x, hx⟩).1 = spec.fullTurn ℓ.1 x := by
    rintro ⟨c, b⟩ x hx
    cases b with
    | false =>
      obtain ⟨a, ⟨ha, ha0⟩, rfl⟩ := hx
      exact ⟨ha, ClopenEmb.matchingOfColor_apply (ClopenEmb.id _) spec.toColorGraph c a ⟨ha, ha0⟩ ⟨a, ⟨ha, ha0⟩, rfl⟩⟩
    | true =>
      obtain ⟨a, ⟨ha, ha1⟩, rfl⟩ := hx
      exact ⟨ha, ClopenEmb.matchingOfColor_symm_apply (ClopenEmb.id _) spec.toColorGraph c a ⟨ha, ha1⟩ ⟨a, ⟨ha, ha1⟩, rfl⟩⟩
  have hwalk : ∀ (w : List (spec.Col × Bool)) (x : FullTree spec) (hx : x ∈ (wordMap M w).dom.1),
      ((wordMap M w).equiv ⟨x, hx⟩).1 = spec.walkEnd (w.map Prod.fst) x ∧
      (∀ (k : ℕ) (hk : k < (w.map Prod.fst).length),
        spec.walkEnd ((w.map Prod.fst).take k) x ∈ spec.toColorGraph.active (w.map Prod.fst)[k]) ∧
      (IsReduced w → (w.map Prod.fst).IsChain (· ≠ ·)) := by
    intro w
    induction w with
    | nil =>
      intro x _; exact ⟨rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim, fun _ => List.isChain_nil⟩
    | cons ℓ rest ih =>
      intro x hx
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ) (wordMap M rest) x).mp hx
      obtain ⟨hact0, hturn0⟩ := hstep ℓ x h1.1
      have hx1 : spec.fullTurn ℓ.1 x ∈ (wordMap M rest).dom.1 := hturn0 ▸ h1.2
      obtain ⟨hend, hact_r, hchain_r⟩ := ih (spec.fullTurn ℓ.1 x) hx1
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, walkEnd, ← hend]
        change ((wordMap M rest).equiv ⟨((stepMap M ℓ).equiv ⟨x, h1.1⟩).1, h1.2⟩).1 = _
        have hsub : (⟨((stepMap M ℓ).equiv ⟨x, h1.1⟩).1, h1.2⟩ : (wordMap M rest).dom.1) =
            ⟨spec.fullTurn ℓ.1 x, hx1⟩ := Subtype.ext hturn0
        exact congrArg (fun z => ((wordMap M rest).equiv z).1) hsub
      · intro k hk
        cases k with
        | zero => simpa [walkEnd] using hact0
        | succ k' =>
          have hk' : k' < (rest.map Prod.fst).length := by simp at hk ⊢; omega
          simpa [walkEnd] using hact_r k' hk'
      · intro hred
        cases rest with
        | nil => simp
        | cons ℓ' tail =>
          have hch_t := hchain_r hred.2
          simp only [List.map_cons, List.isChain_cons_cons]
          refine ⟨?_, hch_t⟩
          intro hceq
          have hs_x : spec.toColorGraph.side x = ℓ.2 := by
            rcases ℓ with ⟨c, b⟩
            have h1a := h1.1
            cases b
            · rcases h1a with ⟨a, ⟨_, ha0⟩, rfl⟩; exact ha0
            · rcases h1a with ⟨a, ⟨_, ha1⟩, rfl⟩; exact ha1
          have hdom' : spec.fullTurn ℓ.1 x ∈ (stepMap M ℓ').dom.1 :=
            ((ClopenPartialMap.mem_trans_dom (stepMap M ℓ') (wordMap M tail) _).mp hx1).1
          have hs_y : spec.toColorGraph.side (spec.fullTurn ℓ.1 x) = ℓ'.2 := by
            rcases ℓ' with ⟨c', b'⟩
            cases b'
            · rcases hdom' with ⟨a, ⟨_, ha0⟩, rfl⟩; exact ha0
            · rcases hdom' with ⟨a, ⟨_, ha1⟩, rfl⟩; exact ha1
          have hch : spec.toColorGraph.side (spec.fullTurn ℓ.1 x) = !spec.toColorGraph.side x :=
            spec.toColorGraph.changes ℓ.1 x hact0
          rw [hs_x, hs_y] at hch
          exact hred.1 (Prod.ext hceq.symm hch)
  intro w hwne hwred x hx hfix
  obtain ⟨hend, hact, hchain⟩ := hwalk w x hx
  have hl := hchain hwred
  have hpos : 0 < (w.map Prod.fst).length := by simp [List.length_pos_of_ne_nil hwne]
  obtain ⟨hpres, hcoords⟩ := spec.walkEnd_coords x (w.map Prod.fst) hl hact
  have hnil := (hcoords RWord.nil).2
  rw [← hend, hfix, spec.foldr_step_nil (w.map Prod.fst) hl] at hnil
  have hdm := congrFun hnil ((w.map Prod.fst).length - 1)
  have hdist : RWord.dist RWord.nil ⟨w.map Prod.fst, hl⟩ = (w.map Prod.fst).length := RWord.dist_nil _
  exact x.2.2.2.2 RWord.nil ⟨w.map Prod.fst, hl⟩ ((w.map Prod.fst).length - 1) x.2.1.1 hpres
    (by omega) (by omega) hdm

/-- Central minimal forest on `P ⊕ P`: `id` (`false`) and an aperiodic homeomorphism `L` (`true`)
between `Q₀` and `Q₁` form an `IsForestFamily`. -/
theorem isForestFamily_centerQ {P : Type*} [TopologicalSpace P] (L : P ≃ₜ P)
    (haper : ∀ (q : P) (n : ℕ), 0 < n → L^[n] q ≠ q) :
    let e0 := ClopenEmb.inl P P
    let e1 := ClopenEmb.inr P P
    let U : {S : Set P // IsClopen S} := ⟨Set.univ, isClopen_univ⟩
    have hdisj : Disjoint (e0.imageClopen U).1 (e1.imageClopen U).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    let fId : U.1 ≃ₜ U.1 := Homeomorph.refl _
    let fL : U.1 ≃ₜ U.1 :=
      { toFun := fun x => ⟨L x.1, trivial⟩
        invFun := fun y => ⟨L.symm y.1, trivial⟩
        left_inv := fun x => Subtype.ext (L.left_inv x.1)
        right_inv := fun y => Subtype.ext (L.right_inv y.1)
        continuous_toFun := Continuous.subtype_mk (L.continuous.comp continuous_subtypeVal) _
        continuous_invFun := Continuous.subtype_mk (L.symm.continuous.comp continuous_subtypeVal) _ }
    IsForestFamily (fun b : Bool => if b = false then ClopenEmb.matching e0 e1 U U hdisj fId
      else ClopenEmb.matching e0 e1 U U hdisj fL) := by
  intro e0 e1 U hdisj fId fL
  let M : Bool → NamedMatching (P ⊕ P) := fun b =>
    if b = false then ClopenEmb.matching e0 e1 U U hdisj fId
    else ClopenEmb.matching e0 e1 U U hdisj fL
  have hstep_eval : ∀ (ℓ : Bool × Bool) (x : P ⊕ P) (hx : x ∈ (stepMap M ℓ).dom.1),
      (ℓ.2 = false → ∃ q : P, x = Sum.inl q ∧
        ((stepMap M ℓ).equiv ⟨x, hx⟩).1 = Sum.inr (if ℓ.1 = false then q else L q)) ∧
      (ℓ.2 = true → ∃ q : P, x = Sum.inr q ∧
        ((stepMap M ℓ).equiv ⟨x, hx⟩).1 = Sum.inl (if ℓ.1 = false then q else L.symm q)) := by
    rintro ⟨a, b⟩ x hx
    cases a <;> cases b <;> constructor <;> intro hb <;> cases hb
    · rcases hx with ⟨q, _, rfl⟩
      exact ⟨q, rfl, ClopenEmb.matching_apply e0 e1 U U hdisj fId ⟨q, trivial⟩ ⟨q, trivial, rfl⟩⟩
    · rcases hx with ⟨q, _, rfl⟩
      exact ⟨q, rfl, ClopenEmb.matching_symm_apply e0 e1 U U hdisj fId ⟨q, trivial⟩ ⟨q, trivial, rfl⟩⟩
    · rcases hx with ⟨q, _, rfl⟩
      exact ⟨q, rfl, ClopenEmb.matching_apply e0 e1 U U hdisj fL ⟨q, trivial⟩ ⟨q, trivial, rfl⟩⟩
    · rcases hx with ⟨q, _, rfl⟩
      exact ⟨q, rfl, ClopenEmb.matching_symm_apply e0 e1 U U hdisj fL ⟨q, trivial⟩ ⟨q, trivial, rfl⟩⟩
  -- Every reduced word of length `2 * k` (`k ≥ 1`) starting at `Sum.inl q` is determined by its first letter!
  have heven_Q0 : ∀ (k : ℕ) (w : List (Bool × Bool)), w.length = 2 * k → IsReduced w →
      ∀ (q : P) (hq : Sum.inl q ∈ (wordMap M w).dom.1),
        (w = [] → ((wordMap M w).equiv ⟨Sum.inl q, hq⟩).1 = Sum.inl q) ∧
        ∀ ℓ₁ tail, w = ℓ₁ :: tail →
          (ℓ₁.1 = true ∧ ((wordMap M w).equiv ⟨Sum.inl q, hq⟩).1 = Sum.inl (L^[k] q)) ∨
          (ℓ₁.1 = false ∧ ((wordMap M w).equiv ⟨Sum.inl q, hq⟩).1 = Sum.inl (L.symm^[k] q)) := by
    intro k
    induction k with
    | zero =>
      intro w hlen _ q hq
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw; exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
    | succ k ih =>
      intro w hlen hred q hq
      rcases w with _ | ⟨ℓ₁, _ | ⟨ℓ₂, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      have hlen_r : rest.length = 2 * k := by simp at hlen; omega
      have hred_r : IsReduced rest := by cases rest with | nil => trivial | cons _ _ => exact hred.2.2
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₁) (wordMap M (ℓ₂ :: rest)) (Sum.inl q)).mp hq
      have h12 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₂) (wordMap M rest) _).mp h1.2
      have hℓ1_b : ℓ₁.2 = false := by
        cases hb : ℓ₁.2
        · rfl
        · obtain ⟨_, hq', _⟩ := (hstep_eval ℓ₁ (Sum.inl q) h1.1).2 hb; cases hq'
      obtain ⟨q1, hq1, hst1⟩ := (hstep_eval ℓ₁ (Sum.inl q) h1.1).1 hℓ1_b
      injection hq1 with hq1; subst hq1
      have hℓ2_b : ℓ₂.2 = true := by
        cases hb : ℓ₂.2
        · obtain ⟨_, hq', _⟩ := (hstep_eval ℓ₂ _ h12.1).1 hb; rw [hst1] at hq'; cases hq'
        · rfl
      obtain ⟨q2, hq2, hst2⟩ := (hstep_eval ℓ₂ _ h12.1).2 hℓ2_b
      rw [hst1] at hq2; injection hq2 with hq2
      have hne_a : ℓ₂.1 ≠ ℓ₁.1 := fun ha => hred.1 (Prod.ext ha (by simp [invLetter, hℓ1_b, hℓ2_b]))
      let q' : P := if ℓ₂.1 = false then q2 else L.symm q2
      have hq'_dom : Sum.inl q' ∈ (wordMap M rest).dom.1 := hst2 ▸ h12.2
      have hstep_tot : ((wordMap M (ℓ₁ :: ℓ₂ :: rest)).equiv ⟨Sum.inl q, hq⟩).1 =
          ((wordMap M rest).equiv ⟨Sum.inl q', hq'_dom⟩).1 := by
        have hsub : (⟨((stepMap M ℓ₂).equiv ⟨((stepMap M ℓ₁).equiv ⟨Sum.inl q, h1.1⟩).1, h12.1⟩).1, h12.2⟩ :
            (wordMap M rest).dom.1) = ⟨Sum.inl q', hq'_dom⟩ := Subtype.ext hst2
        exact congrArg (fun z => ((wordMap M rest).equiv z).1) hsub
      have hih := ih rest hlen_r hred_r q' hq'_dom
      refine ⟨(fun h => by cases h), fun ℓ₁' tail' hEq => ?_⟩
      injection hEq with hℓeq _; subst hℓeq
      cases rest with
      | nil =>
        have hk0 : k = 0 := by simp at hlen_r; omega
        subst hk0
        rcases ha1 : ℓ₁.1 with _ | _ <;> rcases ha2 : ℓ₂.1 with _ | _
        · exact (hne_a (ha2.trans ha1.symm)).elim
        · right; refine ⟨rfl, ?_⟩; rw [hstep_tot, hih.1 rfl]; simp [q', ha2, ← hq2, ha1]
        · left; refine ⟨rfl, ?_⟩; rw [hstep_tot, hih.1 rfl]; simp [q', ha2, ← hq2, ha1]
        · exact (hne_a (ha2.trans ha1.symm)).elim
      | cons ℓ₃ tail =>
        have hℓ3_dom : Sum.inl q' ∈ (stepMap M ℓ₃).dom.1 :=
          ((ClopenPartialMap.mem_trans_dom (stepMap M ℓ₃) (wordMap M tail) _).mp hq'_dom).1
        have hℓ3_b : ℓ₃.2 = false := by
          cases hb : ℓ₃.2
          · rfl
          · obtain ⟨_, hq', _⟩ := (hstep_eval ℓ₃ _ hℓ3_dom).2 hb; cases hq'
        have hne23 : ℓ₃.1 ≠ ℓ₂.1 := fun ha => hred.2.1 (Prod.ext ha (by simp [invLetter, hℓ2_b, hℓ3_b]))
        rcases ha1 : ℓ₁.1 with _ | _ <;> rcases ha2 : ℓ₂.1 with _ | _
        · exact (hne_a (ha2.trans ha1.symm)).elim
        · have ha3 : ℓ₃.1 = false := by cases h3 : ℓ₃.1; rfl; exact (hne23 (h3.trans ha2.symm)).elim
          rcases hih.2 ℓ₃ tail rfl with ⟨h3t, _⟩ | ⟨_, hrestS⟩
          · rw [ha3] at h3t; cases h3t
          · right; refine ⟨rfl, ?_⟩
            have hq'eq : q' = L.symm q := by simp [q', ha2, ← hq2, ha1]
            rw [hstep_tot, hrestS, hq'eq, ← Function.iterate_succ_apply]
        · have ha3 : ℓ₃.1 = true := by cases h3 : ℓ₃.1; exact (hne23 (h3.trans ha2.symm)).elim; rfl
          rcases hih.2 ℓ₃ tail rfl with ⟨_, hrestL⟩ | ⟨h3f, _⟩
          · left; refine ⟨rfl, ?_⟩
            have hq'eq : q' = L q := by simp [q', ha2, ← hq2, ha1]
            rw [hstep_tot, hrestL, hq'eq, ← Function.iterate_succ_apply]
          · rw [ha3] at h3f; cases h3f
        · exact (hne_a (ha2.trans ha1.symm)).elim
  -- Every walk alternates `Sum.inl ↔ Sum.inr`, so any closed walk has even length!
  have hparity : ∀ (w : List (Bool × Bool)) (x : P ⊕ P) (hx : x ∈ (wordMap M w).dom.1),
      ((wordMap M w).equiv ⟨x, hx⟩).1.isLeft = xor x.isLeft (w.length % 2 == 1) := by
    intro w
    induction w with
    | nil => intro x _; simp [wordMap, ClopenPartialMap.refl]; rfl
    | cons ℓ rest ih =>
      intro x hx
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ) (wordMap M rest) x).mp hx
      have hflip : (((stepMap M ℓ).equiv ⟨x, h1.1⟩).1).isLeft = !x.isLeft := by
        cases hb : ℓ.2
        · obtain ⟨q, rfl, hst⟩ := (hstep_eval ℓ x h1.1).1 hb; rw [hst]; rfl
        · obtain ⟨q, rfl, hst⟩ := (hstep_eval ℓ x h1.1).2 hb; rw [hst]; rfl
      have h2 := ih _ h1.2
      change (((wordMap M rest).equiv ⟨((stepMap M ℓ).equiv ⟨x, h1.1⟩).1, h1.2⟩).1).isLeft = _
      rw [h2, hflip, List.length_cons]
      cases x.isLeft <;> rcases Nat.mod_two_eq_zero_or_one rest.length with h | h <;> simp [h, Nat.add_mod]
  -- Now no nonempty reduced closed walk fixes ANY `Sum.inl q`!
  have hno_Q0 : ∀ (w : List (Bool × Bool)), w ≠ [] → IsReduced w →
      ∀ (q : P) (hq : Sum.inl q ∈ (wordMap M w).dom.1), ((wordMap M w).equiv ⟨Sum.inl q, hq⟩).1 ≠ Sum.inl q := by
    intro w hwne hwred q hq hfix
    have hp := hparity w (Sum.inl q) hq
    rw [hfix] at hp
    have heven : w.length % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one w.length with h | h
      · exact h
      · simp [h] at hp
    have hlen : w.length = 2 * (w.length / 2) := by omega
    have hkpos : 0 < w.length / 2 := by have := List.length_pos_of_ne_nil hwne; omega
    have he := heven_Q0 (w.length / 2) w hlen hwred q hq
    cases w with
    | nil => exact hwne rfl
    | cons ℓ₁ rest =>
      rcases he.2 ℓ₁ rest rfl with ⟨_, hL⟩ | ⟨_, hS⟩
      · rw [hfix] at hL; exact haper q (Nat.succ rest.length / 2) hkpos (Sum.inl.inj hL).symm
      · rw [hfix] at hS
        have hq' : L.symm^[Nat.succ rest.length / 2] q = q := (Sum.inl.inj hS).symm
        have hinv : ∀ n (p : P), L^[n] (L.symm^[n] p) = p := fun n => by
          induction n with
          | zero => intro _; rfl
          | succ n ihn => intro p; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', L.apply_symm_apply, ihn]
        have hLfix : L^[Nat.succ rest.length / 2] q = q := by
          conv_lhs => rw [← hq']
          exact hinv _ q
        exact haper q _ hkpos hLfix
  -- Finally, reduce any closed walk starting at `Sum.inr q` to `Q₀` by strong induction on `w.length`!
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hwne hwred x hx hfix
    cases x with
    | inl q => exact hno_Q0 w hwne hwred q hx hfix
    | inr q =>
      cases w with
      | nil => exact hwne rfl
      | cons ℓ₁ rest =>
        have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₁) (wordMap M rest) (Sum.inr q)).mp hx
        have hℓ1_b : ℓ₁.2 = true := by
          cases hb : ℓ₁.2
          · obtain ⟨_, hq', _⟩ := (hstep_eval ℓ₁ (Sum.inr q) h1.1).1 hb; cases hq'
          · rfl
        obtain ⟨q1, hq1, hst1⟩ := (hstep_eval ℓ₁ (Sum.inr q) h1.1).2 hℓ1_b
        injection hq1 with hq1; subst hq1
        let q' : P := if ℓ₁.1 = false then q else L.symm q
        have hrest_ne : rest ≠ [] := by
          intro hr; subst hr
          have : ((wordMap M [ℓ₁]).equiv ⟨Sum.inr q, hx⟩).1 = Sum.inl q' := hst1
          rw [this] at hfix; cases hfix
        -- Split `rest = mid ++ [ℓ_last]`!
        let mid := rest.dropLast
        let ℓ_last := rest.getLast hrest_ne
        have hrest_eq : rest = mid ++ [ℓ_last] := (List.dropLast_append_getLast hrest_ne).symm
        by_cases hlast_inv : ℓ_last = invLetter ℓ₁
        · -- `mid` is a shorter nonempty reduced closed walk at `Sum.inl q'`!
          have hmid_ne : mid ≠ [] := by
            intro hm
            have hr1 : rest = [ℓ_last] := by rw [hrest_eq, hm]; rfl
            rw [hr1] at hwred; exact hwred.1 hlast_inv
          have hred_mid : IsReduced mid := by
            have hred_r : IsReduced rest := by cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => exact hwred.2
            rw [hrest_eq] at hred_r
            exact isReduced_take hred_r mid.length |> fun h => by
              rwa [List.take_left' rfl] at h
          have hq'_rest : Sum.inl q' ∈ (wordMap M (mid ++ [ℓ_last])).dom.1 := by
            rw [← hrest_eq]; exact hst1 ▸ h1.2
          have hq'_mid : Sum.inl q' ∈ (wordMap M mid).dom.1 :=
            ((wordMap_append_dom M mid [ℓ_last] (Sum.inl q')).mp hq'_rest).1
          have hmid_end : ((wordMap M mid).equiv ⟨Sum.inl q', hq'_mid⟩).1 = Sum.inl q' := by
            -- Apply `ℓ_last = invLetter ℓ₁` to `mid_end` → gives `Sum.inr q`, and `invLetter ℓ₁` sends `Sum.inl q'` to `Sum.inr q`!
            have hlast_dom : ((wordMap M mid).equiv ⟨Sum.inl q', hq'_mid⟩).1 ∈ (wordMap M [ℓ_last]).dom.1 :=
              ((wordMap_append_dom M mid [ℓ_last] (Sum.inl q')).mp hq'_rest).2
            have happ := wordMap_append_apply M mid [ℓ_last] hq'_rest
            have htot : ((wordMap M (mid ++ [ℓ_last])).equiv ⟨Sum.inl q', hq'_rest⟩).1 = Sum.inr q := by
              have hcast : ∀ (u₁ u₂ : List (Bool × Bool)), u₁ = u₂ →
                  ∀ (h1' : Sum.inl q' ∈ (wordMap M u₁).dom.1) (h2' : Sum.inl q' ∈ (wordMap M u₂).dom.1),
                    ((wordMap M u₁).equiv ⟨Sum.inl q', h1'⟩).1 = ((wordMap M u₂).equiv ⟨Sum.inl q', h2'⟩).1 := by
                rintro _ _ rfl _ _; rfl
              rw [hcast _ _ hrest_eq.symm hq'_rest (hst1 ▸ h1.2)]
              have hsub : (⟨Sum.inl q', hst1 ▸ h1.2⟩ : (wordMap M rest).dom.1) =
                  ⟨((stepMap M ℓ₁).equiv ⟨Sum.inr q, h1.1⟩).1, h1.2⟩ := Subtype.ext hst1.symm
              rw [hsub]; exact hfix
            rw [htot] at happ
            have hstep_last : ((stepMap M ℓ_last).equiv
                ⟨((wordMap M mid).equiv ⟨Sum.inl q', hq'_mid⟩).1,
                  ((ClopenPartialMap.mem_trans_dom _ _ _).mp hlast_dom).1⟩).1 = Sum.inr q := happ.symm
            obtain ⟨hq_inv, hq_inv_eq⟩ := stepMap_inv_apply M ℓ_last
              ((ClopenPartialMap.mem_trans_dom _ _ _).mp hlast_dom).1
            have hinv_inv : invLetter ℓ_last = ℓ₁ := by
              rw [hlast_inv]; rcases ℓ₁ with ⟨a, b⟩; simp [invLetter]
            have hcast2 : ∀ (a b : Bool × Bool), a = b →
                ∀ (ha : Sum.inr q ∈ (stepMap M a).dom.1) (hb : Sum.inr q ∈ (stepMap M b).dom.1),
                  ((stepMap M a).equiv ⟨Sum.inr q, ha⟩).1 = ((stepMap M b).equiv ⟨Sum.inr q, hb⟩).1 := by
              rintro _ _ rfl _ _; rfl
            have hdom_inv : Sum.inr q ∈ (stepMap M (invLetter ℓ_last)).dom.1 := hstep_last ▸ hq_inv
            have hsub3 : (⟨Sum.inr q, hdom_inv⟩ : (stepMap M (invLetter ℓ_last)).dom.1) = ⟨_, hq_inv⟩ :=
              Subtype.ext hstep_last.symm
            calc ((wordMap M mid).equiv ⟨Sum.inl q', hq'_mid⟩).1
                = ((stepMap M (invLetter ℓ_last)).equiv ⟨_, hq_inv⟩).1 := hq_inv_eq.symm
              _ = ((stepMap M (invLetter ℓ_last)).equiv ⟨Sum.inr q, hdom_inv⟩).1 :=
                  congrArg (fun z => ((stepMap M (invLetter ℓ_last)).equiv z).1) hsub3.symm
              _ = ((stepMap M ℓ₁).equiv ⟨Sum.inr q, h1.1⟩).1 := hcast2 _ _ hinv_inv hdom_inv h1.1
              _ = Sum.inl q' := hst1
          exact hno_Q0 mid hmid_ne hred_mid q' hq'_mid hmid_end
        · -- `rest ++ [ℓ₁]` is a nonempty reduced closed walk at `Sum.inl q'`!
          have hrot_ne : rest ++ [ℓ₁] ≠ [] := by simp
          have hrot_red : IsReduced (rest ++ [ℓ₁]) := by
            have hred_r : IsReduced rest := by
              cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => exact hwred.2
            have hjoin : ∀ (u : List (Bool × Bool)) (hu : u ≠ []),
                IsReduced u → ℓ₁ ≠ invLetter (u.getLast hu) → IsReduced (u ++ [ℓ₁]) := by
              intro u
              induction u with
              | nil => intro hu; exact (hu rfl).elim
              | cons a t iht =>
                cases t with
                | nil => intro _ _ hne; exact ⟨hne, trivial⟩
                | cons b t' =>
                  intro _ hru hne
                  exact ⟨hru.1, iht (List.cons_ne_nil b t') hru.2 (by simpa using hne)⟩
            refine hjoin rest hrest_ne hred_r fun h => hlast_inv ?_
            have h' := congrArg invLetter h
            have hinv_invol : ∀ u : Bool × Bool, invLetter (invLetter u) = u := by
              rintro ⟨a, b⟩; simp [invLetter]
            rw [hinv_invol] at h'
            exact h'.symm
          have hq'_rest : Sum.inl q' ∈ (wordMap M rest).dom.1 := hst1 ▸ h1.2
          have hrest_end : ((wordMap M rest).equiv ⟨Sum.inl q', hq'_rest⟩).1 = Sum.inr q := by
            have hsub : (⟨Sum.inl q', hq'_rest⟩ : (wordMap M rest).dom.1) =
                ⟨((stepMap M ℓ₁).equiv ⟨Sum.inr q, h1.1⟩).1, h1.2⟩ := Subtype.ext hst1.symm
            rw [hsub]; exact hfix
          have hq'_rot : Sum.inl q' ∈ (wordMap M (rest ++ [ℓ₁])).dom.1 :=
            (wordMap_append_dom M rest [ℓ₁] (Sum.inl q')).mpr
              ⟨hq'_rest, hrest_end.symm ▸ (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₁) (ClopenPartialMap.refl _) _).mpr ⟨h1.1, trivial⟩⟩
          have hrot_fix : ((wordMap M (rest ++ [ℓ₁])).equiv ⟨Sum.inl q', hq'_rot⟩).1 = Sum.inl q' := by
            rw [wordMap_append_apply M rest [ℓ₁] hq'_rot]
            have hsub : (⟨((wordMap M rest).equiv ⟨Sum.inl q', ((wordMap_append_dom M rest [ℓ₁] _).mp hq'_rot).1⟩).1,
                ((ClopenPartialMap.mem_trans_dom _ _ _).mp ((wordMap_append_dom M rest [ℓ₁] _).mp hq'_rot).2).1⟩ :
                (stepMap M ℓ₁).dom.1) = ⟨Sum.inr q, h1.1⟩ := Subtype.ext hrest_end
            change ((stepMap M ℓ₁).equiv _).1 = Sum.inl q'
            rw [hsub]; exact hst1
          exact hno_Q0 (rest ++ [ℓ₁]) hrot_ne hrot_red q' hq'_rot hrot_fix


end Assembly
end Paper3
