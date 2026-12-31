import Paper11.FansY

/-!
# Paper 11, stage 2 of the construction of `Y` (Section 7.4)

For each of the two cases we go through the slices and choose swaps that keep the graph a forest and stay close to the swaps of Lemma 13. The maps at infinity
come last. The new edges at infinity of the case `e` meet each line over `γ_e` in one point, so they create no cycle.
-/

namespace Paper11

open Set Function Filter Topology Paper3 PartialForests BlockTreeSpec Charges

/-- The link of two injective maps with disjoint ranges is an involution. -/
theorem isInv_link {X Z : Type*} {f g : Z → X} (hf : Injective f) (hg : Injective g) (hd : ∀ z z', f z ≠ g z') : IsInv (range f ∪ range g) (link f g) := by
  refine ⟨fun x => ?_, ?_, fun x hx => link_off (fun h => hx (Or.inl h)) fun h => hx (Or.inr h)⟩
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [link_left hf, link_right hg hd]
    · by_cases h' : x ∈ range g
      · obtain ⟨z, rfl⟩ := h'
        rw [link_right hg hd, link_left hf]
      · rw [link_off h h', link_off h h']
  · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · rw [link_left hf]; exact Or.inr ⟨z, rfl⟩
    · rw [link_right hg hd]; exact Or.inl ⟨z, rfl⟩

namespace Frame

variable {p : Par} (S : Frame p)

/-- The line of a point over one of the two lines of `D`, and nothing for the other points. -/
noncomputable def lineOf : SSpace S.B (p.Qu false) → Option (Bool × p.Qu false × S.B.P)
  | ((D.line e k, y), x) => some (e, y, (S.B.Λ ^ (-k)) x)
  | _ => none

theorem lineOf_step (u : SSpace S.B (p.Qu false)) : S.lineOf (SSpace.step S.B (p.Qu false) u) = S.lineOf u := by
  rcases u with ⟨⟨(⟨n, j⟩ | ⟨e, k⟩ | _), y⟩, x⟩
  · rfl
  · change some (e, y, (S.B.Λ ^ (-(k + 1))) (S.B.Λ x)) = some (e, y, (S.B.Λ ^ (-k)) x)
    have h : (S.B.Λ ^ (-(k + 1))) (S.B.Λ x) = (S.B.Λ ^ (-k)) x := by
      have h1 : S.B.Λ ^ (-k) = S.B.Λ ^ (-(k + 1)) * S.B.Λ := by rw [← zpow_add_one]; congr 1; ring
      rw [h1]; rfl
    rw [h]
  · rfl

theorem lineOf_turnS (b : Bool) (u : SSpace S.B (p.Qu false)) : S.lineOf (S.turnS b u) = S.lineOf u := by
  cases b
  · rfl
  · exact S.lineOf_step u

theorem lineOf_turnS_symm (b : Bool) (u : SSpace S.B (p.Qu false)) : S.lineOf ((S.turnS b).symm u) = S.lineOf u := by
  rw [← S.lineOf_turnS b ((S.turnS b).symm u), Homeomorph.apply_symm_apply]

/-- The line of a vertex. -/
noncomputable def lineAt : S.Y → Option (Bool × p.Qu false × S.B.P)
  | ⟨.ss _, u⟩ => S.lineOf u
  | _ => none

/-- The edges of stage 1 stay in their lines. -/
theorem lineAt_one {n : N1 p} {y : S.Y} (hy : y ∈ S.one.act n) : S.lineAt (S.one.t n y) = S.lineAt y := by
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
  · rcases S.act_old.1 hy with ⟨c, rfl, -⟩ | ⟨rfl, h⟩
    · rw [show q = (q.1, q.2) from rfl, one_old]; rfl
    · rw [show S.old i q = S.old i ((⟨q.1, h⟩ : p.Th i).1, q.2) from rfl, one_term]; rfl
  · rcases S.act_xx.1 hy with ⟨rfl, rfl⟩ | rfl
    · rw [show q = (q.1, q.2) from rfl, one_term']; rfl
    · by_cases h : s = i
      · subst h; rw [one_rj']; rfl
      · obtain rfl : s = !i := Bool.eq_not.2 h
        rw [one_rj]; rfl
  · obtain ⟨b, rfl⟩ := S.act_ss.1 hy
    cases s
    · rw [one_ss]; exact S.lineOf_turnS b u
    · rw [one_ss']; exact S.lineOf_turnS_symm b u
  · obtain ⟨b, rfl⟩ := S.act_kk.1 hy
    cases s
    · rw [one_kk]; rfl
    · rw [one_kk']; rfl

theorem lineAt_slice {e : Bool} {n : ℕ} {y : S.Y} (hy : y ∈ (S.fS e).sl n ∪ (S.fJ e).sl n) : S.lineAt y = none := by
  rcases hy with ⟨⟨⟨u, y⟩, x⟩, hu, rfl⟩ | ⟨z, -, rfl⟩
  · obtain rfl : u = D.cyc n (SSpace.pos e n) := hu
    rfl
  · rfl

theorem lineAt_inf (e : Bool) (y : p.Qu false × S.B.P) : S.lineAt ((S.fS e).inf y) = some (e, y) := by
  change some (e, y.1, (S.B.Λ ^ (-(0 : ℤ))) y.2) = _
  rw [neg_zero, zpow_zero]; rfl

theorem inj_fS (e : Bool) : Injective (S.fS e).inf := fun y y' h => by
  have h1 := S.lineAt_inf e y
  rw [h, lineAt_inf] at h1
  exact (congrArg Prod.snd (Option.some.inj h1)).symm

theorem inj_fJ (e : Bool) : Injective (S.fJ e).inf := fun y y' h => by
  have h1 := (S.fJ e).ret_inf y
  rw [h, (S.fJ e).ret_inf] at h1
  exact h1.symm

theorem inf_ne (e : Bool) (y y' : p.Qu false × S.B.P) : (S.fS e).inf y ≠ ((S.fJ e).inf ∘ S.gInf e) y' := fun h =>
  disjoint_left.1 (S.fans_disjoint e) ((S.fS e).inf_mem y) (h ▸ (S.fJ e).inf_mem _)

/-- The two maps at infinity. -/
noncomputable def infSys : Sys Bool S.Y where
  act e := range (S.fS e).inf ∪ range ((S.fJ e).inf ∘ S.gInf e)
  t e := link (S.fS e).inf ((S.fJ e).inf ∘ S.gInf e)
  inv e := isInv_link (S.inj_fS e) ((S.inj_fJ e).comp (S.gInf e).injective) (S.inf_ne e)

/-- The result of stage 2: for each case one swap of the two fans that respects the slices and is `g_∞` at infinity. -/
structure Two (S : Frame p) where
  map : Bool → S.Y → S.Y
  swap : ∀ e, IsSwap (S.fS e).whole (S.fJ e).whole (map e)
  carries : ∀ e, Carries S.κ S.κ (S.fS e).whole (map e)
  slices : ∀ e n, ∀ y ∈ (S.fS e).sl n, map e y ∈ (S.fJ e).sl n
  inf : ∀ e y, map e ((S.fS e).inf y) = (S.fJ e).inf (S.gInf e y)

namespace Two

variable {S} (T : S.Two)

/-- The edges of stage 2. -/
noncomputable def sys : Sys Bool S.Y := ⟨fun e => (S.fS e).whole ∪ (S.fJ e).whole, T.map, fun e => (T.swap e).isInv⟩

theorem top : T.sys.Top := ⟨fun e => (S.fS e).isClopen_whole.union (S.fJ e).isClopen_whole, fun e => (T.swap e).cont⟩

end Two

/-- **Stage 2.** The maps exist, and the graph is a forest. -/
theorem exists_two : ∃ T : S.Two, (S.one.sum T.sys).Forest := by
  classical
  -- the swaps of Lemma 13
  have h0 : ∀ e, ∃ θ : ℕ → S.Y → S.Y, (∀ n, IsSwap ((S.fS e).sl n) ((S.fJ e).sl n) (θ n)) ∧ (∀ n, Carries S.κ S.κ ((S.fS e).sl n) (θ n)) ∧
      Fan.Follows (S.fS e) (S.fJ e) (S.gInf e) θ := fun e =>
    Fan.exists_follows (S.fans_disjoint e) (fun n => S.fillsOn_sub _) (fun n => S.fillsOn_sub _) fun V hV n => S.pair_slices e hV n
  choose θ₀ hθ₀ hc₀ hf₀ using h0
  let : MetricSpace S.Y := TopologicalSpace.metrizableSpaceMetric S.Y
  let A : Bool × ℕ → Set S.Y := fun j => (S.fS j.1).sl j.2
  let B : Bool × ℕ → Set S.Y := fun j => (S.fJ j.1).sl j.2
  let σ : ∀ j : Bool × ℕ, SwapSpace S.κ S.κ (A j) (B j) := fun j => ⟨⟨θ₀ j.1 j.2, (hθ₀ j.1 j.2).cont⟩, hθ₀ j.1 j.2, hc₀ j.1 j.2⟩
  -- nearby swaps without cycles
  obtain ⟨θ, hθN, hθF⟩ := exists_family (κ := fun _ => S.κ) (κ' := fun _ => S.κ) (A := A) (B := B) S.top_one S.forest_one
    (fun j => (S.fS j.1).isClopen_sl j.2) (fun j => (S.fJ j.1).isClopen_sl j.2)
    (fun j => (S.fans_disjoint j.1).mono ((S.fS j.1).sl_subset _) ((S.fJ j.1).sl_subset _)) (fun j => S.fillsOn_sub _) (fun j => S.fillsOn_sub _)
    (N := fun j => Metric.ball (σ j) (1 / (j.2 + 1))) (fun j => Metric.isOpen_ball) fun j => ⟨σ j, Metric.mem_ball_self (by positivity)⟩
  let θ' : Bool → ℕ → S.Y → S.Y := fun e n => (θ (e, n)).1
  have h1 : ∀ e n, IsSwap ((S.fS e).sl n) ((S.fJ e).sl n) (θ' e n) := fun e n => (θ (e, n)).2.1
  have h2 : ∀ e n, Carries S.κ S.κ ((S.fS e).sl n) (θ' e n) := fun e n => (θ (e, n)).2.2
  have h3 : ∀ e, Fan.Follows (S.fS e) (S.fJ e) (S.gInf e) (θ' e) := fun e => by
    refine (hf₀ e).of_close (fun n => (hθ₀ e n).left) (fun n => (h1 e n).left) fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x _
    have h4 : dist (θ (e, n)).1 (σ (e, n)).1 < 1 / ((n : ℝ) + 1) := hθN (e, n)
    refine lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := (θ (e, n)).1) (g := (σ (e, n)).1) x) (h4.trans_le (le_trans ?_ hN.le))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  let T : S.Two :=
    { map := fun e => Fan.join (S.fS e) (S.fJ e) (S.gInf e) (θ' e)
      swap := fun e => Fan.isSwap_join (S.fans_disjoint e) (h1 e) (h3 e)
      carries := fun e => Fan.carries_join (S.fans_disjoint e) (h1 e) (h2 e) (h3 e) (fun V hV n => S.pair_slices e hV n) fun V hV => S.pair_wholes e hV
      slices := fun e n y hy => by rw [Fan.join_slice (S.fans_disjoint e) (Or.inl hy)]; exact (h1 e n).left y hy
      inf := fun e y => Fan.join_inf (S.fans_disjoint e) y }
  refine ⟨T, ?_⟩
  -- the graph with separate names for the slices and for the maps at infinity
  let Q : Sys (N1 p ⊕ ((Bool × ℕ) ⊕ Bool)) S.Y := S.one.sum ((Sys.ofSwaps θ).sum S.infSys)
  let new : Set (N1 p ⊕ ((Bool × ℕ) ⊕ Bool)) := {n | ∃ e, n = .inr (.inr e)}
  have hold : ∀ n ∉ new, ∀ y ∈ Q.act n, S.lineAt (Q.t n y) = S.lineAt y := by
    rintro (n | (⟨e, n⟩ | e)) hn y hy
    · exact S.lineAt_one hy
    · have h4 := (h1 e n).mem hy
      exact (S.lineAt_slice h4).trans (S.lineAt_slice hy).symm
    · exact absurd ⟨e, rfl⟩ hn
  have hends : ∀ n ∈ new, ∀ y ∈ Q.act n, S.lineAt y ≠ none → ∃ e z, n = .inr (.inr e) ∧ y = (S.fS e).inf z := by
    rintro _ ⟨e, rfl⟩ y (⟨z, rfl⟩ | ⟨z, rfl⟩) h
    · exact ⟨e, z, rfl, rfl⟩
    · exact absurd rfl h
  have hQ : Q.Forest := by
    refine Sys.Forest.attach (S := new) (L := {y | S.lineAt y ≠ none}) S.lineAt ?_ ?_ (fun n hn y hy _ => hold n hn y hy) ?_ ?_
    · refine hθF.pullback id (fun | .inl n => .inl n | .inr (.inl j) => .inr j | .inr (.inr e) => .inr (e, 0)) ?_ ?_ ?_
      · intro n m hnm h
        by_cases hn : n ∈ (newᶜ : Set _)
        · by_cases hm : m ∈ (newᶜ : Set _)
          · exfalso
            rcases n with n | (j | e)
            · rcases m with m | (j' | e')
              · exact hnm (congrArg _ (Sum.inl.inj h))
              · cases h
              · exact hm ⟨e', rfl⟩
            · rcases m with m | (j' | e')
              · cases h
              · have h' : (Sum.inr j : N1 p ⊕ (Bool × ℕ)) = Sum.inr j' := h
                exact hnm (by rw [Sum.inr.inj h'])
              · exact hm ⟨e', rfl⟩
            · exact hn ⟨e, rfl⟩
          · rw [Sys.only_act_of_notMem hm]; exact disjoint_empty _
        · rw [Sys.only_act_of_notMem hn]; exact empty_disjoint _
      · intro n y hy
        by_cases hn : n ∈ (newᶜ : Set _)
        · rw [Sys.only_act hn] at hy
          rcases n with n | (j | e)
          · exact hy
          · exact hy
          · exact absurd ⟨e, rfl⟩ hn
        · rw [Sys.only_act_of_notMem hn] at hy; exact hy.elim
      · intro n y hy
        by_cases hn : n ∈ (newᶜ : Set _)
        · rw [Sys.only_t hn]
          rcases n with n | (j | e)
          · rfl
          · rfl
          · exact absurd ⟨e, rfl⟩ hn
        · rw [Sys.only_act_of_notMem hn] at hy; exact hy.elim
    · intro n hn y hy
      change S.lineAt (Q.t n y) ≠ none ↔ S.lineAt y ≠ none
      rw [hold n hn y hy]
    · rintro _ ⟨e, rfl⟩ y (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · change S.lineAt (link _ _ _) ≠ none ↔ ¬ S.lineAt _ ≠ none
        rw [link_left (S.inj_fS e), lineAt_inf]
        exact ⟨fun h => absurd rfl h, fun h => absurd (Option.some_ne_none _) h⟩
      · change S.lineAt (link _ _ _) ≠ none ↔ ¬ S.lineAt _ ≠ none
        rw [link_right ((S.inj_fJ e).comp (S.gInf e).injective) (S.inf_ne e), lineAt_inf]
        exact ⟨fun _ h => h rfl, fun _ => Option.some_ne_none _⟩
    · intro n hn m hm y hy y' hy' hyL hyL' h
      obtain ⟨e, z, rfl, rfl⟩ := hends n hn y hy hyL
      obtain ⟨e', z', rfl, rfl⟩ := hends m hm y' hy' hyL'
      rw [lineAt_inf, lineAt_inf] at h
      cases h
      exact ⟨rfl, rfl⟩
  -- one name for each case
  refine hQ.merge (fun | .inl n => .inl n | .inr (.inl j) => .inr j.1 | .inr (.inr e) => .inr e) ?_
  rintro (n | e) y hy
  · exact ⟨.inl n, rfl, hy, rfl⟩
  · rcases hy with hy | hy
    · rcases (S.fS e).cover y hy with ⟨z, rfl⟩ | ⟨n, hn⟩
      · refine ⟨.inr (.inr e), rfl, Or.inl ⟨z, rfl⟩, ?_⟩
        change link _ _ _ = Fan.join _ _ _ _ _
        rw [link_left (S.inj_fS e), Fan.join_inf (S.fans_disjoint e)]; rfl
      · exact ⟨.inr (.inl (e, n)), rfl, Or.inl hn, (Fan.join_slice (θ := θ' e) (g := S.gInf e) (S.fans_disjoint e) (Or.inl hn)).symm⟩
    · rcases (S.fJ e).cover y hy with ⟨z, rfl⟩ | ⟨n, hn⟩
      · refine ⟨.inr (.inr e), rfl, Or.inr ⟨(S.gInf e).symm z, by rw [comp_apply, Homeomorph.apply_symm_apply]⟩, ?_⟩
        change link _ _ _ = Fan.join _ _ _ _ _
        rw [Fan.join_inf' (S.fans_disjoint e)]
        have h4 := link_right ((S.inj_fJ e).comp (S.gInf e).injective) (S.inf_ne e) ((S.gInf e).symm z)
        rwa [comp_apply, Homeomorph.apply_symm_apply] at h4
      · exact ⟨.inr (.inl (e, n)), rfl, Or.inr hn, (Fan.join_slice (θ := θ' e) (g := S.gInf e) (S.fans_disjoint e) (Or.inr hn)).symm⟩

end Frame

end Paper11
