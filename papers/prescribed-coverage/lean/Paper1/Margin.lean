import Paper1.Count

/-!
# Paper 1: the thin layer, the change of partners, and the margin after removal (Section 4.5)
-/

namespace Paper1

variable {V : Type*} [TopologicalSpace V] {G : SimpleGraph V} {W : Set V} {m : V → V}

/-- Choosing one vertex from each component is injective. -/
theorem card_le_of_pick {S T : Finset V} {C : Finset (Finset V)} {W' : Set V}
    (hC : ∀ c ∈ C, IsOddComp G W' S c) (h : ∀ c ∈ C, ∃ u ∈ c, u ∈ T) : C.card ≤ T.card := by
  classical
  choose f hf1 hf2 using h
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun c => f c.1 c.2)
    (fun c _ => Finset.mem_coe.2 (hf2 c.1 c.2)) ?_
  intro c _ d _ hcd
  have hcd' : f c.1 c.2 = f d.1 d.2 := hcd
  exact Subtype.ext ((hC _ c.2).eq_of_mem (hC _ d.2) (hf1 c.1 c.2) (hcd' ▸ hf1 d.1 d.2))

section

variable {Q : Finset V} {ray : V → ℕ → V} {k : ℕ} {N : ℕ → V → Set V} {lam : V → V → V → V}
  {A : V → Set V}

/-- **The change of partners** (Section 4.5). `X` is a set of cut vertices over one vertex `w`,
within distance `τ` of `Z`. Follow the lift of the ray at `w` from each of them for `2 j₀ + 1` steps,
to a point farther than `τ + 1`, and exchange the two kinds of edges on it. This frees all of `X`, and every
other vertex up to distance `τ + 1` keeps a partner. So the components inside distance `τ` have only
`|S_in| - |X|` partners in the cut. In the text `t = τ + 1` is the number of the thin layer. -/
theorem Removed.inner_count (H : Removed G W m Q ray k N lam A) (hm : IsMatchingOn G W m)
    {S : Finset V} {C : Finset (Finset V)} (hS : ∀ x ∈ S, x ∈ W \ gone Q A)
    (hC : ∀ c ∈ C, IsOddComp G (W \ gone Q A) S c) {τ : ℕ} (hτ : τ + 3 ≤ k) {w : V} (hw : w ∈ W)
    {j₀ K : ℕ} (hK : 2 * j₀ + 2 ≤ K) {X : Finset V} (hXS : X ⊆ S)
    (hX : ∀ x ∈ X, x ∈ ball G W (gone Q A) τ ∧ x ∈ N K w)
    (hfar : ∀ x ∈ X, liftPath lam (ray w) x (2 * j₀ + 1) ∉ ball G W (gone Q A) (τ + 1))
    {Cin : Finset (Finset V)} {Sin : Finset V}
    (hCin : ∀ c ∈ Cin, c ∈ C ∧ ∀ u ∈ c, u ∈ ball G W (gone Q A) τ)
    (hSin : ∀ s ∈ S, s ∈ ball G W (gone Q A) (τ + 1) → s ∈ Sin) :
    Cin.card + X.card ≤ Sin.card := by
  classical
  have hN := H.isLift
  have hρ := H.rays w hw
  let p : V → ℕ → V := fun x i => liftPath lam (ray w) x i
  have pmem : ∀ x ∈ X, ∀ i ≤ 2 * j₀ + 1, p x i ∈ N 1 (ray w i) := fun x hx i hi =>
    hN.mono (by omega) _ (hN.path_mem hρ (hX x hx).2 i (by omega))
  have padj : ∀ x ∈ X, ∀ i < 2 * j₀ + 1, G.Adj (p x i) (p x (i + 1)) := fun x hx i hi =>
    hN.path_adj hρ (hX x hx).2 i (by omega)
  have pinj : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ≤ 2 * j₀ + 1, ∀ i' ≤ 2 * j₀ + 1, p x i = p x' i' →
      i = i' ∧ x = x' := fun x hx x' hx' i hi i' hi' h =>
    hN.path_inj hρ (hX x hx).2 (hX x' hx').2 i (by omega) i' (by omega) h
  have psur : ∀ x ∈ X, ∀ i ≤ 2 * j₀ + 1, p x i ∈ W \ gone Q A := fun x hx i hi =>
    ⟨hN.sub _ _ (pmem x hx i hi), H.survive hw (hX x hx).2 (hS x (hXS hx)).2 i (by omega)⟩
  -- `On u`: the vertex lies on one of the paths. `Rel u u'`: they are partners after the change.
  let On : V → Prop := fun u => ∃ x ∈ X, ∃ i ≤ 2 * j₀ + 1, p x i = u
  let Rel : V → V → Prop := fun u u' =>
    (∃ x ∈ X, ∃ a, a < j₀ ∧ ((u = p x (2 * a + 1) ∧ u' = p x (2 * a + 2)) ∨
      (u = p x (2 * a + 2) ∧ u' = p x (2 * a + 1)))) ∨
    (¬ On u ∧ ¬ On u' ∧ ∃ y ∈ W, u ∈ N 1 y ∧ u' ∈ N 1 (m y) ∧ u' = lam y (m y) u)
  have sym : ∀ u u', Rel u u' → Rel u' u := by
    rintro u u' (⟨x, hx, a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, h2, y, hy, h3, h4, h5⟩)
    · exact Or.inl ⟨x, hx, a, ha, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inl ⟨x, hx, a, ha, Or.inl ⟨h2, h1⟩⟩
    · refine Or.inr ⟨h2, h1, m y, hm.mem y hy, h4, ?_, ?_⟩
      · rw [hm.invol y hy]
        exact h3
      · rw [hm.invol y hy, h5, hN.back y (m y) u hy (hm.mem y hy) (hm.adj y hy) h3]
  have func : ∀ u u₁ u₂, Rel u u₁ → Rel u u₂ → u₁ = u₂ := by
    rintro u u₁ u₂ (⟨x, hx, a, ha, h⟩ | ⟨h1, _, y, hy, h3, _, h5⟩)
      (⟨x', hx', a', ha', h'⟩ | ⟨h1', _, y', hy', h3', _, h5'⟩)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · obtain ⟨e1, e2⟩ := pinj x hx x' hx' _ (by omega) _ (by omega) (h1.symm.trans h1')
        have e3 : a = a' := by omega
        rw [h2, h2', e2, e3]
      · obtain ⟨e1, _⟩ := pinj x hx x' hx' _ (by omega) _ (by omega) (h1.symm.trans h1')
        omega
      · obtain ⟨e1, _⟩ := pinj x hx x' hx' _ (by omega) _ (by omega) (h1.symm.trans h1')
        omega
      · obtain ⟨e1, e2⟩ := pinj x hx x' hx' _ (by omega) _ (by omega) (h1.symm.trans h1')
        have e3 : a = a' := by omega
        rw [h2, h2', e2, e3]
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨x, hx, 2 * a + 1, by omega, h1.symm⟩ h1'
      · exact absurd ⟨x, hx, 2 * a + 2, by omega, h1.symm⟩ h1'
    · rcases h' with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact absurd ⟨x', hx', 2 * a' + 1, by omega, h2.symm⟩ h1
      · exact absurd ⟨x', hx', 2 * a' + 2, by omega, h2.symm⟩ h1
    · have e : y = y' := hN.disj _ _ _ (hN.anti _ _ h3) (hN.anti _ _ h3')
      rw [h5, h5', e]
  have rel_adj : ∀ u u', Rel u u' → G.Adj u u' := by
    rintro u u' (⟨x, hx, a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, y, hy, h3, _, h5⟩)
    · rw [h1, h2]; exact padj x hx (2 * a + 1) (by omega)
    · rw [h1, h2]; exact (padj x hx (2 * a + 1) (by omega)).symm
    · rw [h5]; exact hN.adj y (m y) u hy (hm.mem y hy) (hm.adj y hy) h3
  have rel_sur : ∀ u u', u ∉ gone Q A → Rel u u' → u' ∈ W \ gone Q A := by
    rintro u u' hu (⟨x, hx, a, ha, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, _, y, hy, h3, h4, h5⟩)
    · rw [h2]; exact psur x hx _ (by omega)
    · rw [h2]; exact psur x hx _ (by omega)
    · refine ⟨hN.sub _ _ h4, ?_⟩
      have h := H.survive hy h3 hu 1 le_rfl
      have e0 : ray y 0 = y := (H.rays y hy).zero
      have e1 : ray y 1 = m y := by
        have := (H.rays y hy).partner 0
        simpa [e0] using this
      have e2 : liftPath lam (ray y) u 1 = lam (ray y 0) (ray y 1) u := rfl
      rw [e2, e0, e1, ← h5] at h
      exact h
  have notX : ∀ u u', Rel u u' → u' ∉ X := by
    rintro u u' (⟨x, hx, a, ha, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, h2, _⟩) hu'
    · obtain ⟨e, _⟩ := pinj u' hu' x hx 0 (by omega) (2 * a + 2) (by omega) h2
      omega
    · obtain ⟨e, _⟩ := pinj u' hu' x hx 0 (by omega) (2 * a + 1) (by omega) h2
      omega
    · exact h2 ⟨u', hu', 0, by omega, rfl⟩
  -- up to distance `τ + 1` only the vertices of `X` are unmatched after the change
  have ex : ∀ u, u ∈ ball G W (gone Q A) (τ + 1) → u ∉ X → ∃ u', Rel u u' := by
    intro u huτ huX
    by_cases hOn : On u
    · obtain ⟨x, hx, i, hi, rfl⟩ := hOn
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact huX hx
      have hiJ : i ≠ 2 * j₀ + 1 := by
        rintro rfl
        exact hfar x hx huτ
      obtain ⟨a, rfl | rfl⟩ := i.even_or_odd'
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        exact ⟨p x (2 * b + 1), Or.inl ⟨x, hx, b, by omega, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨p x (2 * a + 2), Or.inl ⟨x, hx, a, by omega, Or.inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨y, _, hy, hyN⟩ := H.over (τ + 1) (by omega) u huτ
      have hy2 : u ∈ N 2 y := hN.mono (by omega) _ hyN
      have h1 : u ∈ N 1 y := hN.anti _ _ hy2
      have hmy := hm.mem y hy
      have h4 := hN.step 1 y (m y) u hy hmy (hm.adj y hy) hy2
      refine ⟨lam y (m y) u, Or.inr ⟨hOn, ?_, y, hy, h1, h4, rfl⟩⟩
      rintro ⟨x, hx, i, hi, hxi⟩
      apply hOn
      have hback : lam (m y) y (p x i) = u := by
        rw [hxi]
        exact hN.back y (m y) u hy hmy (hm.adj y hy) h1
      have hray : m y = ray w i := by
        refine hN.disj _ _ (p x i) ?_ (hN.anti _ _ (pmem x hx i hi))
        rw [hxi]
        exact hN.anti _ _ h4
      obtain ⟨a, rfl | rfl⟩ := i.even_or_odd'
      · refine ⟨x, hx, 2 * a + 1, by omega, ?_⟩
        have hy' : ray w (2 * a + 1) = y := by rw [hρ.partner a, ← hray, hm.invol y hy]
        change lam (ray w (2 * a)) (ray w (2 * a + 1)) (p x (2 * a)) = u
        rw [hy', ← hray]
        exact hback
      · refine ⟨x, hx, 2 * a, by omega, ?_⟩
        have hy' : ray w (2 * a) = y := hm.inj (hρ.mem _) hy (by rw [← hρ.partner a, hray])
        have h := hN.path_back hρ (hX x hx).2 (2 * a) (by omega)
        rw [hy', ← hray] at h
        exact h.symm.trans hback
  have key : ∀ c ∈ Cin, ∃ s ∈ Sin, s ∉ X ∧ ∃ u ∈ c, Rel u s := by
    intro c hc
    obtain ⟨hcC, hcτ⟩ := hCin c hc
    have hcomp := hC c hcC
    have hex : ∀ u, ∃ u', u ∈ c → Rel u u' := fun u => by
      by_cases hu : u ∈ c
      · obtain ⟨u', h⟩ := ex u (ball_mono (Nat.le_succ τ) (hcτ u hu)) fun h => hcomp.disj u hu (hXS h)
        exact ⟨u', fun _ => h⟩
      · exact ⟨u, fun h => absurd h hu⟩
    choose μ hμ using hex
    have hnot : ∃ u ∈ c, μ u ∉ c := by
      by_contra hcon
      have hin : ∀ u ∈ c, μ u ∈ c := fun u hu => by_contra fun h => hcon ⟨u, hu, h⟩
      have heven := even_card_of_involution hin
        (fun u hu h => (rel_adj _ _ (hμ u hu)).ne h.symm)
        (fun u hu => func _ _ _ (hμ _ (hin u hu)) (sym _ _ (hμ u hu)))
      exact (Nat.not_even_iff_odd.2 hcomp.odd) heven
    obtain ⟨u, hu, huc⟩ := hnot
    have hrel := hμ u hu
    have hsur := rel_sur u (μ u) (hcomp.sub u hu).2 hrel
    have hsS : μ u ∈ S :=
      (hcomp.closed u hu (μ u) hsur (rel_adj _ _ hrel)).resolve_left huc
    exact ⟨μ u, hSin _ hsS (ball_succ_of_adj (hcτ u hu) hsur.1 (rel_adj _ _ hrel)),
      notX _ _ hrel, u, hu, hrel⟩
  choose f hf hfX g hg hgr using key
  have h1 : (Cin.attach.image (fun c => f c.1 c.2)).card = Cin.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro c d hcd
    have hcd' : f c.1 c.2 = f d.1 d.2 := hcd
    have e : g c.1 c.2 = g d.1 d.2 :=
      func (f c.1 c.2) _ _ (sym _ _ (hgr c.1 c.2)) (by rw [hcd']; exact sym _ _ (hgr d.1 d.2))
    exact Subtype.ext ((hC _ (hCin _ c.2).1).eq_of_mem (hC _ (hCin _ d.2).1) (hg c.1 c.2)
      (by rw [e]; exact hg d.1 d.2))
  have h2 : Disjoint (Cin.attach.image (fun c => f c.1 c.2)) X := by
    rw [Finset.disjoint_left]
    intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hs
    exact hfX c.1 c.2
  rw [← h1, ← Finset.card_union_of_disjoint h2]
  refine Finset.card_le_card (Finset.union_subset ?_ ?_)
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hs
    exact hf c.1 c.2
  · intro x hx
    exact hSin x (hXS hx) (ball_mono (Nat.le_succ τ) (hX x hx).1)

end

/-- **Sections 4.4 and 4.5, with explicit constants.** The number `b` bounds the size of the ball of
radius one around the pattern, and `D` bounds the degrees over that ball. The new margin
`min (e / 2) (γ / (2 * c₀))` depends only on `e`, `D`, `b` and the choice of `l`. Only the depth `k`
depends on the pattern and on the rays. -/
theorem margin_after_removal_explicit {e : ℝ} (he : 0 < e) (hT : TutteMargin G W e)
    (hm : IsMatchingOn G W m) (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {Q : Finset V}
    (hQW : ∀ q ∈ Q, q ∈ W) {ray : V → ℕ → V} (hray : ∀ v ∈ W, IsRay G m W v (ray v)) {D : ℕ}
    (hD0 : 0 < D) {b c₀ γ : ℝ} {l : ℕ} (hb0 : 0 < b) (hb : ((ball G W (Q : Set V) 1).ncard : ℝ) ≤ b)
    (hc₀ : c₀ = 2 * (D : ℝ) / e) (hl : 2 * c₀ * b ≤ l)
    (hγ : γ = 1 / (2 * b * ((l : ℝ) + 1))) :
    ∃ k : ℕ, ∀ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
      Removed G W m Q ray k N lam A →
      (∀ a ∈ ball G W (Q : Set V) 1, ∀ z ∈ N 1 a, {b | b ∈ W ∧ G.Adj z b}.ncard ≤ D) →
      TutteMargin G (W \ gone Q A) (min (e / 2) (γ / (2 * c₀))) := by
  classical
  have hfin := ball_finite hlf Q.finite_toSet (fun q hq => hQW q (Finset.mem_coe.1 hq))
  let B₁ : Finset V := (hfin 1).1.toFinset
  have hB₁ : ∀ y, y ∈ B₁ ↔ y ∈ ball G W (Q : Set V) 1 := fun y => (hfin 1).1.mem_toFinset
  have hB₁b : (B₁.card : ℝ) ≤ b := by
    rw [Set.ncard_eq_toFinset_card _ (hfin 1).1] at hb
    exact hb
  have hD1 : (0 : ℝ) < D := by exact_mod_cast hD0
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℕ, 2 * c₀ / γ ≤ r ∧ 0 < r :=
    ⟨⌈2 * c₀ / γ⌉₊, Nat.le_ceil _, Nat.ceil_pos.2 (by positivity)⟩
  -- follow each ray far enough to leave the region
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ w ∈ ball G W (Q : Set V) (l + 1),
      ∃ j, 2 * j + 1 ≤ L ∧ ray w (2 * j + 1) ∉ ball G W (Q : Set V) (l + 1 + r) := by
    have h1 : ∀ w, ∃ j, w ∈ ball G W (Q : Set V) (l + 1) →
        ray w (2 * j + 1) ∉ ball G W (Q : Set V) (l + 1 + r) := by
      intro w
      by_cases hw : w ∈ ball G W (Q : Set V) (l + 1)
      · have hρ := hray w ((hfin _).2 hw)
        by_contra hcon
        have hall : ∀ j, ray w (2 * j + 1) ∈ ball G W (Q : Set V) (l + 1 + r) := fun j =>
          by_contra fun h => hcon ⟨j, fun _ => h⟩
        have hinj : Function.Injective (fun j : ℕ => ray w (2 * j + 1)) := fun a a' h => by
          have := hρ.inj h
          omega
        exact Set.infinite_range_of_injective hinj
          ((hfin (l + 1 + r)).1.subset (by rintro _ ⟨j, rfl⟩; exact hall j))
      · exact ⟨0, fun h => absurd h hw⟩
    choose jj hjj using h1
    refine ⟨(hfin (l + 1)).1.toFinset.sup (fun w => 2 * jj w + 1), fun w hw =>
      ⟨jj w, ?_, hjj w hw⟩⟩
    exact Finset.le_sup (f := fun w => 2 * jj w + 1) ((hfin (l + 1)).1.mem_toFinset.2 hw)
  refine ⟨l + 1 + r + L + 2, ?_⟩
  intro N lam A H hD S C hS hC
  have hN := H.isLift
  have hZW : gone Q A ⊆ W := by
    rintro z ⟨q, hq, hz⟩
    exact hN.sub _ _ (H.deep q hq hz)
  let F : Finset V := S ∪ C.biUnion id
  have hF : ∀ u, u ∈ F ↔ u ∈ S ∨ ∃ c ∈ C, u ∈ c := fun u => by simp [F]
  have hFW : ∀ u ∈ F, u ∈ W \ gone Q A := by
    intro u hu
    rcases (hF u).1 hu with h | ⟨c, hc, huc⟩
    · exact hS u h
    · exact (hC c hc).sub u huc
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (S.card : ℝ) + ∑ c ∈ C, (c.card : ℝ) := ⟨_, rfl⟩
  rw [← hs]
  have hFs : (F.card : ℝ) ≤ s := by
    have h : F.card ≤ S.card + ∑ c ∈ C, c.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    rw [hs]
    exact_mod_cast h
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  let F₁ : Finset V := F.filter (fun u => u ∈ ball G W (gone Q A) 1)
  have hF₁ : ∀ u ∈ F₁, u ∈ F ∧ u ∈ ball G W (gone Q A) 1 := fun u hu => Finset.mem_filter.1 hu
  -- the removed vertices next to the test
  let nb : V → Finset V := fun u => if h : u ∈ W then (hlf u h).toFinset else ∅
  have hnb : ∀ u ∈ W, ∀ y, y ∈ nb u ↔ y ∈ W ∧ G.Adj u y := fun u hu y => by
    simp only [nb, dif_pos hu, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hnbcard : ∀ u ∈ F₁, (nb u).card ≤ D := by
    intro u hu
    obtain ⟨h1, h2⟩ := hF₁ u hu
    obtain ⟨y, hy, _, hyN⟩ := H.over 1 (by omega) u h2
    have h3 := hD y hy u (hN.mono (by omega) _ hyN)
    have huW := (hFW u h1).1
    rw [Set.ncard_eq_toFinset_card _ (hlf u huW)] at h3
    simpa only [nb, dif_pos huW] using h3
  let Az : Finset V := (F₁.biUnion nb).filter (fun y => y ∈ gone Q A)
  have hAz : ∀ y ∈ Az, y ∈ gone Q A := fun y hy => (Finset.mem_filter.1 hy).2
  have hf0 : (0 : ℝ) ≤ F₁.card := Nat.cast_nonneg _
  have hAzcard : (Az.card : ℝ) ≤ (D : ℝ) * F₁.card := by
    have h1 : Az.card ≤ F₁.card * D :=
      (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le_card_mul _ _ _ hnbcard)
    have h2 : (Az.card : ℝ) ≤ F₁.card * D := by exact_mod_cast h1
    linarith
  have hold : e * s ≤ (S.card : ℝ) - C.card + Az.card := by
    have h1 := hT (S ∪ Az) C
      (fun y hy => (Finset.mem_union.1 hy).elim (fun h => (hS y h).1) (fun h => hZW (hAz y h)))
      (fun c hc => by
        have h := hC c hc
        refine ⟨h.odd, fun y hy => (h.sub y hy).1, fun y hy hyS => ?_, h.conn,
          fun x hx y hy hxy => ?_⟩
        · exact (Finset.mem_union.1 hyS).elim (h.disj y hy)
            (fun h' => (h.sub y hy).2 (hAz y h'))
        · by_cases hyZ : y ∈ gone Q A
          · refine Or.inr (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x, ?_, ?_⟩, hyZ⟩))
            · exact Finset.mem_filter.2 ⟨(hF x).2 (Or.inr ⟨c, hc, hx⟩),
                Or.inr ⟨(h.sub x hx).1, y, hyZ, hxy.symm⟩⟩
            · exact (hnb x (h.sub x hx).1 y).2 ⟨hy, hxy⟩
          · exact (h.closed x hx y ⟨hy, hyZ⟩ hxy).imp_right (Finset.mem_union_left _))
    have hdisj : Disjoint S Az := Finset.disjoint_left.2 fun y hyS hyA =>
      (hS y hyS).2 (hAz y hyA)
    rw [Finset.card_union_of_disjoint hdisj] at h1
    push_cast at h1
    have h2 : 0 ≤ e * (Az.card : ℝ) := by positivity
    rw [hs]
    linarith
  rcases le_or_gt ((D : ℝ) * F₁.card) (e / 2 * s) with hcase | hcase
  · -- few vertices of the test touch `Z`
    have h1 : min (e / 2) (γ / (2 * c₀)) * s ≤ e / 2 * s :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs0
    linarith
  -- many vertices of the test touch `Z`
  have hsF : s < c₀ * F₁.card := by
    rw [hc₀, div_mul_eq_mul_div, lt_div_iff₀ he]
    linarith
  have hne : F₁.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    have h0 : F₁.card = 0 := by omega
    rw [h0] at hsF
    simp only [Nat.cast_zero, mul_zero] at hsF
    linarith
  obtain ⟨w, hwW, hwB, X, hXS, hX, hXc⟩ := H.many_hits hC hF hFW hF₁ hne
    (fun y hy => (hB₁ y).2 hy) (fun y hy => (hB₁ y).1 hy)
    (fun y hy => (hfin 1).2 ((hB₁ y).1 hy)) (l := l) (by omega)
  have hx0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hXγ : γ * F₁.card ≤ X.card := by
    have h1 : ((l : ℝ) + 1) * F₁.card ≤
        B₁.card * (F.card + (l + 1) * ((l + 1) * X.card)) := by exact_mod_cast hXc
    have hL1 : (0 : ℝ) < l + 1 := by positivity
    have h3 : ((l : ℝ) + 1) * F₁.card ≤
        b * (c₀ * F₁.card + (l + 1) * ((l + 1) * X.card)) := by
      refine h1.trans (mul_le_mul hB₁b ?_ (by positivity) hb0.le)
      have := hFs.trans hsF.le
      linarith
    have h4 : 2 * c₀ * b * F₁.card ≤ (l + 1) * F₁.card :=
      mul_le_mul_of_nonneg_right (by linarith) hf0
    have h5 : ((l : ℝ) + 1) * F₁.card ≤ (l + 1) * (2 * b * (l + 1) * X.card) := by linarith
    have h6 : (F₁.card : ℝ) ≤ 2 * b * (l + 1) * X.card := le_of_mul_le_mul_left h5 hL1
    rw [hγ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  -- a thin layer
  let lay : ℕ → Finset V := fun i => F.filter (fun u =>
    u ∈ ball G W (gone Q A) (l + 1 + i + 1) ∧ u ∉ ball G W (gone Q A) (l + 1 + i))
  obtain ⟨i, hir, hlay⟩ : ∃ i < r, r * (lay i).card ≤ F.card := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range r) (fun i => (lay i).card)
      ⟨0, Finset.mem_range.2 hr1⟩
    refine ⟨i, Finset.mem_range.1 hi, ?_⟩
    have hdisj : ∀ a ∈ Finset.range r, ∀ a' ∈ Finset.range r, a ≠ a' →
        Disjoint (lay a) (lay a') := by
      intro a _ a' _ haa
      rw [Finset.disjoint_left]
      intro u hua hub
      have h1 := (Finset.mem_filter.1 hua).2
      have h2 := (Finset.mem_filter.1 hub).2
      rcases lt_or_gt_of_ne haa with h | h
      · exact h2.2 (ball_mono (by omega) h1.1)
      · exact h1.2 (ball_mono (by omega) h2.1)
    calc r * (lay i).card = ∑ _a ∈ Finset.range r, (lay i).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ a ∈ Finset.range r, (lay a).card := Finset.sum_le_sum hmin
      _ = ((Finset.range r).biUnion lay).card := (Finset.card_biUnion hdisj).symm
      _ ≤ F.card := Finset.card_le_card
          (Finset.biUnion_subset.2 fun a _ => Finset.filter_subset _ _)
  have hlayγ : ((lay i).card : ℝ) ≤ γ / 2 * F₁.card := by
    have h1 : (r : ℝ) * (lay i).card ≤ F.card := by exact_mod_cast hlay
    have h3 : 2 * c₀ / γ * (lay i).card ≤ c₀ * F₁.card :=
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans (h1.trans (hFs.trans hsF.le))
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ0] at h3
    have h4 : c₀ * (2 * (lay i).card) ≤ c₀ * (F₁.card * γ) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hc0
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = l + 1 + i := ⟨_, rfl⟩
  have hlaymem : ∀ u, u ∈ lay i ↔ u ∈ F ∧ u ∈ ball G W (gone Q A) (τ + 1) ∧
      u ∉ ball G W (gone Q A) τ := fun u => by rw [hτ]; exact Finset.mem_filter
  obtain ⟨j₀, hj₀L, hj₀⟩ := hL w hwB
  have hXdeep : ∀ x ∈ X, x ∈ ball G W (gone Q A) τ ∧ x ∈ N (L + 2) w := by
    intro x hx
    obtain ⟨h1, h2⟩ := hX x hx
    obtain ⟨y, _, _, hyN⟩ := H.over (l + 1) (by omega) x h1
    have e : y = w := hN.disj _ _ _ (hN.mono (Nat.zero_le _) _ hyN) h2
    subst e
    exact ⟨ball_mono (by omega) h1, hN.mono (by omega) _ hyN⟩
  have hfar : ∀ x ∈ X,
      liftPath lam (ray w) x (2 * j₀ + 1) ∉ ball G W (gone Q A) (τ + 1) := by
    intro x hx hbad
    obtain ⟨y, hy, _, hyN⟩ := H.over (l + 1 + r) (by omega) _ (ball_mono (by omega) hbad)
    have h2 := hN.path_mem (H.rays w hwW) (hXdeep x hx).2 (2 * j₀ + 1) (by omega)
    have e : y = ray w (2 * j₀ + 1) := hN.disj _ _ _ (hN.mono (Nat.zero_le _) _ hyN)
      (hN.mono (Nat.zero_le _) _ h2)
    exact hj₀ (e ▸ hy)
  let Cin := C.filter (fun c => ∀ u ∈ c, u ∈ ball G W (gone Q A) τ)
  let Cout := C.filter (fun c => ∀ u ∈ c, u ∉ ball G W (gone Q A) (τ + 1))
  let Cmid := C.filter (fun c => ∃ u ∈ c, u ∈ ball G W (gone Q A) (τ + 1) ∧
    u ∉ ball G W (gone Q A) τ)
  let S₁ := S.filter (fun x => x ∈ ball G W (gone Q A) (τ + 1))
  let S₂ := S.filter (fun x => x ∉ ball G W (gone Q A) τ)
  let T := (lay i).filter (fun x => x ∉ S)
  have hin : Cin.card + X.card ≤ S₁.card :=
    H.inner_count hm hS hC (τ := τ) (by omega) hwW (j₀ := j₀) (K := L + 2) (by omega) hXS hXdeep
      hfar (fun c hc => Finset.mem_filter.1 hc) (fun s hs hsb => Finset.mem_filter.2 ⟨hs, hsb⟩)
  have hout : Cout.card ≤ S₂.card := by
    refine (hT.tutte he.le) S₂ Cout (fun x hx => (hS x (Finset.mem_filter.1 hx).1).1) ?_
    intro c hc
    obtain ⟨hcC, hcfar⟩ := Finset.mem_filter.1 hc
    have h := hC c hcC
    refine ⟨h.odd, fun y hy => (h.sub y hy).1,
      fun y hy hyS => h.disj y hy (Finset.mem_filter.1 hyS).1, h.conn, fun x hx y hy hxy => ?_⟩
    have hyb : y ∉ ball G W (gone Q A) τ := fun hyb =>
      hcfar x hx (ball_succ_of_adj hyb (h.sub x hx).1 hxy.symm)
    have hyZ : y ∉ gone Q A := fun hyZ =>
      hyb (ball_mono (G := G) (W := W) (P := gone Q A) (Nat.zero_le τ) hyZ)
    exact (h.closed x hx y ⟨hy, hyZ⟩ hxy).imp_right fun h' => Finset.mem_filter.2 ⟨h', hyb⟩
  have hmid : Cmid.card ≤ T.card := by
    refine card_le_of_pick (fun c hc => hC c (Finset.mem_filter.1 hc).1) ?_
    intro c hc
    obtain ⟨hcC, u, hu, hu1, hu2⟩ := Finset.mem_filter.1 hc
    exact ⟨u, hu, Finset.mem_filter.2 ⟨(hlaymem u).2 ⟨(hF u).2 (Or.inr ⟨c, hcC, hu⟩), hu1, hu2⟩,
      (hC c hcC).disj u hu⟩⟩
  have hcover : C.card ≤ Cin.card + Cout.card + Cmid.card := by
    have h1 : C ⊆ Cin ∪ Cout ∪ Cmid := by
      intro c hc
      by_cases hmidc : ∃ u ∈ c, u ∈ ball G W (gone Q A) (τ + 1) ∧ u ∉ ball G W (gone Q A) τ
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hmidc⟩)
      · have hno : ∀ u ∈ c, u ∈ ball G W (gone Q A) (τ + 1) → u ∈ ball G W (gone Q A) τ :=
          fun u hu h => by_contra fun h' => hmidc ⟨u, hu, h, h'⟩
        refine Finset.mem_union_left _ ?_
        by_cases hinc : ∃ a ∈ c, a ∈ ball G W (gone Q A) τ
        · obtain ⟨a, ha, haτ⟩ := hinc
          refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, ?_⟩)
          exact (hC c hc).induct ha haτ fun x hx y hy hxy hxτ =>
            hno y hy (ball_succ_of_adj hxτ ((hC c hc).sub y hy).1 hxy)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨hc, fun u hu h => hinc ⟨u, hu, hno u hu h⟩⟩)
    calc C.card ≤ (Cin ∪ Cout ∪ Cmid).card := Finset.card_le_card h1
      _ ≤ (Cin ∪ Cout).card + Cmid.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hsplit : S₁.card + S₂.card + T.card ≤ S.card + (lay i).card := by
    have h1 := Finset.card_union_add_card_inter S₁ S₂
    have h2 : (S₁ ∪ S₂).card ≤ S.card := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h3 : (S₁ ∩ S₂).card + T.card ≤ (lay i).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
        obtain ⟨hxS, hxb⟩ := Finset.mem_filter.1 hx1
        exact (hlaymem x).2 ⟨(hF x).2 (Or.inl hxS), hxb, (Finset.mem_filter.1 hx2).2⟩
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_filter.1 hx').2 (Finset.mem_filter.1 (Finset.mem_inter.1 hx).1).1
    omega
  have hfinal : C.card + X.card ≤ S.card + (lay i).card := by omega
  have hfinalR : (C.card : ℝ) + X.card ≤ S.card + (lay i).card := by exact_mod_cast hfinal
  have h1 : min (e / 2) (γ / (2 * c₀)) * s ≤ γ / (2 * c₀) * (c₀ * F₁.card) :=
    mul_le_mul (min_le_right _ _) hsF.le hs0 (by positivity)
  have h2 : γ / (2 * c₀) * (c₀ * F₁.card) = γ / 2 * F₁.card := by
    field_simp
  linarith

/-- **Sections 4.4 and 4.5.** The depth `k` and the new margin `δ` are chosen from the pattern `Q`,
the rays, the old margin and a degree bound, before the neighborhoods and the removed set. -/
theorem margin_after_removal {e : ℝ} (he : 0 < e) (hT : TutteMargin G W e)
    (hm : IsMatchingOn G W m) (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {Q : Finset V}
    (hQW : ∀ q ∈ Q, q ∈ W) {ray : V → ℕ → V} (hray : ∀ v ∈ W, IsRay G m W v (ray v)) (D : ℕ) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ e ∧
      ∀ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
        Removed G W m Q ray k N lam A →
        (∀ a ∈ ball G W (Q : Set V) 1, ∀ z ∈ N 1 a, {b | b ∈ W ∧ G.Adj z b}.ncard ≤ D) →
        TutteMargin G (W \ gone Q A) δ := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ((ball G W (Q : Set V) 1).ncard : ℝ) < b := ⟨_, lt_add_one _⟩
  have hb0 : 0 < b := (Nat.cast_nonneg _).trans_lt hb
  obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * (2 * ((D + 1 : ℕ) : ℝ) / e) * b ≤ l := ⟨_, Nat.le_ceil _⟩
  obtain ⟨k, hk⟩ :=
    margin_after_removal_explicit he hT hm hlf hQW hray (Nat.succ_pos D) hb0 hb.le rfl hl rfl
  exact ⟨k, _, lt_min (by positivity) (by positivity), (min_le_left _ _).trans (by linarith),
    fun N lam A h1 h2 => hk N lam A h1 fun a ha z hz => (h2 a ha z hz).trans (Nat.le_succ D)⟩

end Paper1
