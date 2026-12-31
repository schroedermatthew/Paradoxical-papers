import Paper1.Uniform
import Paper1.Hall

/-!
# Paper 1: Lemma 4.1 in bipartite graphs, with no bound on the degrees (Section 4.6)

The sides are arbitrary sets, so a point near the pattern need not lie on the same side as its
projection. Points near the removed set are therefore sorted by the sides of their projections.
-/

namespace Paper1

variable {V : Type*} [TopologicalSpace V] {G : SimpleGraph V} {W : Set V} {m : V → V}
  {Q : Finset V} {ray : V → ℕ → V} {k : ℕ} {N : ℕ → V → Set V} {lam : V → V → V → V}
  {A : V → Set V}

open Classical in
/-- The projection sends a point of the copy `N 0 v` to `v`. -/
noncomputable def proj (N : ℕ → V → Set V) (z : V) : V :=
  if h : ∃ v, z ∈ N 0 v then h.choose else z

theorem Lift.proj_eq (hN : Lift G W N lam) {j : ℕ} {v z : V} (hz : z ∈ N j v) :
    proj N z = v := by
  have h0 : z ∈ N 0 v := hN.mono (Nat.zero_le _) _ hz
  have h : ∃ v, z ∈ N 0 v := ⟨v, h0⟩
  unfold proj
  rw [dif_pos h]
  exact hN.disj _ _ z h.choose_spec h0

/-- The partner of a surviving point, copied from the matching at its projection, survives. -/
theorem Removed.partner (H : Removed G W m Q ray k N lam A) {v u : V} {j : ℕ} (hv : v ∈ W)
    (hu : u ∈ N (j + 1) v) (huZ : u ∉ gone Q A) : lam v (m v) u ∉ gone Q A := by
  have h : lam (ray v 0) (ray v 1) u ∉ gone Q A := H.survive hv hu huZ 1 (by omega)
  have h1 : ray v 1 = m (ray v 0) := (H.rays v hv).partner 0
  rwa [h1, (H.rays v hv).zero] at h

/-- **Section 4.6, near `Z`**, for points whose projections lie on one side: by `hside` no projection
is the partner of another. There are two estimates. The partners of the points over the pattern and
the copies of the edges outside it give the first one. Alternating walks from the partners give the
second one. -/
theorem Removed.near_side (H : Removed G W m Q ray k N lam A) (hm : IsMatchingOn G W m)
    (hQm : ∀ q ∈ Q, m q ∈ Q) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hQ : HallOn G (W \ (Q : Set V)) a) {d : ℕ} (hd : Q.card + 1 ≤ d) {E Y : Finset V}
    (hE : ∀ x ∈ E, x ∉ gone Q A ∧ proj N x ∈ W ∧ x ∈ N d (proj N x))
    (hside : ∀ x ∈ E, ∀ x' ∈ E, proj N x' ≠ m (proj N x))
    (hY : ∀ x ∈ E, ∀ y ∈ W, y ∉ gone Q A → G.Adj x y → y ∈ Y) :
    (1 + a / (Q.card + 1)) * (E.card : ℝ) ≤ Y.card := by
  classical
  have hN := H.isLift
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let E₁ := E.filter fun x => proj N x ∈ Q
  let E₂ := E.filter fun x => proj N x ∉ Q
  have hE₁ : ∀ x, x ∈ E₁ ↔ x ∈ E ∧ proj N x ∈ Q := fun x => Finset.mem_filter
  have hE₂ : ∀ x, x ∈ E₂ ↔ x ∈ E ∧ proj N x ∉ Q := fun x => Finset.mem_filter
  have hEcard : E₁.card + E₂.card = E.card := Finset.card_filter_add_card_filter_not _
  -- the partner `st x` of a point `x`
  let st : V → V := fun x => lam (proj N x) (m (proj N x)) x
  have hst : ∀ x ∈ E, st x ∈ N d' (m (proj N x)) ∧ st x ∉ gone Q A ∧ G.Adj x (st x) ∧
      lam (m (proj N x)) (proj N x) (st x) = x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hE x hx
    have h4 := hm.mem _ h2
    have h5 := hm.adj _ h2
    have h6 : x ∈ N 1 (proj N x) := hN.mono (by omega) _ h3
    exact ⟨hN.step _ _ _ _ h2 h4 h5 h3, H.partner h2 h3 h1, hN.adj _ _ _ h2 h4 h5 h6,
      hN.back _ _ _ h2 h4 h5 h6⟩
  have hstp : ∀ x ∈ E, proj N (st x) = m (proj N x) := fun x hx => hN.proj_eq (hst x hx).1
  have hstinj : ∀ x ∈ E, ∀ x' ∈ E, st x = st x' → x = x' := by
    intro x hx x' hx' h
    have h1 : m (proj N x) = m (proj N x') := by rw [← hstp x hx, ← hstp x' hx', h]
    have h2 : proj N x = proj N x' := hm.inj (hE x hx).2.1 (hE x' hx').2.1 h1
    calc x = lam (m (proj N x)) (proj N x) (st x) := (hst x hx).2.2.2.symm
      _ = lam (m (proj N x')) (proj N x') (st x') := by rw [h, h2]
      _ = x' := (hst x' hx').2.2.2
  -- the partners of the points over the pattern
  let PE := E₁.image st
  have hPE : ∀ y ∈ PE, ∃ x ∈ E, proj N x ∈ Q ∧ st x = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, ((hE₁ x).1 hx).1, ((hE₁ x).1 hx).2, rfl⟩
  have hPEcard : PE.card = E₁.card := Finset.card_image_of_injOn fun x hx x' hx' h =>
    hstinj x ((hE₁ x).1 (Finset.mem_coe.1 hx)).1 x' ((hE₁ x').1 (Finset.mem_coe.1 hx')).1 h
  have hPEY : PE ⊆ Y := by
    intro y hy
    obtain ⟨x, hx, _, rfl⟩ := hPE y hy
    obtain ⟨h1, h2, h3, _⟩ := hst x hx
    exact hY x hx _ (hN.sub _ _ h1) h2 h3
  have hPEp : ∀ y ∈ PE, proj N y ∈ Q := by
    intro y hy
    obtain ⟨x, hx, hxQ, rfl⟩ := hPE y hy
    rw [hstp x hx]
    exact hQm _ hxQ
  -- the first estimate
  have hfirst : (E₁.card : ℝ) + (1 + a) * E₂.card ≤ Y.card := by
    let Y₂ := Y.filter fun y => proj N y ∉ Q
    have h1 : E₁.card + Y₂.card ≤ Y.card := by
      rw [← hPEcard, ← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset hPEY (Finset.filter_subset _ _))
      · exact Finset.disjoint_left.2 fun y hy hy2 => (Finset.mem_filter.1 hy2).2 (hPEp y hy)
    have h2 : (1 + a) *
        ((∑ v ∈ E₂.image (proj N), (E₂.filter fun x => proj N x = v).card : ℕ) : ℝ) ≤
        ((∑ w ∈ Y₂.image (proj N), (Y₂.filter fun y => proj N y = w).card : ℕ) : ℝ) := by
      refine hQ.weighted ?_ ?_
      · intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨hx, hxQ⟩ := (hE₂ x).1 hx
        exact ⟨(hE x hx).2.1, fun h => hxQ (Finset.mem_coe.1 h)⟩
      · intro v _ hpos w hw hvw
        have hcopy : ∀ x ∈ E₂.filter (fun x => proj N x = v),
            lam v w x ∈ Y₂.filter (fun y => proj N y = w) ∧ lam w v (lam v w x) = x := by
          intro x hxv
          obtain ⟨hx2, hxp⟩ := Finset.mem_filter.1 hxv
          subst hxp
          obtain ⟨hx, hxQ⟩ := (hE₂ x).1 hx2
          obtain ⟨h1, h2, h3⟩ := hE x hx
          have h3' : x ∈ N 1 (proj N x) := hN.mono (by omega) _ h3
          have h4 := hN.step _ _ _ _ h2 hw.1 hvw h3
          have h5 : proj N (lam (proj N x) w x) = w := hN.proj_eq h4
          have h6 : lam (proj N x) w x ∉ gone Q A := by
            rintro ⟨q, hq, hz⟩
            refine hw.2 (Finset.mem_coe.2 ?_)
            rw [← h5, hN.proj_eq (H.deep q hq hz)]
            exact hq
          refine ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hY x hx _ (hN.sub _ _ h4) h6
            (hN.adj _ _ _ h2 hw.1 hvw h3'), ?_⟩, h5⟩, hN.back _ _ _ h2 hw.1 hvw h3'⟩
          rw [h5]
          exact fun h => hw.2 (Finset.mem_coe.2 h)
        obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
        have hx' := Finset.mem_filter.1 (hcopy x hx).1
        refine ⟨Finset.mem_image.2 ⟨lam v w x, hx'.1, hx'.2⟩, ?_⟩
        refine Finset.card_le_card_of_injOn (lam v w)
          (fun x hx => Finset.mem_coe.2 (hcopy x (Finset.mem_coe.1 hx)).1) ?_
        intro x hx x' hx' h
        calc x = lam w v (lam v w x) := (hcopy x (Finset.mem_coe.1 hx)).2.symm
          _ = lam w v (lam v w x') := by rw [h]
          _ = x' := (hcopy x' (Finset.mem_coe.1 hx')).2
    rw [← Finset.card_eq_sum_card_image, ← Finset.card_eq_sum_card_image] at h2
    have h1' : (E₁.card : ℝ) + Y₂.card ≤ Y.card := by exact_mod_cast h1
    linarith
  -- the walk from the partner of `x`
  let P : V → ℕ → V := fun x => liftPath lam (ray (m (proj N x))) (st x)
  have hPmem : ∀ x ∈ E, ∀ i ≤ d', P x i ∈ N (d' - i) (ray (m (proj N x)) i) ∧
      P x i ∉ gone Q A := fun x hx i hi =>
    have h2 := hm.mem _ (hE x hx).2.1
    ⟨hN.path_mem (H.rays _ h2) (hst x hx).1 i hi, H.survive h2 (hst x hx).1 (hst x hx).2.1 i hi⟩
  have hback : ∀ x ∈ E, ∀ j, 2 * j ≤ d' → P x (2 * j) ∈ PE → P x (2 * j + 1) ∈ E := by
    intro x hx j hj h
    obtain ⟨z, hz, _, hzx⟩ := hPE _ h
    have hρ := H.rays _ (hm.mem _ (hE x hx).2.1)
    have h3 : ray (m (proj N x)) (2 * j) = m (proj N z) := by
      rw [← hstp z hz, hzx]
      exact (hN.proj_eq (hPmem x hx (2 * j) hj).1).symm
    have h4 : P x (2 * j + 1) = z := by
      change lam (ray (m (proj N x)) (2 * j)) (ray (m (proj N x)) (2 * j + 1)) (P x (2 * j)) = z
      rw [hρ.partner j, h3, hm.invol _ (hE z hz).2.1, ← hzx]
      exact (hst z hz).2.2.2
    rw [h4]
    exact hz
  have hexit : ∀ x ∈ E₁, ∃ i, 2 * i + 2 ≤ d' ∧ P x (2 * i) ∈ PE ∧ P x (2 * i + 2) ∉ PE := by
    intro x hx
    obtain ⟨hxE, hxQ⟩ := (hE₁ x).1 hx
    have hρ := H.rays _ (hm.mem _ (hE x hxE).2.1)
    -- the ray first leaves the pattern after an even number of steps, and there are at most `|Q|`
    have h3 : ∃ j, 2 * j ≤ Q.card ∧ ray (m (proj N x)) (2 * j) ∉ Q := by
      obtain ⟨M, hM, hMQ⟩ := hρ.exists_first_exit Q
      have h4 : M ≤ Q.card := by
        have h5 := Finset.card_le_card_of_injOn (ray (m (proj N x)))
          (fun i hi => Finset.mem_coe.2 (hM i (Finset.mem_range.1 (Finset.mem_coe.1 hi))))
          hρ.inj.injOn
        rwa [Finset.card_range] at h5
      obtain ⟨j, rfl | rfl⟩ := M.even_or_odd'
      · exact ⟨j, h4, hMQ⟩
      · exact absurd (by rw [hρ.partner j]; exact hQm _ (hM (2 * j) (by omega))) hMQ
    obtain ⟨j, hj, hjQ⟩ := h3
    have hjP : P x (2 * j) ∉ PE := fun h => hjQ (by
      rw [← hN.proj_eq (hPmem x hxE (2 * j) (by omega)).1]
      exact hPEp _ h)
    have h6 : ∃ j, P x (2 * j) ∉ PE := ⟨j, hjP⟩
    have h7 := Nat.find_spec h6
    have h8 : Nat.find h6 ≤ j := Nat.find_min' h6 hjP
    have h9 : Nat.find h6 ≠ 0 := by
      intro h0
      rw [h0] at h7
      exact h7 (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h9
    have h10 : P x (2 * i) ∈ PE := by
      by_contra h
      have h11 := Nat.find_min' h6 h
      omega
    refine ⟨i, by omega, h10, ?_⟩
    rw [hi] at h7
    exact h7
  choose! I hI using hexit
  -- the vertices recorded by the walks
  let Rec := Y.filter fun y => y ∉ PE
  have hRec : PE.card + Rec.card = Y.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Y) fun y => y ∈ PE
    have h2 : (Y.filter fun y => y ∈ PE) = PE := Finset.ext fun y =>
      ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hPEY h, h⟩⟩
    rwa [h2] at h1
  have hrec : ∀ x ∈ E₁, P x (2 * I x + 2) ∈ Rec := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hI x hx
    have hxE := ((hE₁ x).1 hx).1
    have h4 := hm.mem _ (hE x hxE).2.1
    have h5 := hback x hxE (I x) (by omega) h2
    have h6 := hPmem x hxE (2 * I x + 2) h1
    refine Finset.mem_filter.2 ⟨hY _ h5 _ (hN.sub _ _ h6.1) h6.2 ?_, h3⟩
    exact hN.path_adj (H.rays _ h4) (hst x hxE).1 (2 * I x + 1) (by omega)
  have hcount : E₁.card ≤ (E₁.image (proj N)).card * Rec.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => (proj N x, P x (2 * I x + 2))) ?_ ?_
    · intro x hx
      exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx), hrec x (Finset.mem_coe.1 hx)⟩)
    · intro x hx x' hx' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      have hxE := ((hE₁ x).1 (Finset.mem_coe.1 hx)).1
      have hxE' := ((hE₁ x').1 (Finset.mem_coe.1 hx')).1
      have h4 := hm.mem _ (hE x hxE).2.1
      have h5 : st x' ∈ N d' (m (proj N x)) := by
        rw [h1]
        exact (hst x' hxE').1
      have h6 : P x' (2 * I x' + 2) =
          liftPath lam (ray (m (proj N x))) (st x') (2 * I x' + 2) := by
        rw [h1]
      rw [h6] at h2
      exact hstinj x hxE x' hxE' (hN.path_inj (H.rays _ h4) (hst x hxE).1 h5 _
        (hI x (Finset.mem_coe.1 hx)).1 _ (hI x' (Finset.mem_coe.1 hx')).1 h2).2
  have hhalf : 2 * (E₁.image (proj N)).card ≤ Q.card := by
    obtain ⟨R, hR⟩ : ∃ R, R = E₁.image (proj N) := ⟨_, rfl⟩
    have hR' : ∀ v ∈ R, ∃ x ∈ E, proj N x ∈ Q ∧ proj N x = v := by
      intro v hv
      rw [hR] at hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨x, ((hE₁ x).1 hx).1, ((hE₁ x).1 hx).2, rfl⟩
    have h1 : (R.image m).card = R.card := Finset.card_image_of_injOn fun v hv v' hv' h => by
      obtain ⟨x, hx, _, rfl⟩ := hR' v (Finset.mem_coe.1 hv)
      obtain ⟨x', hx', _, rfl⟩ := hR' v' (Finset.mem_coe.1 hv')
      exact hm.inj (hE x hx).2.1 (hE x' hx').2.1 h
    have h2 : Disjoint R (R.image m) := Finset.disjoint_left.2 fun v hv hv' => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
      obtain ⟨x, hx, _, rfl⟩ := hR' w hw
      obtain ⟨x', hx', _, h⟩ := hR' _ hv
      exact hside x hx x' hx' h
    rw [← hR]
    calc 2 * R.card = R.card + (R.image m).card := by
          rw [h1]
          ring
      _ = (R ∪ R.image m).card := (Finset.card_union_of_disjoint h2).symm
      _ ≤ Q.card := Finset.card_le_card (Finset.union_subset
          (fun v hv => by
            obtain ⟨x, _, hxQ, rfl⟩ := hR' v hv
            exact hxQ)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
            obtain ⟨x, _, hxQ, rfl⟩ := hR' w hw
            exact hQm _ hxQ))
  -- the second estimate
  have hsecond : 2 * E₁.card ≤ Q.card * Rec.card := by
    calc 2 * E₁.card ≤ 2 * ((E₁.image (proj N)).card * Rec.card) := Nat.mul_le_mul_left _ hcount
      _ = 2 * (E₁.image (proj N)).card * Rec.card := by ring
      _ ≤ Q.card * Rec.card := Nat.mul_le_mul_right _ hhalf
  have hY' : (Rec.card : ℝ) = Y.card - E₁.card := by
    have h1 : (PE.card : ℝ) + Rec.card = Y.card := by exact_mod_cast hRec
    rw [hPEcard] at h1
    linarith
  have hs' : 2 * (E₁.card : ℝ) ≤ Q.card * (Y.card - E₁.card) := by
    rw [← hY']
    exact_mod_cast hsecond
  have hE' : (E.card : ℝ) = E₁.card + E₂.card := by exact_mod_cast hEcard.symm
  have hx1 : (0 : ℝ) ≤ E₁.card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  rw [hE']
  generalize (E₁.card : ℝ) = x1 at *
  generalize (E₂.card : ℝ) = x2 at *
  generalize (Y.card : ℝ) = y at *
  generalize (Q.card : ℝ) = q at *
  have hgoal : a * (x1 + x2) / (q + 1) ≤ y - (x1 + x2) := by
    rw [div_le_iff₀ (by linarith)]
    rcases le_total x1 (q * x2) with h | h
    · have p1 := mul_le_mul_of_nonneg_left h ha0
      have p2 := mul_le_mul_of_nonneg_left (show a * x2 ≤ y - x1 - x2 by linarith)
        (show 0 ≤ q + 1 by linarith)
      nlinarith
    · have p1 := mul_le_mul_of_nonneg_right ha1 hx1
      nlinarith
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith

/-- **Section 4.6, near `Z`.** -/
theorem Removed.near_hall (H : Removed G W m Q ray k N lam A) (hm : IsMatchingOn G W m)
    (hQm : ∀ q ∈ Q, m q ∈ Q) {Sd : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ Sd ↔ y ∉ Sd)) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hQ : HallOn G (W \ (Q : Set V)) a) {r : ℕ} (hk : r + Q.card + 1 ≤ k) {E Y : Finset V}
    (hE : ∀ x ∈ E, x ∉ gone Q A ∧ x ∈ ball G W (gone Q A) r)
    (hY : ∀ x ∈ E, ∀ y ∈ W, y ∉ gone Q A → G.Adj x y → y ∈ Y) :
    (1 + a / (Q.card + 1)) * (E.card : ℝ) ≤ Y.card := by
  classical
  have hN := H.isLift
  have hp : ∀ x ∈ E, proj N x ∈ W ∧ x ∈ N (k - r) (proj N x) := by
    intro x hx
    obtain ⟨v, _, hvW, hv⟩ := H.over r (by omega) x (hE x hx).2
    rw [hN.proj_eq hv]
    exact ⟨hvW, hv⟩
  have hpadj : ∀ x ∈ E, ∀ y ∈ W, G.Adj x y → (proj N x ∈ Sd ↔ proj N y ∉ Sd) := by
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := hp x hx
    rw [show k - r = (k - r - 1) + 1 by omega] at h2
    obtain ⟨b, hb, hadj, hyb⟩ := hN.surj _ _ _ _ h1 h2 hy hxy
    rw [hN.proj_eq hyb]
    exact hbip _ h1 _ hb hadj
  have h1 := H.near_side hm hQm ha0 ha1 hQ (d := k - r) (by omega)
    (E := E.filter fun x => proj N x ∈ Sd) (Y := Y.filter fun y => proj N y ∉ Sd)
    (fun x hx => ⟨(hE x (Finset.mem_filter.1 hx).1).1, hp x (Finset.mem_filter.1 hx).1⟩)
    (fun x hx x' hx' h => by
      obtain ⟨hx, hs⟩ := Finset.mem_filter.1 hx
      obtain ⟨_, hs'⟩ := Finset.mem_filter.1 hx'
      have h2 := (hp x hx).1
      rw [h] at hs'
      exact (hbip _ h2 _ (hm.mem _ h2) (hm.adj _ h2)).1 hs hs')
    (fun x hx y hy hyZ hxy => by
      obtain ⟨hx, hs⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hY x hx y hy hyZ hxy, (hpadj x hx y hy hxy).1 hs⟩)
  have h2 := H.near_side hm hQm ha0 ha1 hQ (d := k - r) (by omega)
    (E := E.filter fun x => proj N x ∉ Sd) (Y := Y.filter fun y => proj N y ∈ Sd)
    (fun x hx => ⟨(hE x (Finset.mem_filter.1 hx).1).1, hp x (Finset.mem_filter.1 hx).1⟩)
    (fun x hx x' hx' h => by
      obtain ⟨hx, hs⟩ := Finset.mem_filter.1 hx
      obtain ⟨_, hs'⟩ := Finset.mem_filter.1 hx'
      have h2 := (hp x hx).1
      rw [h] at hs'
      exact hs ((hbip _ h2 _ (hm.mem _ h2) (hm.adj _ h2)).2 hs'))
    (fun x hx y hy hyZ hxy => by
      obtain ⟨hx, hs⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hY x hx y hy hyZ hxy, ?_⟩
      by_contra h
      exact hs ((hpadj x hx y hy hxy).2 h))
  have h3 : ∀ T : Finset V, (T.card : ℝ) = (T.filter fun x => proj N x ∈ Sd).card +
      (T.filter fun x => proj N x ∉ Sd).card := fun T => by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) fun x => proj N x ∈ Sd).symm
  rw [h3 E, h3 Y]
  linarith

/-- **Section 4.6, arbitrary distance.** After the removal, Hall's inequality holds with half the
margin that it has near `Z`. -/
theorem Removed.hall_after (H : Removed G W m Q ray k N lam A) (hm : IsMatchingOn G W m)
    (hQm : ∀ q ∈ Q, m q ∈ Q) {Sd : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ Sd ↔ y ∉ Sd)) {a b : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hW : HallOn G W a) (hQ : HallOn G (W \ (Q : Set V)) a)
    (hb : b = a / (Q.card + 1)) {l : ℕ} (hl : 3 / b ≤ l) (hk : 2 * l + Q.card + 1 ≤ k) :
    HallOn G (W \ gone Q A) (b / 2) := by
  classical
  have hq0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  have hba : b ≤ a := by
    rw [hb]
    exact div_le_self ha0.le (by linarith)
  have hl0 : (0 : ℝ) < l := (show (0 : ℝ) < 3 / b by positivity).trans_le hl
  have hl0' : 0 < l := by exact_mod_cast hl0
  intro E Y hE hY
  let B : ℕ → Set V := ball G W (gone Q A)
  let Em : ℕ → Finset V := fun i => E.filter fun x => x ∈ B (2 * i + 2)
  let Ep : ℕ → Finset V := fun i => E.filter fun x => x ∉ B (2 * i + 2)
  let Ym : ℕ → Finset V := fun i => Y.filter fun y => y ∈ W ∧ ∃ x ∈ Em i, G.Adj x y
  let Yp : ℕ → Finset V := fun i => Y.filter fun y => y ∈ W ∧ ∃ x ∈ Ep i, G.Adj x y
  -- common neighbors lie in a thin layer, and the layers are disjoint
  have hlayer : ∀ i, ∀ y ∈ Ym i ∩ Yp i, y ∈ B (2 * i + 3) ∧ y ∉ B (2 * i + 1) := by
    intro i y hy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
    obtain ⟨_, hyW, x, hx, hxy⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, _, x', hx', hxy'⟩ := Finset.mem_filter.1 h2
    refine ⟨ball_succ_of_adj (Finset.mem_filter.1 hx).2 hyW hxy, fun h => ?_⟩
    obtain ⟨hx'E, hx'B⟩ := Finset.mem_filter.1 hx'
    exact hx'B (ball_succ_of_adj h (hE x' hx'E).1 hxy'.symm)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range l)
    (fun i => (Ym i ∩ Yp i).card) ⟨0, Finset.mem_range.2 hl0'⟩
  have hil := Finset.mem_range.1 hi
  have hthin : l * (Ym i ∩ Yp i).card ≤ Y.card := by
    calc l * (Ym i ∩ Yp i).card = ∑ _j ∈ Finset.range l, (Ym i ∩ Yp i).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range l, (Ym j ∩ Yp j).card := Finset.sum_le_sum hmin
      _ = ((Finset.range l).biUnion fun j => Ym j ∩ Yp j).card := by
          refine (Finset.card_biUnion ?_).symm
          intro j _ j' _ hjj
          refine Finset.disjoint_left.2 fun y hy hy' => ?_
          have h1 := hlayer j y hy
          have h2 := hlayer j' y hy'
          rcases lt_or_gt_of_ne hjj with h | h
          · exact h2.2 (ball_mono (by omega) h1.1)
          · exact h1.2 (ball_mono (by omega) h2.1)
      _ ≤ Y.card := Finset.card_le_card (Finset.biUnion_subset.2 fun j _ =>
          Finset.inter_subset_left.trans (Finset.filter_subset _ _))
  have hnear : (1 + b) * ((Em i).card : ℝ) ≤ (Ym i).card := by
    rw [hb]
    refine H.near_hall hm hQm hbip ha0.le ha1 hQ (r := 2 * i + 2) (by omega) ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hE x h1).2, h2⟩
    · intro x hx y hy hyZ hxy
      exact Finset.mem_filter.2 ⟨hY x (Finset.mem_filter.1 hx).1 y ⟨hy, hyZ⟩ hxy, hy, x, hx, hxy⟩
  have hfar : (1 + a) * ((Ep i).card : ℝ) ≤ (Yp i).card := by
    refine hW _ _ (fun x hx => (hE x (Finset.mem_filter.1 hx).1).1) ?_
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have hyZ : y ∉ gone Q A := fun h => h2 (ball_mono (show 1 ≤ 2 * i + 2 by omega)
      (ball_succ_of_adj (r := 0) h (hE x h1).1 hxy.symm))
    exact Finset.mem_filter.2 ⟨hY x h1 y ⟨hy, hyZ⟩ hxy, hy, x, hx, hxy⟩
  have hsum : (Em i).card + (Ep i).card = E.card := Finset.card_filter_add_card_filter_not _
  have hY2 : (Ym i).card + (Yp i).card ≤ Y.card + (Ym i ∩ Yp i).card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))) _
  have hsum' : ((Em i).card : ℝ) + (Ep i).card = E.card := by exact_mod_cast hsum
  have hY2' : ((Ym i).card : ℝ) + (Yp i).card ≤ Y.card + (Ym i ∩ Yp i).card := by
    exact_mod_cast hY2
  have hthin' : (l : ℝ) * (Ym i ∩ Yp i).card ≤ Y.card := by exact_mod_cast hthin
  have hc0 : (0 : ℝ) ≤ (Ym i ∩ Yp i).card := Nat.cast_nonneg _
  have hEp0 : (0 : ℝ) ≤ (Ep i).card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  generalize ((Em i).card : ℝ) = u1 at *
  generalize ((Ep i).card : ℝ) = u2 at *
  generalize ((Ym i).card : ℝ) = v1 at *
  generalize ((Yp i).card : ℝ) = v2 at *
  generalize ((Ym i ∩ Yp i).card : ℝ) = c at *
  generalize (E.card : ℝ) = u at *
  generalize (Y.card : ℝ) = y at *
  have h1 : 3 * c ≤ y * b := by
    have h := (mul_le_mul_of_nonneg_right hl hc0).trans hthin'
    rwa [div_mul_eq_mul_div, div_le_iff₀ hb0] at h
  have h2 : (1 + b) * u ≤ (1 + b / 3) * y := by
    have h3 := mul_le_mul_of_nonneg_right hba hEp0
    rw [← hsum']
    linarith
  have h3 : (1 + b / 2) * (1 + b / 3) * u ≤ (1 + b) * u :=
    mul_le_mul_of_nonneg_right (by nlinarith) hE0
  have h4 : (1 + b / 3) * ((1 + b / 2) * u) ≤ (1 + b / 3) * y := by linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Section 4.6, with explicit constants.** In a bipartite graph the new margin depends only on the
old one and on the number of vertices of the pattern. -/
theorem margin_after_removal_bipartite_explicit {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT : TutteMargin G W e) (hm : IsMatchingOn G W m) {Sd : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ Sd ↔ y ∉ Sd)) (hQm : ∀ q ∈ Q, m q ∈ Q)
    (hQ1 : 1 ≤ Q.card) (hQT : TutteMargin G (W \ (Q : Set V)) (e / (1 + Q.card))) :
    ∃ k : ℕ, ∀ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
      Removed G W m Q ray k N lam A →
      TutteMargin G (W \ gone Q A) (e / (2 * (1 + (Q.card : ℝ)) ^ 2 + e)) := by
  have hq1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ1
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (e / (1 + (Q.card : ℝ))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have h1 : e / (1 + (Q.card : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ha1 : a ≤ 1 := by
    rw [ha]
    linarith
  have hWa : HallOn G W a := (hallOn_of_tutteMargin hbip he.le hT).mono (by
    rw [ha]
    have h2 : e / (1 + (Q.card : ℝ)) ≤ e := div_le_self he.le (by linarith)
    linarith)
  have hQa : HallOn G (W \ (Q : Set V)) a := by
    rw [ha]
    have h2 : ∀ x ∈ W \ (Q : Set V), ∀ y ∈ W \ (Q : Set V), G.Adj x y → (x ∈ Sd ↔ y ∉ Sd) :=
      fun x hx y hy => hbip x hx.1 y hy.1
    exact hallOn_of_tutteMargin h2 (by positivity) hQT
  refine ⟨2 * ⌈3 / (a / ((Q.card : ℝ) + 1))⌉₊ + Q.card + 2, fun N lam A H => ?_⟩
  have h2 := H.hall_after hm hQm hbip ha0 ha1 hWa hQa rfl (Nat.le_ceil _) (Nat.le_succ _)
  have h3 : ∀ x ∈ W \ gone Q A, ∀ y ∈ W \ gone Q A, G.Adj x y → (x ∈ Sd ↔ y ∉ Sd) :=
    fun x hx y hy => hbip x hx.1 y hy.1
  have h4 := tutteMargin_of_hallOn h3 (by positivity) h2
  have h5 : a / ((Q.card : ℝ) + 1) / 2 / (2 + a / ((Q.card : ℝ) + 1) / 2) =
      e / (2 * (1 + (Q.card : ℝ)) ^ 2 + e) := by
    rw [ha]
    field_simp
    ring
  rwa [h5] at h4

/-- **Section 4.6.** The margin after the removal is at least `e ^ 3 / (2 * (2 + e) ^ 2 + e ^ 3)`. -/
theorem margin_after_removal_bipartite {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT : TutteMargin G W e) (hm : IsMatchingOn G W m) {Sd : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ Sd ↔ y ∉ Sd)) (hQm : ∀ q ∈ Q, m q ∈ Q)
    (hQ1 : 1 ≤ Q.card) (hQe : (Q.card : ℝ) ≤ 2 / e)
    (hQT : TutteMargin G (W \ (Q : Set V)) (e / (1 + Q.card))) :
    ∃ k : ℕ, ∀ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
      Removed G W m Q ray k N lam A →
      TutteMargin G (W \ gone Q A) (e ^ 3 / (2 * (2 + e) ^ 2 + e ^ 3)) := by
  obtain ⟨k, hk⟩ :=
    margin_after_removal_bipartite_explicit (ray := ray) he he1 hT hm hbip hQm hQ1 hQT
  refine ⟨k, fun N lam A H => (hk N lam A H).mono ?_⟩
  have h1 : (Q.card : ℝ) * e ≤ 2 := by rwa [le_div_iff₀ he] at hQe
  have h2 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have h3 : ((1 + (Q.card : ℝ)) * e) ^ 2 ≤ (2 + e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc e ^ 3 * (2 * (1 + (Q.card : ℝ)) ^ 2 + e)
      = e * (2 * ((1 + (Q.card : ℝ)) * e) ^ 2 + e ^ 3) := by ring
    _ ≤ e * (2 * (2 + e) ^ 2 + e ^ 3) := mul_le_mul_of_nonneg_left (by linarith) he.le

end Paper1
