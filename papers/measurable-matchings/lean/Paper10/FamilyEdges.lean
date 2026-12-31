import Paper10.Families
import Mathlib.Data.Nat.Find

/-!
# Paper 10: a small family has absorbed its old double neighbors (Lemma 5 (d))

The family of the tail `y` is taken at a later time `t`. If it has at most `t - k` members, then no edge joins it to a vertex outside
that was already double at time `k`.
-/

namespace Paper10

variable {V : Type*} {G : SimpleGraph V} {m : V → V} {K : Set V} {k l t : ℕ} {u v w x y z : V} {p r : ℕ → V} {F : Set V}

/-- A path has more vertices than edges. -/
theorem Alt.succ_le_encard {s : ℕ} (hp : Alt G m K s p l) : ((l + 1 : ℕ) : ℕ∞) ≤ K.encard := by
  classical
  have h1 : (((Finset.range (l + 1)).image p : Finset V) : Set V) ⊆ K := by
    intro v hv
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact hp.mem i (by omega)
  have h2 : ((Finset.range (l + 1)).image p).card = l + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hp.inj i (by omega) j (by omega) e
  calc ((l + 1 : ℕ) : ℕ∞) = (((Finset.range (l + 1)).image p : Finset V) : Set V).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, h2]
    _ ≤ K.encard := Set.encard_le_encard h1

/-- Every member of a family with at most `q` members can be reached by an even path of length at most `q`. -/
theorem family_even_path {q : ℕ} (hF : (Family G m K t y).encard ≤ q) (hw : w ∈ Family G m K t y) :
    ∃ a, Even a ∧ a ≤ q ∧ Reach G m (insert y (Family G m K t y)) a y w := by
  obtain ⟨a, -, h1, -, -, h2, -⟩ := isFamily_family.paths w hw
  refine ⟨a, h1, ?_, h2⟩
  obtain ⟨p, hp, -⟩ := h2
  have h3 := hp.succ_le_encard.trans (Set.encard_insert_le _ y)
  have h4 : ((a + 1 : ℕ) : ℕ∞) ≤ ((q + 1 : ℕ) : ℕ∞) := h3.trans (by push_cast; gcongr)
  have : a + 1 ≤ q + 1 := by exact_mod_cast h4
  omega

/-- **Lemma 5 (d).** Let `y` be a tail at the times `k ≤ t`. If its family at time `t` has at most `t - k` members, then no edge joins
this family to a vertex outside it that is double at time `k`. This is (7). -/
theorem family_no_edge (hm : IsMatching G m) (hkt : k ≤ t) (hyk : y ∈ Tail G m K k) (hyt : y ∈ Tail G m K t)
    (hF : (Family G m K t y).encard ≤ (t - k : ℕ)) (hw : w ∈ Family G m K t y) (hv : v ∈ Dbl G m K k)
    (hvF : v ∉ Family G m K t y) : ¬G.Adj w v := by
  classical
  intro hwv
  set F := Family G m K t y with hFdef
  set q := t - k with hq
  have hFK : insert y F ⊆ K := Set.insert_subset (ev_subset hyt.1) isFamily_family.subset
  have hclosed : ∀ v ∈ F, m v ∈ F := fun v hv => (partner_mem_family hm hv).1
  have hout : m w ≠ v := fun h => hvF (h ▸ hclosed w hw)
  have hvy : v ≠ y := fun h => hyk.2 (h ▸ hv.2)
  have hvL : v ∉ insert y F := by rintro (h | h); exacts [hvy h, hvF h]
  have hvK := ev_subset hv.1
  have hq1 : 1 ≤ q := by
    by_contra h
    have h1 : F.encard ≤ 0 := hF.trans (by exact_mod_cast (by omega : q ≤ 0))
    rw [nonpos_iff_eq_zero, Set.encard_eq_zero] at h1
    rw [h1] at hw
    exact hw
  obtain ⟨aw, haw, hawq, hRw⟩ := family_even_path hF hw
  obtain ⟨l, hl, hlk, x, hx, r, hr, rfl, rfl⟩ := hv.1
  rw [Nat.even_iff] at hl haw
  have hlast : r l ∉ insert y F := hvL
  -- the path to `v` meets the family or `y`
  have hmeet : ∃ i, i ≤ l ∧ r i ∈ insert y F := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs0, hsw⟩ := hRw
    have hst : Alt G m (insert (r l) (insert y F)) (0 + aw) (step w (r l)) 1 :=
      Alt.step (.inr (.inr hw)) (.inl rfl) hwv (by rw [Nat.odd_iff]; exact ⟨fun h => absurd h hout, fun h => by omega⟩)
    have h1 : Reach G m (insert (r l) (insert y F)) (aw + 1) y (r l) := by
      refine ⟨_, (hs.mono (L := insert (r l) (insert y F)) fun _ _ h => .inr h).append hst (by simp [step, hsw]) (fun n hn n' hn' e => ?_),
        by rw [Alt.join_zero, hs0], by rw [Alt.join_end (by simp [step, hsw])]; simp [step]⟩
      unfold step at e
      split_ifs at e
      · exact hs.ne_of_lt hn le_rfl (by rw [e, hsw])
      · exact hlast (e ▸ hs.mem n hn.le)
    have h2 := hr.glue_back hm h1 (Set.insert_subset hvK hFK) (by omega) (by
      rintro j hj (h | h)
      · exact hr.ne_of_lt hj le_rfl h
      · exact hcon j hj.le h)
    exact hyt.2 ⟨_, by rw [Nat.odd_iff]; omega, by omega, _, hx, h2⟩
  -- its first vertex there is `y`
  obtain ⟨hil, hiF⟩ := Nat.find_spec hmeet
  set i := Nat.find hmeet with hi
  have hfirst : ∀ j < i, r j ∉ insert y F := fun j hj h => Nat.find_min hmeet hj ⟨by omega, h⟩
  have hiy : r i = y := by
    rcases hiF with h | h
    · exact h
    exfalso
    have hodd := (hr.take hil).odd_of_first hm (fun h1 => notMem_free_of_family hm h1 hx) hclosed h
      fun j hj h1 => hfirst j hj (.inr h1)
    obtain ⟨a, ha, haq, h1⟩ := family_even_path hF h
    rw [Nat.even_iff] at ha
    rw [Nat.odd_iff] at hodd
    have h2 := (hr.take hil).glue_back hm h1 hFK (by omega) hfirst
    exact hyt.2 ⟨_, by rw [Nat.odd_iff]; omega, by omega, _, hx, h2⟩
  have hieven : i % 2 = 0 := by
    by_contra h
    refine hyk.2 ⟨i, by rw [Nat.odd_iff]; omega, by omega, _, hx, r, hr.take hil, rfl, hiy⟩
  have hei : eDist G m K y ≤ i := (eDist_spec hyk.1).2.2.2 i (Nat.even_iff.2 hieven) ⟨_, hx, r, hr.take hil, rfl, hiy⟩
  -- the last vertex of the path there
  set j := Nat.findGreatest (fun j => r j ∈ insert y F) l with hj
  have hjF : r j ∈ insert y F := Nat.findGreatest_spec (P := fun j => r j ∈ insert y F) hil hiF
  have hij : i ≤ j := Nat.le_findGreatest hil hiF
  have hjl : j < l := lt_of_le_of_ne (Nat.findGreatest_le l) fun h => hlast (h ▸ hjF)
  have hafter : ∀ n, j < n → n ≤ l → r n ∉ insert y F := fun n h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hjeven : j % 2 = 0 := by
    by_contra h
    have h1 : m (r j) = r (j + 1) := (hr.alt j hjl).2 (by rw [Nat.odd_iff]; omega)
    rcases hjF with h2 | h2
    · have := hr.inj j hjl.le i hil (by rw [h2, hiy])
      omega
    · exact hafter (j + 1) (by omega) hjl (.inr (h1 ▸ hclosed _ h2))
  -- an even path from `y` to the last vertex
  obtain ⟨aj, haj, hajq, hRj⟩ : ∃ a, a % 2 = 0 ∧ a ≤ q ∧ Reach G m (insert y F) a y (r j) := by
    rcases hjF with h | h
    · exact ⟨0, rfl, Nat.zero_le _, reach_zero.2 ⟨.inl rfl, h.symm⟩⟩
    · obtain ⟨a, h1, h2, h3⟩ := family_even_path hF h
      exact ⟨a, Nat.even_iff.1 h1, h2, h3⟩
  -- the vertices after the last exit
  set D : Set V := {w | ∃ n, j < n ∧ n ≤ l ∧ r n = w} with hD
  have hsub : insert y F ⊆ insert y (F ∪ D) := Set.insert_subset_insert Set.subset_union_left
  have hfam : IsFamily G m K t y (F ∪ D) := by
    refine ⟨Set.union_subset isFamily_family.subset ?_, ?_⟩
    · rintro w ⟨n, -, hn, rfl⟩
      exact hr.mem n hn
    rintro w (h | ⟨n, hjn, hnl, rfl⟩)
    · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := isFamily_family.paths w h
      exact ⟨a, b, h1, h2, h3, h4.mono hsub, h5.mono hsub⟩
    -- first route: inside the family to the last exit, and then along the path
    have h1 : Reach G m (insert y (F ∪ D)) (aj + (n - j)) y (r n) := by
      obtain ⟨s, hs, hs0, hsj⟩ := hRj
      have h2 : Alt G m (insert y (F ∪ D)) (0 + aj) (fun c => r (j + c)) (n - j) := by
        have h3 := ((hr.drop hjl.le).take (show n - j ≤ l - j by omega)).phase (t := 0 + aj) (by omega)
        refine ⟨fun c hc => ?_, h3.inj, h3.adj, h3.alt⟩
        rcases Nat.eq_zero_or_pos c with rfl | h0
        · exact hsub hjF
        · exact .inr (.inr ⟨j + c, by omega, by omega, rfl⟩)
      refine ⟨_, (hs.mono fun _ _ h => hsub h).append h2 hsj (fun c hc c' hc' e => ?_), by rw [Alt.join_zero, hs0], ?_⟩
      · rcases Nat.eq_zero_or_pos c' with rfl | h0
        · exact hs.ne_of_lt hc le_rfl (e.trans hsj.symm)
        · exact hafter (j + c') (by omega) (by omega) (e ▸ hs.mem c hc.le)
      · rw [Alt.join_end (q := fun c => r (j + c)) hsj]
        simp only [Nat.add_sub_cancel' hjn.le]
    -- second route: inside the family to `w`, across the edge, and then backwards
    have h2 : Reach G m (insert y (F ∪ D)) (aw + (1 + (l - n))) y (r n) := by
      obtain ⟨s, hs, hs0, hsw⟩ := hRw
      have hst : Alt G m (insert y (F ∪ D)) (0 + aw) (step w (r l)) 1 :=
        Alt.step (.inr (.inl hw)) (.inr (.inr ⟨l, hjl, le_rfl, rfl⟩)) hwv
          (by rw [Nat.odd_iff]; exact ⟨fun h => absurd h hout, fun h => by omega⟩)
      have hb : Alt G m (insert y (F ∪ D)) (0 + aw + 1) (fun c => r (l - c)) (l - n) := by
        have h3 := ((hr.reverse hm).take (Nat.sub_le l n)).phase (t := 0 + aw + 1) (by omega)
        exact ⟨fun c hc => .inr (.inr ⟨l - c, by omega, by omega, rfl⟩), h3.inj, h3.adj, h3.alt⟩
      have hstb := hst.append hb (by simp [step]) (fun c hc c' hc' e => by
        obtain rfl : c = 0 := by omega
        have h4 : w = r (l - c') := by simpa [step] using e
        exact hafter (l - c') (by omega) (by omega) (h4 ▸ .inr hw))
      have h0 : Alt.join (step w (r l)) 1 (fun c => r (l - c)) 0 = w := by rw [Alt.join_zero]; simp [step]
      refine ⟨_, (hs.mono fun _ _ h => hsub h).append hstb (by rw [h0, hsw]) (fun c hc c' hc' e => ?_),
        by rw [Alt.join_zero, hs0], ?_⟩
      · rcases Nat.eq_zero_or_pos c' with rfl | h1
        · rw [h0] at e
          exact hs.ne_of_lt hc le_rfl (by rw [e, hsw])
        · rw [Alt.join_right (by simp [step]) (by omega)] at e
          exact hafter (l - (c' - 1)) (by omega) (by omega) (e ▸ hs.mem c hc.le)
      · rw [Alt.join_end (by rw [h0, hsw]), Alt.join_end (q := fun c => r (l - c)) (by simp [step])]
        simp only [Nat.sub_sub_self hnl]
    rcases Nat.even_or_odd n with h3 | h3
    · rw [Nat.even_iff] at h3
      exact ⟨_, _, by rw [Nat.even_iff]; omega, by rw [Nat.odd_iff]; omega, by omega, h1, h2⟩
    · rw [Nat.odd_iff] at h3
      exact ⟨_, _, by rw [Nat.even_iff]; omega, by rw [Nat.odd_iff]; omega, by omega, h2, h1⟩
  exact hvF (hfam.le (.inr ⟨l, hjl, le_rfl, rfl⟩))

/-- **Lemma 5 (families).** Let `K` be the vertex set of a finite graph, and let the matching cover all vertices of `K` except the
root `x`. Let `y` be a tail at time `k`.

(a) The family of `y` consists of double vertices, and it contains the partner of each of its elements.
(b) If `y` does not become double in the next step, all neighbors of `y` that are double at time `k` belong to its family.
(c) If this holds for another tail `z` as well, then the two families are disjoint.
(d) If `y` is still a tail at a later time `t` and its family has at most `t - k` members, then no edge joins this family to a vertex
outside it that is double at time `k`. -/
theorem lemma5 (hm : IsMatching G m) (hK : K.Finite) (_hx : Free m K = {x}) (hy : y ∈ Tail G m K k) :
    (Family G m K k y ⊆ Dbl G m K k ∧ ∀ v ∈ Family G m K k y, m v ∈ Family G m K k y) ∧
    (y ∉ Od G m K (k + 1) → ∀ v ∈ Dbl G m K k, G.Adj y v → v ∈ Family G m K k y) ∧
    (∀ z ∈ Tail G m K k, z ≠ y → y ∉ Od G m K (k + 1) → z ∉ Od G m K (k + 1) →
      Disjoint (Family G m K k y) (Family G m K k z)) ∧
    ∀ t, k ≤ t → y ∈ Tail G m K t → (Family G m K t y).ncard ≤ t - k →
      ∀ w ∈ Family G m K t y, ∀ v ∈ Dbl G m K k \ Family G m K t y, ¬G.Adj w v := by
  refine ⟨⟨family_subset_dbl hm hy, fun v hv => (partner_mem_family hm hv).1⟩, fun h v hv hyv => mem_family_of_adj hm hy h hv hyv,
    fun z hz hzy h h' => family_disjoint hm hy hz hzy.symm h h', fun t hkt hyt hF w hw v hv => ?_⟩
  have h1 : (Family G m K t y).Finite := hK.subset isFamily_family.subset
  exact family_no_edge hm hkt hy hyt (by rw [← h1.cast_ncard_eq]; exact_mod_cast hF) hw hv.1 hv.2

end Paper10
