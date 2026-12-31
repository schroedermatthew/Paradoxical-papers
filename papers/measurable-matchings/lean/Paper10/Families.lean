import Paper10.Search

/-!
# Paper 10: families of double vertices (Lemma 5)

`Family k y` is the family `F_k(y)` of a tail `y` at time `k`, the largest set of vertices in which every vertex can be reached from
`y` by an even and by an odd alternating path inside the family with a bound for the sum of the two lengths.
-/

namespace Paper10

variable {V : Type*} (G : SimpleGraph V) (m : V → V) (K : Set V)

/-- The smallest length `e(y)` of an even path to `y` as a natural number. It is used only for points that such a path reaches. -/
noncomputable def eDist (y : V) : ℕ := (eLen G m K y).toNat

/-- The property in the definition of the family of `y` at time `k`. -/
structure IsFamily (k : ℕ) (y : V) (F : Set V) : Prop where
  subset : F ⊆ K
  paths : ∀ v ∈ F, ∃ a b, Even a ∧ Odd b ∧ a + b + eDist G m K y ≤ 2 * k + 1 ∧
    Reach G m (insert y F) a y v ∧ Reach G m (insert y F) b y v

/-- The family `F_k(y)`. -/
def Family (k : ℕ) (y : V) : Set V := ⋃₀ {F | IsFamily G m K k y F}

variable {G m K} {k k' l t : ℕ} {u v w x y z : V} {p r : ℕ → V} {F L : Set V}

/-- The distance `e(y)` is attained, and it is the smallest one. -/
theorem eDist_spec (hy : y ∈ Ev G m K k) : (∃ x ∈ Free m K, Reach G m K (eDist G m K y) x y) ∧ Even (eDist G m K y) ∧
    eDist G m K y ≤ 2 * k ∧ ∀ l, Even l → (∃ x ∈ Free m K, Reach G m K l x y) → eDist G m K y ≤ l := by
  classical
  obtain ⟨l₀, h1, h2, h3⟩ := hy
  have hne : ∃ l, l ∈ {l : ℕ | Even l ∧ ∃ x ∈ Free m K, Reach G m K l x y} := ⟨l₀, h1, h3⟩
  have h4 : eLen G m K y = (Nat.find hne : ℕ) :=
    le_antisymm (iInf₂_le _ (Nat.find_spec hne)) (le_iInf₂ fun l hl => by exact_mod_cast Nat.find_min' hne hl)
  have h5 : eDist G m K y = Nat.find hne := by rw [eDist, h4, ENat.toNat_natCast]
  rw [h5]
  exact ⟨(Nat.find_spec hne).2, (Nat.find_spec hne).1, (Nat.find_min' hne ⟨h1, h3⟩).trans h2, fun l h6 h7 =>
    Nat.find_min' hne ⟨h6, h7⟩⟩

/-- The family has the property, because unions of sets with this property have it as well. -/
theorem isFamily_family : IsFamily G m K k y (Family G m K k y) where
  subset := Set.sUnion_subset fun _ h => h.subset
  paths := by
    rintro v ⟨F, hF, hv⟩
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hF.paths v hv
    have h6 : insert y F ⊆ insert y (Family G m K k y) := Set.insert_subset_insert (Set.subset_sUnion_of_mem hF)
    exact ⟨a, b, h1, h2, h3, h4.mono h6, h5.mono h6⟩

/-- It is the largest set with this property. -/
theorem IsFamily.le (h : IsFamily G m K k y F) : F ⊆ Family G m K k y := Set.subset_sUnion_of_mem h

theorem family_mono (h : k ≤ k') : Family G m K k y ⊆ Family G m K k' y :=
  Set.sUnion_subset fun _ hF => IsFamily.le ⟨hF.subset, fun v hv => by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := hF.paths v hv
    exact ⟨a, b, h1, h2, by omega, h4⟩⟩

/-- No odd alternating path leads from `y` to `y`, so the family does not contain `y`. -/
theorem notMem_family : y ∉ Family G m K k y := fun h => by
  obtain ⟨a, b, -, h2, -, -, h5⟩ := isFamily_family.paths y h
  rw [h5.eq_of_odd_self] at h2
  exact absurd h2 (by decide)

/-- **Lemma 5 (a), second part.** The family contains the partner of each of its elements. -/
theorem partner_mem_family (hm : IsMatching G m) (hv : v ∈ Family G m K k y) : m v ∈ Family G m K k y ∧ m v ≠ v := by
  obtain ⟨a, b, h1, -, -, h4, -⟩ := isFamily_family.paths v hv
  have hvy : y ≠ v := fun h => notMem_family (h ▸ hv)
  obtain ⟨p, hp, h5, rfl⟩ := h4
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => hvy (by rw [← h5, h])
  have h6 := hp.last_even hm ha h1
  refine ⟨?_, by rw [h6]; exact hp.ne_of_lt (by omega) le_rfl⟩
  rcases hp.mem (a - 1) (Nat.sub_le a 1) with h7 | h7
  · -- the partner has an odd position on the path, so it is not `y`
    have := hp.inj _ (Nat.sub_le a 1) 0 (Nat.zero_le a) (by rw [h7, h5])
    rw [Nat.even_iff] at h1
    omega
  · rwa [h6]

/-- No even path of positive length ends at a point without a partner, so the family contains no root. -/
theorem notMem_free_of_family (hm : IsMatching G m) (hv : v ∈ Family G m K k y) : v ∉ Free m K := fun h => by
  obtain ⟨h1, h2⟩ := partner_mem_family hm hv
  exact h2 (h.2 (isFamily_family.subset h1))

/-- Follow `r` for `i` steps and then return to `y` on a path inside `L`. -/
theorem Alt.glue_back (hm : IsMatching G m) {i a : ℕ} (hr : Alt G m K 0 r i) (hq : Reach G m L a y (r i)) (hL : L ⊆ K)
    (hpar : (a + 1) % 2 = i % 2) (hd : ∀ j < i, r j ∉ L) : Reach G m K (i + a) (r 0) y := by
  obtain ⟨q, hq, rfl, h2⟩ := hq
  have h3 : r i = q (a - 0) := h2.symm
  refine ⟨_, hr.append (((hq.mono fun _ _ h => hL h).reverse hm).phase (by omega)) h3 fun j hj n hn e => hd j hj ?_, Alt.join_zero, ?_⟩
  · rw [e]; exact hq.mem _ (by omega)
  · rw [Alt.join_end (q := fun i => q (a - i)) h3, Nat.sub_self]

/-- Follow `r` for `i` steps and then go on inside `L`. -/
theorem Alt.glue_fwd {i a : ℕ} (hr : Alt G m K 0 r i) (hq : Reach G m L a (r i) v) (hL : L ⊆ K) (hi : Even i)
    (hd : ∀ j < i, r j ∉ L) : Reach G m K (i + a) (r 0) v := by
  obtain ⟨q, hq, h1, rfl⟩ := hq
  rw [Nat.even_iff] at hi
  refine ⟨_, hr.append ((hq.mono fun _ _ h => hL h).phase (by omega)) h1.symm fun j hj n hn e => hd j hj ?_, Alt.join_zero,
    Alt.join_end h1.symm⟩
  rw [e]; exact hq.mem _ hn

/-- A path from a root enters a set that is closed under partners at an odd time. -/
theorem Alt.odd_of_first (hm : IsMatching G m) {i : ℕ} (hr : Alt G m K 0 r i) (h0 : r 0 ∉ F) (hF : ∀ v ∈ F, m v ∈ F) (hi : r i ∈ F)
    (hd : ∀ j < i, r j ∉ F) : Odd i := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h1 => h0 (h1 ▸ hi)
  exact hd (i - 1) (by omega) (by rw [← hr.last_even hm hi0 h]; exact hF _ hi)

/-- A shortest even path to a tail does not meet its family. -/
theorem prefix_disjoint (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hp : Alt G m K 0 p (eDist G m K y)) (h0 : p 0 ∈ Free m K)
    (h1 : p (eDist G m K y) = y) : ∀ i < eDist G m K y, p i ∉ insert y (Family G m K k y) := by
  classical
  set F := Family G m K k y with hFdef
  have hF : ∀ i, i ≤ eDist G m K y → p i ∉ F := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hie, hiF⟩ := Nat.find_spec hcon
    set i := Nat.find hcon with hi
    have hfirst : ∀ j < i, p j ∉ F := fun j hj h => Nat.find_min hcon hj ⟨by omega, h⟩
    have hlt : i < eDist G m K y := lt_of_le_of_ne hie fun h => notMem_family (by rw [h, h1] at hiF; exact hiF)
    have hodd := (hp.take hie).odd_of_first hm (fun h => notMem_free_of_family hm h h0) (fun v hv => (partner_mem_family hm hv).1)
      hiF hfirst
    obtain ⟨a, b, h3, h4, h5, h6, -⟩ := isFamily_family.paths _ hiF
    -- return to `y` on the even path inside the family
    have h7 := (hp.take hie).glue_back hm h6 (Set.insert_subset (ev_subset hy.1) isFamily_family.subset)
      (by rw [Nat.even_iff] at h3; rw [Nat.odd_iff] at hodd; omega) (by
        rintro j hj (h8 | h8)
        · exact hp.ne_of_lt (hj.trans hlt) le_rfl (by rw [h8, h1])
        · exact hfirst j hj h8)
    refine hy.2 ⟨_, hodd.add_even h3, ?_, _, h0, h7⟩
    have := h4.pos
    omega
  rintro i hi (h | h)
  · exact hp.ne_of_lt hi le_rfl (by rw [h, h1])
  · exact hF i hi.le h

/-- **Lemma 5 (a), first part.** The family of a tail at time `k` consists of vertices that are double at time `k`. -/
theorem family_subset_dbl (hm : IsMatching G m) (hy : y ∈ Tail G m K k) : Family G m K k y ⊆ Dbl G m K k := by
  intro v hv
  obtain ⟨⟨x, hx, p, hp, rfl, h1⟩, h2, h3, -⟩ := eDist_spec hy.1
  have hdis := prefix_disjoint hm hy hp hx h1
  obtain ⟨a, b, h4, h5, h6, h7, h8⟩ := isFamily_family.paths v hv
  have hsub := Set.insert_subset (ev_subset hy.1) (isFamily_family (G := G) (m := m) (K := K) (k := k) (y := y)).subset
  have ha : 2 ≤ a := by
    have : a ≠ 0 := by
      rintro rfl
      rw [reach_zero] at h7
      exact notMem_family (h7.2 ▸ hv)
    rw [Nat.even_iff] at h4
    omega
  have hb := h5.pos
  exact ⟨⟨_, h2.add h4, by omega, _, hx, hp.glue_fwd (h1.symm ▸ h7) hsub h2 hdis⟩,
    ⟨_, h2.add_odd h5, by omega, _, hx, hp.glue_fwd (h1.symm ▸ h8) hsub h2 hdis⟩⟩

/-- **Lemma 5 (b).** If the tail `y` does not become double in the next step, then its neighbors that are double at time `k` belong
to its family. -/
theorem mem_family_of_adj (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hy' : y ∉ Od G m K (k + 1)) (hv : v ∈ Dbl G m K k)
    (hyv : G.Adj y v) : v ∈ Family G m K k y := by
  have hyK := ev_subset hy.1
  have hvK := ev_subset hv.1
  have hout : m y ≠ v := partner_ne_of_tail hm hy hv.1 hyv.ne
  have hout' : m v ≠ y := fun h => hout ((hm.eq_iff).1 h)
  obtain ⟨l, hl, hlk, x, hx, p, hp, rfl, rfl⟩ := hv.1
  -- the path to `v` contains `y`
  obtain ⟨i, hil, hiy⟩ : ∃ i ≤ l, p i = y := by
    by_contra hcon
    push Not at hcon
    refine hy' ⟨l + 1, hl.add_one, by omega, _, hx, ?_⟩
    exact hp.glue_fwd (L := {p l, y}) (reach_one (by simp) (by simp) hyv.symm hout') (Set.insert_subset hvK (by simpa using hyK)) hl
      (fun j hj => by
        rintro (h | h)
        · exact hp.ne_of_lt hj le_rfl h
        · exact hcon j hj.le h)
  have hi : Even i := by
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    refine hy.2 ⟨i, h, ?_, _, hx, p, hp.take hil, rfl, hiy⟩
    rw [Nat.odd_iff] at h
    omega
  have hei : eDist G m K y ≤ i := (eDist_spec hy.1).2.2.2 i hi ⟨_, hx, p, hp.take hil, rfl, hiy⟩
  have hil' : i < l := lt_of_le_of_ne hil fun h => hyv.ne (by rw [← hiy, h])
  rw [Nat.even_iff] at hi hl
  -- the vertices after `y`
  set D : Set V := {w | ∃ j, i < j ∧ j ≤ l ∧ p j = w} with hD
  have hfam : IsFamily G m K k y D := by
    refine ⟨?_, ?_⟩
    · rintro w ⟨j, -, hj, rfl⟩
      exact hp.mem j hj
    rintro w ⟨j, hij, hj, rfl⟩
    -- follow the path
    have h1 : Reach G m (insert y D) (j - i) y (p j) := by
      refine ⟨fun n => p (i + n), ⟨fun n hn => ?_, fun n hn n' hn' e => ?_, fun n hn => hp.adj (i + n) (by omega), fun n hn => ?_⟩,
        hiy, by simp only [Nat.add_sub_cancel' hij.le]⟩
      · rcases Nat.eq_zero_or_pos n with rfl | h0
        · exact .inl hiy
        · exact .inr ⟨i + n, by omega, by omega, rfl⟩
      · have := hp.inj _ (by omega) _ (by omega) e
        omega
      · rw [show i + (n + 1) = i + n + 1 by omega, hp.alt (i + n) (by omega), Nat.odd_iff, Nat.odd_iff]
        omega
    -- go to `v` first and then follow the path backwards
    have h2 : Reach G m (insert y D) (1 + (l - j)) y (p j) := by
      have hq : Alt G m (insert y D) (0 + 1) (fun n => p (l - n)) (l - j) := by
        have h3 := ((hp.reverse hm).take (Nat.sub_le l j)).phase (t := 0 + 1) (by omega)
        exact ⟨fun n hn => .inr ⟨l - n, by omega, by omega, rfl⟩, h3.inj, h3.adj, h3.alt⟩
      have hs : Alt G m (insert y D) 0 (step y (p l)) 1 :=
        Alt.step (.inl rfl) (.inr ⟨l, hil', le_rfl, rfl⟩) hyv (by simpa using hout)
      refine ⟨_, hs.append hq (by simp [step]) (fun n hn n' hn' e => ?_), by rw [Alt.join_zero]; simp [step], ?_⟩
      · obtain rfl : n = 0 := by omega
        have h4 : p i = p (l - n') := by rw [hiy]; simpa [step] using e
        have := hp.inj _ hil _ (by omega) h4
        omega
      · rw [Alt.join_end (q := fun n => p (l - n)) (by simp [step])]
        simp only [Nat.sub_sub_self hj]
    rcases Nat.even_or_odd (j - i) with h5 | h5
    · exact ⟨_, _, h5, by rw [Nat.odd_iff]; rw [Nat.even_iff] at h5; omega, by omega, h1, h2⟩
    · exact ⟨_, _, by rw [Nat.even_iff]; rw [Nat.odd_iff] at h5; omega, h5, by omega, h2, h1⟩
  exact hfam.le ⟨l, hil', le_rfl, rfl⟩

/-- One half of the proof of Lemma 5 (c). The number `a` is the length of a shortest path from `y` inside its family to a common
vertex, and `c` is the same for `z`. -/
theorem family_disjoint_aux (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hz : z ∈ Tail G m K k) (hyz : y ≠ z) {a c : ℕ}
    (ha : ∃ v ∈ Family G m K k y ∩ Family G m K k z, Reach G m (insert y (Family G m K k y)) a y v)
    (hamin : ∀ a' < a, ¬∃ v ∈ Family G m K k y ∩ Family G m K k z, Reach G m (insert y (Family G m K k y)) a' y v)
    (hcmin : ∀ c' < c, ¬∃ v ∈ Family G m K k y ∩ Family G m K k z, Reach G m (insert z (Family G m K k z)) c' z v)
    (hac : eDist G m K y + a ≤ eDist G m K z + c) : y ∈ Od G m K (k + 1) ∨ z ∈ Od G m K (k + 1) := by
  obtain ⟨v, hv, q, hq, h0, rfl⟩ := ha
  have hoff : ∀ i < a, q i ∉ Family G m K k y ∩ Family G m K k z := fun i hi h => hamin i hi ⟨q i, h, q, hq.take hi.le, h0, rfl⟩
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => notMem_family (by rw [h, h0] at hv; exact hv.1)
  -- the last edge of the path is outside the matching
  have hodd : Odd a := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    refine hoff (a - 1) (by omega) ?_
    rw [← hq.last_even hm ha0 h]
    exact ⟨(partner_mem_family hm hv.1).1, (partner_mem_family hm hv.2).1⟩
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := isFamily_family.paths _ hv.2
  have hct : c ≤ t := by
    by_contra h
    exact hcmin t (by omega) ⟨_, hv, h5⟩
  have hyF : ∀ {u}, u ∈ Family G m K k z → u ≠ y := fun hu h => hy.2 (h ▸ (family_subset_dbl hm hz hu).2)
  have hzF : ∀ {u}, u ∈ Family G m K k y → u ≠ z := fun hu h => hz.2 (h ▸ (family_subset_dbl hm hy hu).2)
  have hyK := Set.insert_subset (ev_subset hy.1) (isFamily_family (G := G) (m := m) (K := K) (k := k) (y := y)).subset
  have hzK := Set.insert_subset (ev_subset hz.1) (isFamily_family (G := G) (m := m) (K := K) (k := k) (y := z)).subset
  -- an odd path from `y` to `z`
  have h6 : Reach G m K (a + s) (q 0) z := (hq.mono fun _ _ h => hyK h).glue_back hm h4 hzK
    (by rw [Nat.even_iff] at h1; rw [Nat.odd_iff] at hodd; omega) (by
      intro j hj h
      rcases hq.mem j hj.le with h7 | h7
      · rcases h with h | h
        · exact hyz (h7.symm.trans h)
        · exact hyF h h7
      · rcases h with h | h
        · exact hzF h7 h
        · exact hoff j hj ⟨h7, h⟩)
  rw [h0] at h6
  obtain ⟨⟨x, hx, h7⟩, h8, -, -⟩ := eDist_spec hy.1
  obtain ⟨l, hl, hle, h9 | h9⟩ := lemma4 hm hx h8 (hodd.add_even h1) h7 h6
  · exact .inl ⟨l, hl, by omega, x, hx, h9⟩
  · exact .inr ⟨l, hl, by omega, x, hx, h9⟩

/-- **Lemma 5 (c).** The families of two tails that do not become double in the next step are disjoint. -/
theorem family_disjoint (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hz : z ∈ Tail G m K k) (hyz : y ≠ z)
    (hy' : y ∉ Od G m K (k + 1)) (hz' : z ∉ Od G m K (k + 1)) : Disjoint (Family G m K k y) (Family G m K k z) := by
  classical
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.1 hne
  have h1 : ∃ a, ∃ v ∈ Family G m K k y ∩ Family G m K k z, Reach G m (insert y (Family G m K k y)) a y v := by
    obtain ⟨a, -, -, -, -, h, -⟩ := isFamily_family.paths v hv.1
    exact ⟨a, v, hv, h⟩
  have h2 : ∃ c, ∃ v ∈ Family G m K k y ∩ Family G m K k z, Reach G m (insert z (Family G m K k z)) c z v := by
    obtain ⟨a, -, -, -, -, h, -⟩ := isFamily_family.paths v hv.2
    exact ⟨a, v, hv, h⟩
  rcases le_total (eDist G m K y + Nat.find h1) (eDist G m K z + Nat.find h2) with h | h
  · exact (family_disjoint_aux hm hy hz hyz (Nat.find_spec h1) (fun _ h => Nat.find_min h1 h) (fun _ h => Nat.find_min h2 h) h).elim
      hy' hz'
  · rw [Set.inter_comm] at hne
    have h1' := Nat.find_spec h1
    have h2' := Nat.find_spec h2
    exact (family_disjoint_aux hm hz hy hyz.symm (by simpa only [Set.inter_comm] using h2')
      (fun a ha => by simpa only [Set.inter_comm] using Nat.find_min h2 ha)
      (fun a ha => by simpa only [Set.inter_comm] using Nat.find_min h1 ha) h).elim hz' hy'

end Paper10
