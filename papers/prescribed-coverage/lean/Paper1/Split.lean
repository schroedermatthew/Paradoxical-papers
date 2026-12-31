import Paper1.TutteLF
import Paper1.Ears

/-!
# Distances inside a set of vertices, tests, and their connected parts (Section 1.1)
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-! ### Balls -/

theorem ball_subset {P : Set V} (hP : P ⊆ W) : ∀ r, ball G W P r ⊆ W := by
  intro r
  induction r with
  | zero => exact hP
  | succ r ih => exact Set.union_subset ih fun z hz => hz.1

theorem ball_mono_left {W' P : Set V} (h : W ⊆ W') : ∀ r, ball G W P r ⊆ ball G W' P r := by
  intro r
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih =>
    rintro z (hz | ⟨hz, y, hy, hyz⟩)
    · exact Or.inl (ih hz)
    · exact Or.inr ⟨h hz, y, ih hy, hyz⟩

/-- The triangle inequality. -/
theorem ball_add {P : Set V} {r : ℕ} {z : V} (hz : z ∈ ball G W P r) :
    ∀ {s : ℕ} {w : V}, w ∈ ball G W {z} s → w ∈ ball G W P (r + s) := by
  intro s
  induction s with
  | zero =>
    intro w hw
    have h : w = z := hw
    rw [h]
    exact hz
  | succ s ih =>
    rintro w (hw | ⟨hwW, y, hy, hyw⟩)
    · exact ball_mono (by omega) (ih hw)
    · exact ball_succ_of_adj (ih hy) hwW hyw

theorem mem_ball_self (a : V) (r : ℕ) : a ∈ ball G W {a} r :=
  ball_mono (Nat.zero_le r) (show a ∈ ball G W {a} 0 from rfl)

theorem mem_ball_one {a b : V} (hb : b ∈ W) (h : G.Adj a b) : b ∈ ball G W {a} 1 :=
  ball_succ_of_adj (r := 0) rfl hb h

theorem ball_symm {a : V} (ha : a ∈ W) :
    ∀ {r : ℕ} {b : V}, b ∈ ball G W {a} r → a ∈ ball G W {b} r := by
  intro r
  induction r with
  | zero =>
    intro b h
    have h : b = a := h
    rw [h]
    exact rfl
  | succ r ih =>
    rintro b (h | ⟨_, y, hy, hyb⟩)
    · exact ball_mono (by omega) (ih h)
    · have hyW : y ∈ W := ball_subset (Set.singleton_subset_iff.2 ha) r hy
      have h2 := ball_add (mem_ball_one hyW hyb.symm) (ih hy)
      rwa [Nat.add_comm] at h2

theorem mem_ball_iff {P : Set V} :
    ∀ {r : ℕ} {z : V}, z ∈ ball G W P r ↔ ∃ p ∈ P, z ∈ ball G W {p} r := by
  intro r
  induction r with
  | zero =>
    intro z
    constructor
    · exact fun h => ⟨z, h, rfl⟩
    · rintro ⟨p, hp, h⟩
      have h : z = p := h
      rw [h]
      exact hp
  | succ r ih =>
    intro z
    constructor
    · rintro (h | ⟨hz, y, hy, hyz⟩)
      · obtain ⟨p, hp, h⟩ := ih.1 h
        exact ⟨p, hp, Or.inl h⟩
      · obtain ⟨p, hp, h⟩ := ih.1 hy
        exact ⟨p, hp, Or.inr ⟨hz, y, h, hyz⟩⟩
    · rintro ⟨p, hp, h | ⟨hz, y, hy, hyz⟩⟩
      · exact Or.inl (ih.2 ⟨p, hp, h⟩)
      · exact Or.inr ⟨hz, y, ih.2 ⟨p, hp, hy⟩, hyz⟩

/-- On the whole vertex set, `ball` is the ball for the usual graph distance. -/
theorem mem_ball_univ_iff {a : V} {r : ℕ} : ∀ {b : V},
    b ∈ ball G Set.univ {a} r ↔ G.edist a b ≤ r := by
  intro b
  constructor
  · intro h
    induction r generalizing b with
    | zero =>
      have h : b = a := h
      rw [h]
      simp
    | succ r ih =>
      rcases h with h | ⟨_, y, hy, hyb⟩
      · exact (ih h).trans (by exact_mod_cast Nat.le_succ r)
      · calc G.edist a b ≤ G.edist a y + G.edist y b := SimpleGraph.edist_triangle
          _ ≤ r + 1 := add_le_add (ih hy) (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.2 hyb))
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · intro h
    have hne : G.edist a b ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top r) h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ r := by
      rw [← hp] at h
      exact_mod_cast h
    have key : ∀ (u v : V) (q : G.Walk u v), v ∈ ball G Set.univ {u} q.length := by
      intro u v q
      induction q with
      | nil => exact rfl
      | @cons u v w hadj q ih =>
        have h2 := ball_add (mem_ball_one (Set.mem_univ v) hadj) ih
        rwa [Nat.add_comm] at h2
    exact ball_mono hlen (key a b p)

/-! ### Connected finite sets -/

theorem connected_induct {c : Finset V} (h : (G.induce (c : Set V)).Connected) {p : V → Prop}
    {a : V} (ha : a ∈ c) (h0 : p a) (step : ∀ x ∈ c, ∀ y ∈ c, G.Adj x y → p x → p y) :
    ∀ x ∈ c, p x := by
  intro x hx
  have key : ∀ (u v : (c : Set V)), (G.induce (c : Set V)).Walk u v → p u → p v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      exact fun hu => ih (step _ (Finset.mem_coe.1 (Subtype.coe_prop _)) _
        (Finset.mem_coe.1 (Subtype.coe_prop _)) hadj hu)
  obtain ⟨w⟩ := h.preconnected ⟨a, Finset.mem_coe.2 ha⟩ ⟨x, Finset.mem_coe.2 hx⟩
  exact key _ _ w h0

/-- The connected part of a finite set that contains a given vertex. -/
theorem exists_part (A : Finset V) {v : V} (hv : v ∈ A) :
    ∃ D ⊆ A, v ∈ D ∧ (G.induce (D : Set V)).Connected ∧
      ∀ x ∈ D, ∀ y ∈ A, G.Adj x y → y ∈ D := by
  classical
  let H := G.induce (A : Set V)
  let D : Finset V := A.filter fun x =>
    ∃ hx : x ∈ (A : Set V), H.Reachable ⟨v, Finset.mem_coe.2 hv⟩ ⟨x, hx⟩
  have hvD : v ∈ D :=
    Finset.mem_filter.2 ⟨hv, Finset.mem_coe.2 hv, SimpleGraph.Reachable.refl _⟩
  have hstep : ∀ x ∈ D, ∀ y ∈ A, G.Adj x y → y ∈ D := by
    intro x hx y hy hxy
    obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.1 hx
    have hadj : H.Adj ⟨x, hx1⟩ ⟨y, Finset.mem_coe.2 hy⟩ := hxy
    exact Finset.mem_filter.2 ⟨hy, Finset.mem_coe.2 hy, hx2.trans hadj.reachable⟩
  refine ⟨D, Finset.filter_subset _ _, hvD, connected_of_spread ⟨v, hvD⟩ ?_, hstep⟩
  rintro p ⟨b, hb, hpb⟩ hp x hx
  obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.1 hb
  obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.1 hx
  obtain ⟨w⟩ := hb2.symm.trans hx2
  have walk : ∀ (u v : (A : Set V)), H.Walk u v → (u : V) ∈ D → p u → p v := by
    intro u v w
    induction w with
    | nil => exact fun _ hu => hu
    | @cons u v _ hadj _ ih =>
      intro huD hpu
      have hvD := hstep u huD v (Finset.mem_coe.1 v.2) hadj
      exact ih hvD (hp u huD v hvD hadj hpu)
  exact walk _ _ w hb hpb

/-- In a connected finite set a ball of radius `r` has at least `r + 1` points, unless it is
everything. -/
theorem ball_growth {F : Finset V} (hF : (G.induce (F : Set V)).Connected) {u : V} (hu : u ∈ F) :
    ∀ r : ℕ, ∃ B ⊆ F, (∀ x ∈ B, x ∈ ball G (F : Set V) {u} r) ∧ min F.card (r + 1) ≤ B.card := by
  classical
  intro r
  induction r with
  | zero =>
    refine ⟨{u}, Finset.singleton_subset_iff.2 hu, fun x hx => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hx]
      exact rfl
    · rw [Finset.card_singleton]
      exact min_le_right _ _
  | succ r ih =>
    obtain ⟨B, hBF, hB, hc⟩ := ih
    by_cases hall : ∀ x ∈ F, x ∈ ball G (F : Set V) {u} r
    · exact ⟨F, Finset.Subset.refl _, fun x hx => Or.inl (hall x hx), min_le_left _ _⟩
    · obtain ⟨y, z, hz, hyz, hyb, hzb⟩ : ∃ y, ∃ z ∈ F, G.Adj y z ∧
          y ∈ ball G (F : Set V) {u} r ∧ z ∉ ball G (F : Set V) {u} r := by
        by_contra hcon
        refine hall (connected_induct hF hu (mem_ball_self u r) fun y _ z hz hyz hyb => ?_)
        by_contra hzb
        exact hcon ⟨y, z, hz, hyz, hyb, hzb⟩
      have hzB : z ∉ B := fun h => hzb (hB z h)
      refine ⟨insert z B, Finset.insert_subset hz hBF, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ball_succ_of_adj hyb (Finset.mem_coe.2 hz) hyz
        · exact Or.inl (hB x hx)
      · rw [Finset.card_insert_of_notMem hzB]
        omega

/-- Two points of a connected finite set `F` are joined inside `F` by at most `|F| - 1` edges. -/
theorem mem_ball_of_connected {F : Finset V} (hF : (G.induce (F : Set V)).Connected) {u x : V}
    (hu : u ∈ F) (hx : x ∈ F) : x ∈ ball G (F : Set V) {u} (F.card - 1) := by
  obtain ⟨B, hBF, hB, hc⟩ := ball_growth hF hu (F.card - 1)
  have hpos : 0 < F.card := Finset.card_pos.2 ⟨u, hu⟩
  have hBF' : B = F := Finset.eq_of_subset_of_card_le hBF (by omega)
  exact hB x (by rw [hBF']; exact hx)

/-! ### Tests -/

open Classical in
/-- The vertex set `F` of the test given by the cut `S` and the components `C`. -/
noncomputable def testSet (S : Finset V) (C : Finset (Finset V)) : Finset V := S ∪ C.biUnion id

theorem mem_testSet {S : Finset V} {C : Finset (Finset V)} {x : V} :
    x ∈ testSet S C ↔ x ∈ S ∨ ∃ c ∈ C, x ∈ c := by
  simp [testSet]

theorem card_testSet {S : Finset V} {C : Finset (Finset V)} (hC : ∀ c ∈ C, IsOddComp G W S c) :
    ((testSet S C).card : ℝ) = S.card + ∑ c ∈ C, (c.card : ℝ) := by
  classical
  have h1 : Disjoint S (C.biUnion id) := Finset.disjoint_left.2 fun x hxS hx => by
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    exact (hC c hc).disj x hxc hxS
  have h2 : (C.biUnion id).card = ∑ c ∈ C, c.card :=
    Finset.card_biUnion fun c hc d hd hcd => Finset.disjoint_left.2 fun x hxc hxd =>
      hcd ((hC c hc).eq_of_mem (hC d hd) hxc hxd)
  have h3 : testSet S C = S ∪ C.biUnion id := by
    ext x
    simp [testSet]
  rw [h3, Finset.card_union_of_disjoint h1, h2]
  push_cast
  rfl

/-- **Definition 1.1** for the graph on `W`. `T(e,t)`: every test has nonnegative surplus, and every
connected test with at least `t` vertices has surplus at least `e` times its size. -/
def CutoffMargin (G : SimpleGraph V) (W : Set V) (e : ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) → (∀ c ∈ C, IsOddComp G W S c) →
    C.card ≤ S.card ∧
    ((G.induce (testSet S C : Set V)).Connected → t ≤ (testSet S C).card →
      e * (testSet S C).card ≤ (S.card : ℝ) - C.card)

theorem CutoffMargin.tutte {e : ℝ} {t : ℕ} (h : CutoffMargin G W e t) : Tutte G W :=
  fun S C hS hC => (h S C hS hC).1

/-- Raising the cutoff and lowering the margin weakens the condition. -/
theorem CutoffMargin.mono {e e' : ℝ} {t t' : ℕ} (h : CutoffMargin G W e t) (he : e' ≤ e)
    (ht : t ≤ t') : CutoffMargin G W e' t' := fun S C hS hC =>
  ⟨(h S C hS hC).1, fun h1 h2 => (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
    ((h S C hS hC).2 h1 (ht.trans h2))⟩

/-- **Splitting a test into its connected parts** (Section 1.1). A proportional bound for connected
tests gives the same bound for all tests, since surpluses and sizes add. -/
theorem margin_of_connected {e : ℝ}
    (h : ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) →
      (∀ c ∈ C, IsOddComp G W S c) → (G.induce (testSet S C : Set V)).Connected →
      e * (testSet S C).card ≤ (S.card : ℝ) - C.card) :
    ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) →
      (∀ c ∈ C, IsOddComp G W S c) → e * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
  classical
  have key : ∀ (n : ℕ) (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) →
      (∀ c ∈ C, IsOddComp G W S c) → (testSet S C).card ≤ n →
      e * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
    intro n
    induction n with
    | zero =>
      intro S C _ hC hn
      have hF : ∀ x, x ∉ testSet S C := by
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)]
        exact Finset.notMem_empty
      have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        hF x (mem_testSet.2 (Or.inl hx))
      have hC0 : C = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
        obtain ⟨x, hx⟩ := (hC c hc).nonempty
        exact hF x (mem_testSet.2 (Or.inr ⟨c, hc, hx⟩))
      rw [Nat.le_zero.1 hn, hS0, hC0]
      simp
    | succ n ih =>
      intro S C hS hC hn
      rcases (testSet S C).eq_empty_or_nonempty with hF | ⟨a, ha⟩
      · exact ih S C hS hC (by rw [hF]; exact Nat.zero_le _)
      -- the connected part `K` of the test that contains `a`
      obtain ⟨K, hKF, haK, hKconn, hKstep⟩ := exists_part (G := G) (testSet S C) ha
      have hcF : ∀ c ∈ C, ∀ x ∈ c, x ∈ testSet S C := fun c hc x hx =>
        mem_testSet.2 (Or.inr ⟨c, hc, hx⟩)
      have hcK : ∀ c ∈ C, ∀ x ∈ c, x ∈ K → ∀ y ∈ c, y ∈ K := fun c hc x hx hxK =>
        (hC c hc).induct hx hxK fun u _ v hv huv hu => hKstep u hu v (hcF c hc v hv) huv
      let S₁ := S.filter (· ∈ K)
      let S₂ := S.filter (· ∉ K)
      let C₁ := C.filter fun c => ∃ x ∈ c, x ∈ K
      let C₂ := C.filter fun c => ¬ ∃ x ∈ c, x ∈ K
      have hC₁ : ∀ c ∈ C₁, IsOddComp G W S₁ c := by
        intro c hc
        obtain ⟨hcC, x, hx, hxK⟩ := Finset.mem_filter.1 hc
        have h' := hC c hcC
        refine ⟨h'.odd, h'.sub, fun y hy hyS => h'.disj y hy (Finset.mem_filter.1 hyS).1, h'.conn,
          fun y hy z hz hyz => (h'.closed y hy z hz hyz).imp_right fun hzS => ?_⟩
        exact Finset.mem_filter.2 ⟨hzS, hKstep y (hcK c hcC x hx hxK y hy) z
          (mem_testSet.2 (Or.inl hzS)) hyz⟩
      have hC₂ : ∀ c ∈ C₂, IsOddComp G W S₂ c := by
        intro c hc
        obtain ⟨hcC, hno⟩ := Finset.mem_filter.1 hc
        have h' := hC c hcC
        refine ⟨h'.odd, h'.sub, fun y hy hyS => h'.disj y hy (Finset.mem_filter.1 hyS).1, h'.conn,
          fun y hy z hz hyz => (h'.closed y hy z hz hyz).imp_right fun hzS => ?_⟩
        refine Finset.mem_filter.2 ⟨hzS, fun hzK => hno ⟨y, hy, ?_⟩⟩
        exact hKstep z hzK y (hcF c hcC y hy) hyz.symm
      have hK₁ : testSet S₁ C₁ = K := by
        ext x
        rw [mem_testSet]
        constructor
        · rintro (hx | ⟨c, hc, hx⟩)
          · exact (Finset.mem_filter.1 hx).2
          · obtain ⟨hcC, y, hy, hyK⟩ := Finset.mem_filter.1 hc
            exact hcK c hcC y hy hyK x hx
        · intro hx
          rcases mem_testSet.1 (hKF hx) with hxS | ⟨c, hc, hxc⟩
          · exact Or.inl (Finset.mem_filter.2 ⟨hxS, hx⟩)
          · exact Or.inr ⟨c, Finset.mem_filter.2 ⟨hc, x, hxc, hx⟩, hxc⟩
      have hS₁ : ∀ x ∈ S₁, x ∈ W := fun x hx => hS x (Finset.mem_filter.1 hx).1
      have hS₂ : ∀ x ∈ S₂, x ∈ W := fun x hx => hS x (Finset.mem_filter.1 hx).1
      have h1 := h S₁ C₁ hS₁ hC₁ (by rw [hK₁]; exact hKconn)
      have hpos : 1 ≤ (testSet S₁ C₁).card := by
        rw [hK₁]
        exact Finset.card_pos.2 ⟨a, haK⟩
      have hSc : (S₁.card : ℝ) + S₂.card = S.card := by
        have := Finset.sum_filter_add_sum_filter_not S (· ∈ K) (fun _ => (1 : ℝ))
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using this
      have hCc : (C₁.card : ℝ) + C₂.card = C.card := by
        have := Finset.sum_filter_add_sum_filter_not C (fun c => ∃ x ∈ c, x ∈ K)
          (fun _ => (1 : ℝ))
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using this
      have hsum : ((testSet S₁ C₁).card : ℝ) + (testSet S₂ C₂).card = (testSet S C).card := by
        rw [card_testSet hC₁, card_testSet hC₂, card_testSet hC,
          ← Finset.sum_filter_add_sum_filter_not C (fun c => ∃ x ∈ c, x ∈ K), ← hSc]
        ring
      have hsmall : (testSet S₂ C₂).card ≤ n := by
        have h2 : (testSet S₁ C₁).card + (testSet S₂ C₂).card = (testSet S C).card := by
          exact_mod_cast hsum
        omega
      have h2 := ih S₂ C₂ hS₂ hC₂ hsmall
      rw [← hsum, ← hSc, ← hCc]
      linarith
  exact fun S C hS hC => key _ S C hS hC le_rfl

/-- **Definition 1.1**, on the whole vertex set. `T(e,t)`: every test has nonnegative surplus, and
every connected test with at least `t` vertices has surplus at least `e` times its size. -/
def T (G : SimpleGraph V) (e : ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset V) (C : Finset (Finset V)), (∀ c ∈ C, IsOddComp G Set.univ S c) →
    C.card ≤ S.card ∧
    ((G.induce (testSet S C : Set V)).Connected → t ≤ (testSet S C).card →
      e * (testSet S C).card ≤ (S.card : ℝ) - C.card)

theorem T_iff {e : ℝ} {t : ℕ} : T G e t ↔ CutoffMargin G Set.univ e t :=
  ⟨fun h S C _ hC => h S C hC, fun h S C hC => h S C (fun _ _ => Set.mem_univ _) hC⟩

/-- `T(e,1)` is the margin used in the earlier files. -/
theorem cutoffMargin_one_iff {e : ℝ} (he : 0 ≤ e) :
    CutoffMargin G W e 1 ↔ TutteMargin G W e := by
  constructor
  · intro h S C hS hC
    rw [← card_testSet hC]
    refine margin_of_connected (fun S C hS hC hconn => (h S C hS hC).2 hconn ?_) S C hS hC
    obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
    exact Finset.card_pos.2 ⟨a, Finset.mem_coe.1 ha⟩
  · intro h S C hS hC
    refine ⟨h.tutte he S C hS hC, fun _ _ => ?_⟩
    rw [card_testSet hC]
    exact h S C hS hC

end Paper1
