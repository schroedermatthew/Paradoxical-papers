import Paper1.Labels
import Paper1.Split

/-!
# Paper 1: the finite word test, and separating neighborhoods (Sections 4.1 and 6.1)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- Inside a clopen set, a subset is clopen if membership in it is locally constant. -/
theorem isClopen_of_locally {W P : Set V} (hW : IsClopen W) (hPW : P ⊆ W)
    (h : ∀ v ∈ W, ∀ᶠ u in 𝓝 v, u ∈ P ↔ v ∈ P) : IsClopen P := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    by_cases hvW : v ∈ W
    · filter_upwards [h v hvW] with u hu
      exact fun hu' => hv (hu.1 hu')
    · filter_upwards [hW.1.isOpen_compl.mem_nhds hvW] with u hu
      exact fun hu' => hu (hPW hu')
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [h v (hPW hv)] with u hu
    exact hu.2 hv

theorem eventually_mem_iff {P : Set V} (hP : IsClopen P) (w : V) :
    ∀ᶠ u in 𝓝 w, u ∈ P ↔ w ∈ P := by
  by_cases hw : w ∈ P
  · filter_upwards [hP.2.mem_nhds hw] with u hu
    exact ⟨fun _ => hw, fun _ => hu⟩
  · filter_upwards [hP.compl.2.mem_nhds hw] with u hu
    exact ⟨fun h => absurd h hu, fun h => absurd h hw⟩

theorem Labels.continuousAt (L : Labels V σ) {l : σ} {v : V} (h : v ∈ L.dom l) :
    ContinuousAt (L.act l) v :=
  (L.cont l).continuousAt ((L.isClopen_dom l).2.mem_nhds h)

/-- Conditions near the images `L.act l v` give conditions near `v`. -/
theorem Labels.eventually_act (L : Labels V σ) (v : V) {q : σ → V → Prop}
    (h : ∀ l, v ∈ L.dom l → ∀ᶠ w in 𝓝 (L.act l v), q l w) :
    ∀ᶠ u in 𝓝 v, ∀ l, v ∈ L.dom l → q l (L.act l u) :=
  (L.finite v).eventually_all.2 fun l hl => (L.continuousAt hl).eventually (h l hl)

/-- **The finite word test** (Section 4.1). For `u` near `v`, the vertices within distance `s` of
`u` are the values at `u` of a fixed finite list of maps, each continuous at `v`. -/
theorem word_test (L : Labels V σ) {W : Set V} (hW : IsClopen W) {v : V} (hv : v ∈ W) :
    ∀ s : ℕ, ∃ Φ : Set (V → V), Φ.Finite ∧ (∀ φ ∈ Φ, ContinuousAt φ v ∧ φ v ∈ W) ∧
      ∀ᶠ u in 𝓝 v, ∀ y, y ∈ ball L.graph W {u} s ↔ ∃ φ ∈ Φ, φ u = y := by
  intro s
  induction s with
  | zero =>
    refine ⟨{id}, Set.finite_singleton _, ?_, Filter.Eventually.of_forall fun u y => ?_⟩
    · rintro φ rfl
      exact ⟨continuousAt_id, hv⟩
    · constructor
      · intro h
        have h : y = u := h
        exact ⟨id, rfl, h.symm⟩
      · rintro ⟨φ, rfl, h⟩
        exact h.symm
  | succ s ih =>
    obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := ih
    let Ψ : Set (V → V) := ⋃ φ ∈ Φ,
      (fun l => fun u => L.act l (φ u)) '' {l | φ v ∈ L.dom l ∧ L.act l (φ v) ∈ W}
    have hΨ : Ψ.Finite := hΦ.biUnion fun φ _ => Set.Finite.image _
      ((L.finite (φ v)).subset (by rintro l ⟨hl, _⟩; exact hl))
    refine ⟨Φ ∪ Ψ, hΦ.union hΨ, ?_, ?_⟩
    · rintro φ (hφ | hφ)
      · exact hΦc φ hφ
      · obtain ⟨ψ, hψ, l, ⟨hl, hlW⟩, rfl⟩ := Set.mem_iUnion₂.1 hφ
        exact ⟨ContinuousAt.comp (f := ψ) (L.continuousAt hl) (hΦc ψ hψ).1, hlW⟩
    · have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, (∀ l, φ u ∈ L.dom l ↔ φ v ∈ L.dom l) ∧
          ∀ l, φ v ∈ L.dom l → (L.act l (φ u) ∈ W ↔ L.act l (φ v) ∈ W) := by
        rw [hΦ.eventually_all]
        intro φ hφ
        exact (hΦc φ hφ).1.eventually ((L.locConst (φ v)).and
          (L.eventually_act (φ v) (q := fun l w => w ∈ W ↔ L.act l (φ v) ∈ W)
            fun l _ => eventually_mem_iff hW _))
      filter_upwards [hΦt, h1] with u hu h1u y
      constructor
      · rintro (h | ⟨hyW, z, hz, l, hl, rfl⟩)
        · obtain ⟨φ, hφ, h⟩ := (hu y).1 h
          exact ⟨φ, Or.inl hφ, h⟩
        · obtain ⟨φ, hφ, rfl⟩ := (hu z).1 hz
          have hl' := ((h1u φ hφ).1 l).1 hl
          exact ⟨fun u => L.act l (φ u), Or.inr (Set.mem_iUnion₂.2
            ⟨φ, hφ, l, ⟨hl', ((h1u φ hφ).2 l hl').1 hyW⟩, rfl⟩), rfl⟩
      · rintro ⟨φ, hφ | hφ, rfl⟩
        · exact Or.inl ((hu _).2 ⟨φ, hφ, rfl⟩)
        · obtain ⟨ψ, hψ, l, ⟨hl, hlW⟩, rfl⟩ := Set.mem_iUnion₂.1 hφ
          exact Or.inr ⟨((h1u ψ hψ).2 l hl).2 hlW, ψ u, (hu _).2 ⟨ψ, hψ, rfl⟩, l,
            ((h1u ψ hψ).1 l).2 hl, rfl⟩

/-- **Balls around closed sets are closed** (Section 4.1). Near `v` the ball about a point consists of the values
of finitely many continuous maps, and we test whether one of them lies in `A`. -/
theorem isClosed_ball (L : Labels V σ) {W A : Set V} (hW : IsClopen W) (hA : IsClosed A) (hAW : A ⊆ W)
    (s : ℕ) : IsClosed (ball L.graph W A s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  by_cases hvW : v ∈ W
  · obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW hvW s
    have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, φ u ∉ A := by
      rw [hΦ.eventually_all]
      intro φ hφ
      refine (hΦc φ hφ).1.eventually (hA.isOpen_compl.mem_nhds fun h => hv ?_)
      exact mem_ball_iff.2 ⟨φ v, h, ball_symm hvW ((hΦt.self_of_nhds _).2 ⟨φ, hφ, rfl⟩)⟩
    filter_upwards [h1, hΦt] with u h2 hu h
    obtain ⟨p, hp, hup⟩ := mem_ball_iff.1 h
    obtain ⟨φ, hφ, rfl⟩ := (hu p).1 (ball_symm (hAW hp) hup)
    exact h2 φ hφ hp
  · filter_upwards [hW.1.isOpen_compl.mem_nhds hvW] with u hu h
    exact hu (ball_subset hAW s h)

/-- **Balls around clopen sets are clopen** (Section 4.1), by the same test. -/
theorem isClopen_ball (L : Labels V σ) {W A : Set V} (hW : IsClopen W) (hA : IsClopen A) (hAW : A ⊆ W)
    (s : ℕ) : IsClopen (ball L.graph W A s) := by
  refine isClopen_of_locally hW (ball_subset hAW s) fun v hv => ?_
  obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW hv s
  have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, φ u ∈ A ↔ φ v ∈ A := by
    rw [hΦ.eventually_all]
    exact fun φ hφ => (hΦc φ hφ).1.eventually (eventually_mem_iff hA _)
  have h2 : ∀ u ∈ W, (∀ y, y ∈ ball L.graph W {u} s ↔ ∃ φ ∈ Φ, φ u = y) →
      (u ∈ ball L.graph W A s ↔ ∃ φ ∈ Φ, φ u ∈ A) := by
    intro u huW hu
    rw [mem_ball_iff]
    constructor
    · rintro ⟨p, hp, hup⟩
      obtain ⟨φ, hφ, rfl⟩ := (hu p).1 (ball_symm (hAW hp) hup)
      exact ⟨φ, hφ, hp⟩
    · rintro ⟨φ, hφ, h⟩
      exact ⟨φ u, h, ball_symm huW ((hu _).2 ⟨φ, hφ, rfl⟩)⟩
  filter_upwards [h1, hΦt, hW.2.mem_nhds hv] with u h3 hu huW
  rw [h2 u huW hu, h2 v hv hΦt.self_of_nhds]
  exact exists_congr fun φ => and_congr_right (h3 φ)

/-- A cover of a clopen set by neighborhoods is refined by a countable clopen partition. The cells
are the level sets of `f`, and the cell with number `n` lies in the neighborhood of `x n`. -/
theorem exists_cells [SecondCountableTopology V] [Nonempty V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) (O : V → Set V) (hO : ∀ v ∈ W, O v ∈ 𝓝 v) :
    ∃ (f : V → ℕ) (x : ℕ → V), (∀ v ∈ W, ∀ᶠ u in 𝓝 v, f u = f v) ∧
      ∀ v ∈ W, x (f v) ∈ W ∧ v ∈ O (x (f v)) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ => Classical.arbitrary V, fun v hv => hv.elim, fun v hv => hv.elim⟩
  have h1 : ∀ v : W, ∃ C, IsClopen C ∧ (v : V) ∈ C ∧ C ⊆ O v := by
    intro v
    obtain ⟨T, hTsub, hTo, hvT⟩ := mem_nhds_iff.1 (hO v v.2)
    obtain ⟨C, hC, hvC, hCT⟩ := hbase v T hTo hvT
    exact ⟨C, hC, hvC, hCT.trans hTsub⟩
  choose C hC hvC hCO using h1
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable C fun v => (hC v).2
  have hcov : ∀ v ∈ W, ∃ i ∈ T, v ∈ C i := by
    intro v hv
    have h : v ∈ ⋃ i, C i := Set.mem_iUnion.2 ⟨⟨v, hv⟩, hvC _⟩
    rw [← hTu] at h
    obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, hi, hvi⟩
  have hTne : T.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨i, hi, _⟩ := hcov v hv
    exact ⟨i, hi⟩
  obtain ⟨g, hg⟩ := hT.exists_eq_range hTne
  have hex : ∀ v ∈ W, ∃ n, v ∈ C (g n) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := hcov v hv
    rw [hg] at hi
    obtain ⟨n, rfl⟩ := hi
    exact ⟨n, hvi⟩
  let f : V → ℕ := fun v => if h : ∃ n, v ∈ C (g n) then Nat.find h else 0
  have hf : ∀ v (h : ∃ n, v ∈ C (g n)), f v = Nat.find h := fun v h => dif_pos h
  refine ⟨f, fun n => g n, ?_, ?_⟩
  · intro v hv
    have hv' := hex v hv
    have h2 : ∀ᶠ u in 𝓝 v, u ∈ C (g (Nat.find hv')) ∧
        ∀ k ∈ Finset.range (Nat.find hv'), u ∉ C (g k) := by
      refine Filter.Eventually.and ((hC _).2.mem_nhds (Nat.find_spec hv')) ?_
      rw [Filter.eventually_all_finset]
      intro k hk
      exact (hC _).compl.2.mem_nhds (Nat.find_min hv' (Finset.mem_range.1 hk))
    filter_upwards [h2] with u hu
    have hu' : ∃ n, u ∈ C (g n) := ⟨_, hu.1⟩
    rw [hf v hv', hf u hu']
    exact (Nat.find_eq_iff hu').2 ⟨hu.1, fun k hk => hu.2 k (Finset.mem_range.2 hk)⟩
  · intro v hv
    have hv' := hex v hv
    refine ⟨(g (f v)).2, hCO _ ?_⟩
    rw [hf v hv']
    exact Nat.find_spec hv'

/-- **The proof of Lemma 6.1.** The sets `P i` of the lemma are the level sets of `f` in the clopen
set `Y`. -/
theorem exists_separated (L : Labels V σ) [SecondCountableTopology V] [Nonempty V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W K : Set V} (hW : IsClopen W) (hK : IsClosed K) (hKW : K ⊆ W) {s : ℕ}
    (hsep : ∀ x ∈ K, ∀ y ∈ K, y ∈ ball L.graph W {x} s → y = x) (O : V → Set V)
    (hO : ∀ x ∈ K, O x ∈ 𝓝 x) :
    ∃ (Y : Set V) (f : V → ℕ) (x : ℕ → V), IsClopen Y ∧ K ⊆ Y ∧ Y ⊆ W ∧
      (∀ v ∈ W, ∀ᶠ u in 𝓝 v, f u = f v) ∧
      (∀ v ∈ Y, ∀ y ∈ Y, y ∈ ball L.graph W {v} s → f y = f v) ∧
      ∀ v ∈ Y, x (f v) ∈ K ∧ v ∈ O (x (f v)) := by
  classical
  -- the first partition
  obtain ⟨f, x, hf, hfx⟩ := exists_cells hbase hW (fun v => if v ∈ K then O v else Kᶜ) (by
    intro v _
    by_cases hv : v ∈ K
    · simp only [if_pos hv]
      exact hO v hv
    · simp only [if_neg hv]
      exact hK.isOpen_compl.mem_nhds hv)
  -- a cell that meets `K` lies in the neighborhood of a point of `K`
  have hcell : ∀ v ∈ W, ∀ y ∈ K, f y = f v → x (f v) ∈ K ∧ v ∈ O (x (f v)) := by
    intro v hv y hy hyv
    have hxK : x (f v) ∈ K := by
      by_contra hx
      have h := (hfx y (hKW hy)).2
      rw [hyv] at h
      simp only [if_neg hx] at h
      exact h hy
    have h := (hfx v hv).2
    simp only [if_pos hxK] at h
    exact ⟨hxK, h⟩
  -- first protect `K`: the points within `s` steps of a point of `K` in another cell
  let E : Set V := {v | ∃ y ∈ K, y ∈ ball L.graph W {v} s ∧ f y ≠ f v}
  have hE : ∀ v ∈ W, v ∉ E → ∀ᶠ u in 𝓝 v, u ∉ E := by
    intro v hv hvE
    obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW hv s
    have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, φ u ∈ K → f (φ u) = f v := by
      rw [hΦ.eventually_all]
      intro φ hφ
      obtain ⟨hc, hφW⟩ := hΦc φ hφ
      by_cases hφK : φ v ∈ K
      · have h2 : f (φ v) = f v := by
          by_contra hne
          exact hvE ⟨φ v, hφK, (hΦt.self_of_nhds _).2 ⟨φ, hφ, rfl⟩, hne⟩
        filter_upwards [hc.eventually (hf (φ v) hφW)] with u hu _
        exact hu.trans h2
      · filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hφK)] with u hu h
        exact absurd h hu
    filter_upwards [h1, hΦt, hf v hv] with u h1u hu hfu
    rintro ⟨y, hyK, hy, hne⟩
    obtain ⟨φ, hφ, rfl⟩ := (hu y).1 hy
    exact hne ((h1u φ hφ hyK).trans hfu.symm)
  -- the second partition gives a clopen neighborhood `P` of `K` that misses `E`
  obtain ⟨g, z, hg, hgz⟩ := exists_cells hbase hW
    (fun v => if v ∈ K then {u | u ∉ E ∧ f u = f v} else Kᶜ) (by
      intro v hv
      by_cases hvK : v ∈ K
      · simp only [if_pos hvK]
        have hvE : v ∉ E := by
          rintro ⟨y, hyK, hy, hne⟩
          exact hne (by rw [hsep v hvK y hyK hy])
        filter_upwards [hE v hv hvE, hf v hv] with u h1 h2
        exact ⟨h1, h2⟩
      · simp only [if_neg hvK]
        exact hK.isOpen_compl.mem_nhds hvK)
  let P : Set V := {v | v ∈ W ∧ ∃ y ∈ K, g y = g v}
  have hPc : ∀ v ∈ W, ∀ᶠ u in 𝓝 v, u ∈ P ↔ v ∈ P := by
    intro v hv
    filter_upwards [hW.2.mem_nhds hv, hg v hv] with u huW hu
    constructor
    · rintro ⟨_, y, hy, h⟩
      exact ⟨hv, y, hy, h.trans hu⟩
    · rintro ⟨_, y, hy, h⟩
      exact ⟨huW, y, hy, h.trans hu.symm⟩
  have hKP : K ⊆ P := fun y hy => ⟨hKW hy, y, hy, rfl⟩
  have hPE : ∀ v ∈ P, v ∉ E ∧ ∃ y ∈ K, f y = f v := by
    rintro v ⟨hv, y, hyK, hyv⟩
    have hzK : z (g v) ∈ K := by
      by_contra hz
      have h := (hgz y (hKW hyK)).2
      rw [hyv] at h
      simp only [if_neg hz] at h
      exact h hyK
    have h := (hgz v hv).2
    simp only [if_pos hzK] at h
    exact ⟨h.1, z (g v), hzK, h.2.symm⟩
  -- now separate the cells inside `P`
  refine ⟨{v | v ∈ P ∧ ∀ y ∈ P, y ∈ ball L.graph W {v} s → f y = f v}, f, x, ?_, ?_,
    fun v hv => hv.1.1, hf, ?_, ?_⟩
  · refine isClopen_of_locally hW (fun v hv => hv.1.1) fun v hv => ?_
    obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW hv s
    have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, (φ u ∈ P ↔ φ v ∈ P) ∧ f (φ u) = f (φ v) := by
      rw [hΦ.eventually_all]
      intro φ hφ
      obtain ⟨hc, hφW⟩ := hΦc φ hφ
      exact hc.eventually ((hPc (φ v) hφW).and (hf (φ v) hφW))
    have hv0 := hΦt.self_of_nhds
    filter_upwards [h1, hΦt, hf v hv, hPc v hv] with u h1u hu hfu hPu
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨hPu.1 h2, fun y hy hyb => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := (hv0 y).1 hyb
      have h4 := h3 (φ u) ((h1u φ hφ).1.2 hy) ((hu _).2 ⟨φ, hφ, rfl⟩)
      rw [← (h1u φ hφ).2, h4, hfu]
    · rintro ⟨h2, h3⟩
      refine ⟨hPu.2 h2, fun y hy hyb => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := (hu y).1 hyb
      have h4 := h3 (φ v) ((h1u φ hφ).1.1 hy) ((hv0 _).2 ⟨φ, hφ, rfl⟩)
      rw [(h1u φ hφ).2, h4, hfu]
  · intro v hvK
    refine ⟨hKP hvK, fun y hy hyb => ?_⟩
    by_contra hne
    exact (hPE y hy).1 ⟨v, hvK, ball_symm (hKW hvK) hyb, fun h => hne h.symm⟩
  · exact fun v hv y hy => hv.2 y hy.1
  · intro v hv
    obtain ⟨_, y, hyK, hyv⟩ := hPE v hv.1
    exact hcell v hv.1.1 y hyK hyv

/-- **The union of the removals is clopen** (Sections 6.2 and 6.3). It is open as a union of open sets, and locally it
is a finite union of closed sets, because the sets `B i` that contain them are locally finite. -/
theorem isClopen_iUnion_of_locallyFinite {κ : Type*} {W : Set V} (hW : IsClopen W) {B Z : κ → Set V}
    (hfin : ∀ v ∈ W, ∃ U ∈ 𝓝 v, {i | (B i ∩ U).Nonempty}.Finite) (hZ : ∀ i, IsClopen (Z i))
    (hZB : ∀ i, Z i ⊆ B i) (hZW : ∀ i, Z i ⊆ W) : IsClopen (⋃ i, Z i) := by
  refine ⟨?_, isOpen_iUnion fun i => (hZ i).2⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  by_cases hvW : v ∈ W
  · obtain ⟨U, hU, hUfin⟩ := hfin v hvW
    have h1 : IsClosed (⋃ i ∈ {i | (B i ∩ U).Nonempty}, Z i) :=
      hUfin.isClosed_biUnion fun i _ => (hZ i).1
    have h2 : (⋃ i ∈ {i | (B i ∩ U).Nonempty}, Z i)ᶜ ∈ 𝓝 v := by
      refine h1.isOpen_compl.mem_nhds fun h => hv ?_
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.1 h
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    filter_upwards [hU, h2] with u huU hu2 hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
    exact hu2 (Set.mem_iUnion₂.2 ⟨i, ⟨u, hZB i hi, huU⟩, hi⟩)
  · filter_upwards [hW.compl.2.mem_nhds hvW] with u hu h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact hu (hZW i hi)

/-- **Lemma 6.1**, as stated in the paper. The distance in `H = G ↾ W` between two points is greater
than `s` when neither lies in the ball of radius `s` about the other. -/
theorem lemma61 (L : Labels V σ) [SecondCountableTopology V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W K : Set V} (hW : IsClopen W) (hK : IsClosed K) (hKW : K ⊆ W) {s : ℕ}
    (hsep : ∀ x ∈ K, ∀ y ∈ K, y ∈ ball L.graph W {x} s → y = x) (O : V → Set V)
    (hO : ∀ x ∈ K, O x ∈ 𝓝 x) :
    ∃ P : ℕ → Set V, (∀ i, IsClopen (P i)) ∧ K ⊆ ⋃ i, P i ∧
      (∀ i, P i = ∅ ∨ ∃ x ∈ K, P i ⊆ O x) ∧
      (∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, b ∉ ball L.graph W {a} s) ∧
      ∀ M : ℕ, ∀ v ∈ W, ∃ U ∈ 𝓝 v, {i | (ball L.graph W (P i) M ∩ U).Nonempty}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ => ∅, fun _ => isClopen_empty, Set.empty_subset _, fun _ => Or.inl rfl,
      fun _ _ _ a ha => ha.elim, fun M v _ => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
    refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨w, hw, _⟩
    obtain ⟨p, hp, _⟩ := mem_ball_iff.1 hw
    exact hp.elim
  haveI : Nonempty V := ⟨x₀⟩
  obtain ⟨Y, f, x, hY, hKY, hYW, hf, hYsep, hYx⟩ :=
    exists_separated L hbase hW hK hKW hsep O hO
  refine ⟨fun i => {v | v ∈ Y ∧ f v = i}, fun i => ?_, fun v hv =>
    Set.mem_iUnion.2 ⟨f v, hKY hv, rfl⟩, fun i => ?_, ?_, fun M v hv => ?_⟩
  · refine isClopen_of_locally hW (fun v hv => hYW hv.1) fun v hv => ?_
    filter_upwards [eventually_mem_iff hY v, hf v hv] with u hu hfu
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hu.1 h1, hfu ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hu.2 h1, hfu.trans h2⟩
  · rcases Set.eq_empty_or_nonempty {v | v ∈ Y ∧ f v = i} with h | ⟨v, hv, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨x (f v), (hYx v hv).1, ?_⟩
      rintro u ⟨hu, huv⟩
      exact huv ▸ (hYx u hu).2
  · rintro i j hij a ⟨ha, rfl⟩ b ⟨hb, rfl⟩ h
    exact hij (hYsep a ha b hb h).symm
  · obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW hv M
    have h1 : ∀ᶠ u in 𝓝 v, ∀ φ ∈ Φ, f (φ u) = f (φ v) := by
      rw [hΦ.eventually_all]
      exact fun φ hφ => (hΦc φ hφ).1.eventually (hf (φ v) (hΦc φ hφ).2)
    refine ⟨_, hΦt.and h1, (hΦ.image fun φ => f (φ v)).subset ?_⟩
    rintro i ⟨w, hw, hw1, hw2⟩
    obtain ⟨p, ⟨hpY, rfl⟩, hwp⟩ := mem_ball_iff.1 hw
    obtain ⟨φ, hφ, h⟩ := (hw1 p).1 (ball_symm (hYW hpY) hwp)
    exact ⟨φ, hφ, by rw [← h]; exact (hw2 φ hφ).symm⟩

end Paper1
