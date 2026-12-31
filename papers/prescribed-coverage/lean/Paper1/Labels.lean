import Paper1.Margin
import Mathlib.Topology.Separation.Hausdorff

/-!
# Paper 1: signed labels, condition (LS), and projecting walks (Sections 1.3 and 4.1)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- Signed labels satisfying (LS). `dom s` is the set where `s` is present, `act s` is its map, and
`inv s` is the same label with the opposite sign. -/
structure Labels (V σ : Type*) [TopologicalSpace V] where
  inv : σ → σ
  inv_inv : ∀ s, inv (inv s) = s
  dom : σ → Set V
  act : σ → V → V
  act_mem : ∀ s, ∀ x ∈ dom s, act s x ∈ dom (inv s)
  act_inv : ∀ s, ∀ x ∈ dom s, act (inv s) (act s x) = x
  cont : ∀ s, ContinuousOn (act s) (dom s)
  ne : ∀ s, ∀ x ∈ dom s, act s x ≠ x
  finite : ∀ x, {s | x ∈ dom s}.Finite
  locConst : ∀ x, ∀ᶠ u in 𝓝 x, ∀ s, u ∈ dom s ↔ x ∈ dom s

namespace Labels

variable (L : Labels V σ)

/-- The graph whose edges are realized by labels. -/
def graph : SimpleGraph V where
  Adj x y := ∃ s, x ∈ L.dom s ∧ L.act s x = y
  symm := ⟨by
    rintro x y ⟨s, hx, rfl⟩
    exact ⟨L.inv s, L.act_mem s x hx, L.act_inv s x hx⟩⟩
  loopless := ⟨by
    rintro x ⟨s, hx, h⟩
    exact L.ne s x hx h⟩

theorem isClopen_dom (s : σ) : IsClopen (L.dom s) := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [L.locConst x] with u hu
    exact fun h => hx ((hu s).1 h)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [L.locConst x] with u hu
    exact (hu s).2 hx

theorem isClopen_preimage (s : σ) {P : Set V} (hP : IsClopen P) :
    IsClopen (L.dom s ∩ L.act s ⁻¹' P) :=
  ⟨(L.cont s).preimage_isClosed_of_isClosed (L.isClopen_dom s).1 hP.1,
    (L.cont s).isOpen_inter_preimage (L.isClopen_dom s).2 hP.2⟩

theorem isClopen_image (s : σ) {P : Set V} (hP : IsClopen P) (hPs : P ⊆ L.dom s) :
    IsClopen (L.act s '' P) := by
  have h : L.act s '' P = L.dom (L.inv s) ∩ L.act (L.inv s) ⁻¹' P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨L.act_mem s x (hPs hx), ?_⟩
      change L.act (L.inv s) (L.act s x) ∈ P
      rw [L.act_inv s x (hPs hx)]
      exact hx
    · rintro ⟨hy, hyP⟩
      refine ⟨L.act (L.inv s) y, hyP, ?_⟩
      have := L.act_inv (L.inv s) y hy
      rwa [L.inv_inv] at this
  rw [h]
  exact L.isClopen_preimage (L.inv s) hP

theorem locFinite (W : Set V) (a : V) : {b | b ∈ W ∧ L.graph.Adj a b}.Finite :=
  ((L.finite a).image (fun s => L.act s a)).subset (by
    rintro b ⟨_, s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩)

/-- Choose one signed label for each edge, with inverse labels in the two directions. -/
theorem exists_lab [Nonempty σ] : ∃ lab : V → V → σ, ∀ a b, L.graph.Adj a b →
    a ∈ L.dom (lab a b) ∧ L.act (lab a b) a = b ∧ lab b a = L.inv (lab a b) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO (WellOrderingRel (α := V))
  let s₀ : V → V → σ := fun a b =>
    if h : L.graph.Adj a b then h.choose else Classical.arbitrary σ
  have hs₀ : ∀ a b, L.graph.Adj a b → a ∈ L.dom (s₀ a b) ∧ L.act (s₀ a b) a = b := by
    intro a b h
    simp only [s₀, dif_pos h]
    exact h.choose_spec
  refine ⟨fun a b => if a < b then s₀ a b else L.inv (s₀ b a), ?_⟩
  intro a b h
  rcases lt_or_gt_of_ne h.ne with hab | hab
  · have h1 := hs₀ a b h
    simp only [if_pos hab, if_neg (not_lt.2 hab.le)]
    exact ⟨h1.1, h1.2, trivial⟩
  · have h1 := hs₀ b a h.symm
    simp only [if_pos hab, if_neg (not_lt.2 hab.le), L.inv_inv]
    refine ⟨?_, ?_, trivial⟩
    · have := L.act_mem _ _ h1.1
      rwa [h1.2] at this
    · have := L.act_inv _ _ h1.1
      rwa [h1.2] at this

/-- **Section 4.1.** One label `lab a b` is fixed for each edge, as in `exists_lab`. Around a finite set `Q` there
are nested clopen neighborhoods on which walks of length up to `J` project to the walks from `Q`. Two walks that
end together at the center may end apart nearby: the points `lam a b z` are only required to lie over `b`. -/
theorem exists_lift [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {lab : V → V → σ} (hlab : ∀ a b, L.graph.Adj a b →
      a ∈ L.dom (lab a b) ∧ L.act (lab a b) a = b ∧ lab b a = L.inv (lab a b))
    {W : Set V} (hW : IsClopen W) {Q : Finset V} (hQW : ∀ q ∈ Q, q ∈ W) (J : ℕ) :
    ∃ N : ℕ → V → Set V,
      Lift L.graph W N (fun a b z => L.act (lab a b) z) ∧ (∀ j y, IsClopen (N j y)) ∧
      (∀ y, ∀ z ∈ N 0 y, ∀ s, z ∈ L.dom s ↔ y ∈ L.dom s) ∧
      (∀ j s, j + s ≤ J → ∀ y ∈ ball L.graph W (Q : Set V) s, y ∈ N j y) ∧
      ∀ y, ∀ z ∈ N 0 y, ∀ s, y ∈ L.dom s → (L.act s z ∈ W ↔ L.act s y ∈ W) := by
  classical
  have hfin := ball_finite (G := L.graph) (fun a _ => L.locFinite W a) Q.finite_toSet
    (fun q hq => hQW q (Finset.mem_coe.1 hq))
  -- pairwise disjoint neighborhoods of the finitely many vertices within distance `J`
  obtain ⟨U, hU, hUdisj⟩ := (hfin J).1.t2_separation
  have hO : ∀ y, ∃ O, IsClopen O ∧ (y ∈ W → y ∈ O) ∧ O ⊆ W ∧ O ⊆ U y ∧
      (∀ u ∈ O, ∀ s, u ∈ L.dom s ↔ y ∈ L.dom s) ∧
      ∀ u ∈ O, ∀ s, y ∈ L.dom s → (L.act s u ∈ W ↔ L.act s y ∈ W) := by
    intro y
    by_cases hy : y ∈ W
    swap
    · exact ⟨∅, isClopen_empty, fun h => absurd h hy, Set.empty_subset _, Set.empty_subset _,
        fun u hu => hu.elim, fun u hu => hu.elim⟩
    have h1 : ∀ᶠ u in 𝓝 y, ∀ s ∈ {s | y ∈ L.dom s}, (L.act s u ∈ W ↔ L.act s y ∈ W) := by
      rw [(L.finite y).eventually_all]
      intro s hs
      by_cases hsy : L.act s y ∈ W
      · have h2 := (L.isClopen_preimage s hW).2.mem_nhds (show y ∈ _ from ⟨hs, hsy⟩)
        filter_upwards [h2] with u hu
        exact ⟨fun _ => hsy, fun _ => hu.2⟩
      · have h2 := (L.isClopen_preimage s hW.compl).2.mem_nhds (show y ∈ _ from ⟨hs, hsy⟩)
        filter_upwards [h2] with u hu
        exact ⟨fun h => absurd h hu.2, fun h => absurd h hsy⟩
    have h3 : {u | (u ∈ W ∧ u ∈ U y) ∧ (∀ s, u ∈ L.dom s ↔ y ∈ L.dom s) ∧
        ∀ s ∈ {s | y ∈ L.dom s}, (L.act s u ∈ W ↔ L.act s y ∈ W)} ∈ 𝓝 y := by
      filter_upwards [hW.2.mem_nhds hy, (hU y).2.mem_nhds (hU y).1, L.locConst y, h1]
        with u a b c d
      exact ⟨⟨a, b⟩, c, d⟩
    obtain ⟨T, hTsub, hTopen, hyT⟩ := mem_nhds_iff.1 h3
    obtain ⟨O, hO1, hO2, hO3⟩ := hbase y T hTopen hyT
    exact ⟨O, hO1, fun _ => hO2, fun u hu => (hTsub (hO3 hu)).1.1,
      fun u hu => (hTsub (hO3 hu)).1.2, fun u hu => (hTsub (hO3 hu)).2.1,
      fun u hu => (hTsub (hO3 hu)).2.2⟩
  choose O hOc hOmem hOW hOU hOlab hOact using hO
  let N₀ : V → Set V := fun y => if y ∈ ball L.graph W (Q : Set V) J then O y else ∅
  have hN₀ : ∀ y u, u ∈ N₀ y → y ∈ ball L.graph W (Q : Set V) J ∧ u ∈ O y := by
    intro y u hu
    by_cases h : y ∈ ball L.graph W (Q : Set V) J
    · simp only [N₀, if_pos h] at hu
      exact ⟨h, hu⟩
    · simp only [N₀, if_neg h] at hu
      exact hu.elim
  let N : ℕ → V → Set V := fun j => Nat.rec N₀ (fun _ M y =>
    {u | u ∈ M y ∧ ∀ s, y ∈ L.dom s → L.act s y ∈ W → L.act s u ∈ M (L.act s y)}) j
  have hNs : ∀ j y u, u ∈ N (j + 1) y ↔ u ∈ N j y ∧
      ∀ s, y ∈ L.dom s → L.act s y ∈ W → L.act s u ∈ N j (L.act s y) := fun _ _ _ => Iff.rfl
  have hanti : ∀ j a, N (j + 1) a ⊆ N j a := fun j a u hu => ((hNs j a u).1 hu).1
  have hN0 : ∀ j a, N j a ⊆ N₀ a := by
    intro j a
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih => exact (hanti j a).trans ih
  have hNO : ∀ j a u, u ∈ N j a → u ∈ O a := fun j a u hu => (hN₀ a u (hN0 j a hu)).2
  have hNc : ∀ j y, IsClopen (N j y) := by
    intro j
    induction j with
    | zero =>
      intro y
      change IsClopen (N₀ y)
      by_cases h : y ∈ ball L.graph W (Q : Set V) J
      · simp only [N₀, if_pos h]; exact hOc y
      · simp only [N₀, if_neg h]; exact isClopen_empty
    | succ j ih =>
      intro y
      have h : N (j + 1) y = N j y ∩ ⋂ s ∈ {s | y ∈ L.dom s ∧ L.act s y ∈ W},
          (L.dom s ∩ L.act s ⁻¹' N j (L.act s y)) := by
        ext u
        rw [hNs]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun s hs => ⟨(hOlab y u (hNO j y u h1) s).2 hs.1, h2 s hs.1 hs.2⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun s hs hs' => (h2 s ⟨hs, hs'⟩).2⟩
      rw [h]
      have hS : {s | y ∈ L.dom s ∧ L.act s y ∈ W}.Finite := (L.finite y).subset fun s hs => hs.1
      exact (ih y).inter (hS.isClopen_biInter fun s _ => L.isClopen_preimage s (ih _))
  refine ⟨N, ?_, hNc, fun y z hz => hOlab y z (hNO 0 y z hz), ?_,
    fun y z hz => hOact y z (hNO 0 y z hz)⟩
  · refine ⟨fun j a u hu => hOW a (hNO j a u hu), hanti, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b z ha hb
      obtain ⟨ha1, ha2⟩ := hN₀ a z ha
      obtain ⟨hb1, hb2⟩ := hN₀ b z hb
      by_contra hab
      exact Set.disjoint_left.1 (hUdisj ha1 hb1 hab) (hOU a ha2) (hOU b hb2)
    · intro j a b z _ hb hab hz
      obtain ⟨h1, h2, _⟩ := hlab a b hab
      have h := ((hNs j a z).1 hz).2 (lab a b) h1 (by rw [h2]; exact hb)
      rwa [h2] at h
    · intro a b z _ _ hab hz
      exact ⟨lab a b, (hOlab a z (hNO 1 a z hz) _).2 (hlab a b hab).1, rfl⟩
    · intro a b z _ _ hab hz
      obtain ⟨h1, _, h3⟩ := hlab a b hab
      change L.act (lab b a) (L.act (lab a b) z) = z
      rw [h3]
      exact L.act_inv _ _ ((hOlab a z (hNO 1 a z hz) _).2 h1)
    · rintro j a z z' _ hz hz' ⟨s, hs, rfl⟩
      have hza := hNO (j + 1) a z hz
      have hsa : a ∈ L.dom s := (hOlab a z hza s).1 hs
      have hsW : L.act s a ∈ W := (hOact a z hza s hsa).1 hz'
      exact ⟨L.act s a, hsW, ⟨s, hsa, rfl⟩, ((hNs j a z).1 hz).2 s hsa hsW⟩
    · intro a b P _ _ hab hP hPN
      exact L.isClopen_image (lab a b) hP fun z hz =>
        (hOlab a z (hNO 1 a z (hPN hz)) _).2 (hlab a b hab).1
  · intro j
    induction j with
    | zero =>
      intro s hs y hy
      have hy' := ball_mono (G := L.graph) (W := W) (P := (Q : Set V)) (show s ≤ J by omega) hy
      change y ∈ N₀ y
      simp only [N₀, if_pos hy']
      exact hOmem y ((hfin J).2 hy')
    | succ j ih =>
      intro s hs y hy
      refine (hNs j y y).2 ⟨ih s (by omega) y hy, fun t ht htW => ?_⟩
      exact ih (s + 1) (by omega) _ (ball_succ_of_adj hy htW ⟨t, ht, rfl⟩)

end Labels

end Paper1
