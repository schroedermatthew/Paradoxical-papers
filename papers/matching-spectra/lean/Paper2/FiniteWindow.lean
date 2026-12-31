import Paper2.RootedMarks

/-! Every neighborhood of a marked tree contains a cylinder given by a
single bound on the word lengths and the mark indices. -/
namespace Paper2.Rooted.Rules
open Filter Topology

variable {C S : Type} {d : ℕ} [TopologicalSpace S] {D : Rules C S d}

theorem window {U : Set D.Full} (hu : IsOpen U) {z : D.Full} (hz : z ∈ U) :
    ∃ n : ℕ, ∀ y : D.Full,
      (∀ w : List C, w.length ≤ n → y.val.1.val w = z.val.1.val w) →
      (∀ w : List C, w.length ≤ n → ∀ j ≤ n, y.val.2 w j = z.val.2 w j) → y ∈ U := by
  by_contra! h
  choose y hs hl ho using h
  have lim : Tendsto y atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    rw [Prod.tendsto_iff]
    constructor
    · apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro w
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop w.length] with n hn
      exact (hs n w hn).symm
    · apply tendsto_pi_nhds.mpr
      intro w
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop w.length,eventually_ge_atTop j] with n hn hj
      exact (hl n w hn j hj).symm
  obtain ⟨n,hn⟩ := (lim.eventually (hu.mem_nhds hz)).exists
  exact ho n hn

end Paper2.Rooted.Rules
