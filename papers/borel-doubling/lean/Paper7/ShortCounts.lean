import Paper7.ShortCountsWords

/-! # Paper 7, §§15.3–15.4. Counts supplied by a short injection

The intermediate mass may exceed one. At the final round its
stationary part can occupy only the capacity not already used by
arrivals. Telescoping through all three rounds gives the omitted
indicator as the divergence of the signed net current.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame

open Short
open scoped Fine

theorem short_counts {n r : ℕ} [NeZero n] (hr : r ≤ 3) {f : X n → X n}
    (h : Within n r f) : Nonempty (ShortData f (r ≤ 2)) := by
  obtain ⟨s⟩ := Fine.choose_words (fun g => (continuous_const_smul g).measurable) f h.1 h.2.2.2
  let a := fun t : Fine.Word n r => (Short.pad t.val).1
  let b := fun t : Fine.Word n r => (Short.pad t.val).2.1
  let c := fun t : Fine.Word n r => (Short.pad t.val).2.2
  let u := s.routes.src
  let v := push a u
  let w := push b v
  let z := push c w
  have nu : ∀ t x, 0 ≤ u t x := fun t x => (s.routes.bit t x).1
  have nv : ∀ t x, 0 ≤ v t x := fun t _ => nu t _
  have nw : ∀ t x, 0 ≤ w t x := fun t _ => nv t _
  have mu : ∀ t, Measurable (u t) := s.routes.borel
  have mv : ∀ t, Measurable (v t) := mpush a mu
  have mw : ∀ t, Measurable (w t) := mpush b mv
  have start_mass (x) : mass u x = 1 := s.one_start x
  have end_mass (x) : mass z x = if x ∈ range f then 1 else 0 := terminal s hr h.2.1 x
  have end_le (x) : mass z x ≤ 1 := by rw [end_mass]; split <;> omega
  have ca (x) : sends (count a u) x + Short.wait a u x = mass u x ∧
      receives (count a u) x + Short.wait a u x = mass v x := conservation a u x
  have cb (x) : sends (count b v) x + Short.wait b v x = mass v x ∧
      receives (count b v) x + Short.wait b v x = mass w x := conservation b v x
  have cc (x) : sends (count c w) x + Short.wait c w x = mass w x ∧
      receives (count c w) x + Short.wait c w x = mass z x := conservation c w x
  refine ⟨⟨count a u,count b v,count c w,
    measurable_count a u mu,measurable_count b v mv,measurable_count c w mw,
    fun i x => ⟨nonneg_count a u nu i x,nonneg_count b v nv i x,nonneg_count c w nw i x⟩,
    fun hs => skip_count b v (fun t => pad_mid _ (t.property.trans hs)),?_,?_,?_,?_⟩⟩
  · intro x
    change sends (count a u) x ≤ 1
    have := nonneg_wait a u nu x
    have := (ca x).1
    have := start_mass x
    omega
  · intro x
    change receives (count c w) x ≤ 1
    have := nonneg_wait c w nw x
    have := (cc x).2
    have := end_le x
    omega
  · intro x
    change receives (count b v) x ≤ sends (count c w) x + (1 - receives (count c w) x)
    have := nonneg_wait b v nv x
    have := (cb x).2
    have := cc x
    have := end_le x
    omega
  · intro x
    rw [div_eq]
    have := start_mass x
    have := end_mass x
    have := ca x
    have := cb x
    have := cc x
    split <;> split_ifs at * <;> omega

end Paper7.TreeGame
