import Mathlib.Topology.Sequences
import Paper11.MarkedMeasure

/-!
# Paper 11: clopen sets of marked trees (Section 6.6)

A clopen set of marked trees sees only finitely many marks and tests them only against finitely many integers. We use this in two forms. If all marks at
the root are large, a tree belongs to the set if and only if the tree with infinite marks does (`exists_far`). And near a given unmarked tree the marks in a
ball around the root decide (`exists_near`).
-/

namespace Paper11

open Set Function Filter Paper3 Topology
open scoped OnePoint

/-- A compact set of marks without the point at infinity is bounded. -/
theorem Mk.exists_bound {C : Set Mk} (hC : IsCompact C) (h : ∞ ∉ C) : ∃ b : ℤ, ∀ n : ℤ, (n : Mk) ∈ C → |n| ≤ b := by
  have h1 : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have h2 : ({n : ℤ | (n : Mk) ∈ C}).Finite := by
    have h3 := isCompact_iff_finite.1 ((OnePoint.isOpen_iff_of_mem (show ∞ ∈ Cᶜ from h)).1 h1).2
    refine h3.subset fun n hn => ?_
    simpa using hn
  obtain ⟨b, hb⟩ := (h2.image fun n => |n|).bddAbove
  exact ⟨b, fun n hn => hb (mem_image_of_mem _ hn)⟩

namespace Kind

variable {d : ℕ} {K : Kind d}

/-- **Large marks are seen as infinite.** -/
theorem exists_far {U : Set K.H} (hU : IsClopen U) :
    ∃ b : ℤ, ∀ p : K.H, (∀ s ∈ slots (forget p) RWord.nil, ∀ n : ℤ, mark p RWord.nil s = n → b < |n|) → (p ∈ U ↔ inf (forget p) ∈ U) := by
  -- the trees for which the two answers differ form a compact set without infinite marks
  have hU' : IsClopen {p : K.H | inf (forget p) ∈ U} := hU.preimage (continuous_inf.comp continuous_forget)
  let C : Set K.H := (U \ {p | inf (forget p) ∈ U}) ∪ ({p | inf (forget p) ∈ U} \ U)
  have hC : IsClopen C := (hU.diff hU').union (hU'.diff hU)
  have hCz : ∀ p ∈ C, p ∉ zset := fun p hp hz => by
    have h1 := inf_forget hz
    rcases hp with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact h3 (show inf (forget p) ∈ U by rwa [h1])
    · exact h3 (by rw [← h1]; exact h2)
  have h1 : ∀ s : Option K.Col, ∃ b : ℤ, ∀ p ∈ C, s ∈ slots (forget p) RWord.nil → ∀ n : ℤ, mark p RWord.nil s = n → |n| ≤ b := fun s => by
    have h2 : IsCompact (C ∩ {p | s ∈ slots (forget p) RWord.nil}) := (hC.1.inter ((isClopen_mem_slots _ s).1.preimage continuous_forget)).isCompact
    obtain ⟨b, hb⟩ := Mk.exists_bound (h2.image (continuous_mark RWord.nil s)) (by
      rintro ⟨p, ⟨hp, hs⟩, h⟩
      exact hCz p hp (mem_zset_of hs h))
    exact ⟨b, fun p hp hs n hn => hb n ⟨p, ⟨hp, hs⟩, hn⟩⟩
  choose b hb using h1
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨B, fun p hp => ?_⟩
  by_contra hcon
  have hpC : p ∈ C := by
    by_cases h2 : p ∈ U
    · exact Or.inl ⟨h2, fun h3 => hcon ⟨fun _ => h3, fun _ => h2⟩⟩
    · exact Or.inr ⟨by_contra fun h3 => hcon ⟨fun h4 => absurd h4 h2, fun h4 => absurd h4 h3⟩, h2⟩
  obtain ⟨s, hs, -⟩ := slotPos_surj (pres_nil (forget p)) ⟨0, K.pos_d⟩
  obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hCz p hpC (mem_zset_of hs h)
  have h2 := hb s p hpC hs n hn.symm
  exact absurd (h2.trans (hB (mem_range_self s))) (not_le.2 (hp s hs n hn.symm))

/-- **Near a given unmarked tree the marks in a ball decide.** -/
theorem exists_near {U : Set K.H} (hU : IsClopen U) (x : K.T) :
    ∃ V : Set K.T, IsOpen V ∧ x ∈ V ∧ ∃ n : ℕ, ∀ p q : K.H, forget p ∈ V → forget q ∈ V →
      (∀ w ∈ Wd.ball n, ∀ s, mark p w s = mark q w s) → (p ∈ U ↔ q ∈ U) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  have h1 : ∀ n, ∃ p q : K.H, forget p ∈ V n ∧ forget q ∈ V n ∧ (∀ w ∈ Wd.ball n, ∀ s, mark p w s = mark q w s) ∧ p ∈ U ∧ q ∉ U := fun n => by
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (hV.1.mem_of_mem (i := n) trivial)
    obtain ⟨p, q, hp, hq, h2, h3⟩ := hcon W hWo hxW n
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨p, q, hW hp, hW hq, h2, h3, h4⟩
    · exact ⟨q, p, hW hq, hW hp, fun w hw s => (h2 w hw s).symm, h4, h3⟩
  choose p q hp hq h2 h3 h4 using h1
  -- a convergent subsequence of the pairs
  obtain ⟨⟨p', q'⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun n => (p n, q n)
  have hp' : Tendsto (fun n => p (φ n)) atTop (𝓝 p') := (continuous_fst.tendsto _).comp hlim
  have hq' : Tendsto (fun n => q (φ n)) atTop (𝓝 q') := (continuous_snd.tendsto _).comp hlim
  have h5 : ∀ {r : ℕ → K.H} {r' : K.H}, (∀ n, forget (r n) ∈ V n) → Tendsto (fun n => r (φ n)) atTop (𝓝 r') → forget r' = x := fun {r r'} h6 h7 => by
    refine tendsto_nhds_unique ((continuous_forget.tendsto r').comp h7) ?_
    exact (hV.tendsto h6).comp hφ.tendsto_atTop
  have h6 : p' = q' := by
    refine ext_H ((h5 hp hp').trans (h5 hq hq').symm) fun w s => ?_
    refine tendsto_nhds_unique (((continuous_mark w s).tendsto p').comp hp') ?_
    refine (((continuous_mark w s).tendsto q').comp hq').congr' ?_
    filter_upwards [eventually_ge_atTop w.1.length] with n hn
    exact (h2 (φ n) w (Wd.mem_ball.2 (hn.trans (hφ.id_le n))) s).symm
  have h7 : p' ∈ U := hU.1.mem_of_tendsto hp' (Eventually.of_forall fun n => h3 _)
  have h8 : q' ∈ Uᶜ := hU.compl.1.mem_of_tendsto hq' (Eventually.of_forall fun n => h4 _)
  exact h8 (h6 ▸ h7)

/-- The marks in a ball depend only on the rows and the slots there. -/
theorem mark_draw_congr {x y : K.T} {ω ω' : Idx K.Col d → Row d} {S : Finset (RWord K.Col)} (h : ∀ w ∈ S, slots x w = slots y w)
    (h' : ∀ w ∈ S, rows (edgePos x) ω w = rows (edgePos y) ω' w) : ∀ w ∈ S, ∀ s, mark (draw x ω) w s = mark (draw y ω') w s := by
  intro w hw s
  change dress x _ w s = dress y _ w s
  by_cases hs : s ∈ slots x w
  · rw [dress_of_mem hs, dress_of_mem (by rwa [← h w hw]), h' w hw, slotPos, slotPos, h w hw]
  · rw [dress_of_notMem hs, dress_of_notMem (by rwa [← h w hw])]

/-- **The events are locally constant in the unmarked tree.** -/
theorem exists_draw_iff {U : Set K.H} (hU : IsClopen U) (x : K.T) : ∃ V : Set K.T, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ ω, draw y ω ∈ U ↔ draw x ω ∈ U := by
  obtain ⟨V, hV, hx, n, hn⟩ := exists_near hU x
  refine ⟨V ∩ ⋂ w ∈ Wd.ball n, {y : K.T | slots y w = slots x w}, hV.inter (isOpen_biInter_finset fun w _ => (isLocallyConstant_slots w).isOpen_fiber _),
    ⟨hx, mem_iInter₂.2 fun w _ => rfl⟩, fun y hy ω => ?_⟩
  have h1 : ∀ w ∈ Wd.ball n, slots y w = slots x w := fun w hw => mem_iInter₂.1 hy.2 w hw
  refine hn _ _ hy.1 hx (mark_draw_congr h1 (rows_congr _ ω (Wd.closed_ball n) fun w hw c => ?_))
  rw [edgePos, edgePos, slotPos, slotPos, h1 w hw]

theorem isLocallyConstant_event {U : Set K.H} (hU : IsClopen U) : IsLocallyConstant fun x : K.T => {ω : Idx K.Col d → Row d | draw x ω ∈ U} := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨V, hV, hx, h⟩ := exists_draw_iff hU x
  exact ⟨V, hV, hx, fun y hy => by ext ω; exact h y hy ω⟩

end Kind

end Paper11
