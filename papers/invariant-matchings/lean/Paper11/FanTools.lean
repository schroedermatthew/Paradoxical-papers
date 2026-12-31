import Paper11.EventMass
import Paper11.Fans
import Paper11.LemmaSix
import Paper11.Links
import Paper11.MarkSums

/-!
# Paper 11: the two kinds of fans (Sections 7.1 and 7.2)

The part of the space `S` over `A_e` is a fan: its slice `n` lies over a point of the cycle `C_n` and its part at infinity over the point `γ_e`. The marked
terminals form a fan as well: the slice is given by the missing mark, and at infinity all marks are infinite.
-/

namespace Paper11

open Set Function Filter Topology Paper3

/-- The part of a charge on a clopen set. -/
def Charge.on {X A : Type*} [TopologicalSpace X] [AddCommGroup A] (κ : Charge X A) (W : Set X) (hW : IsClopen W) : Charge X A :=
  ⟨fun U => κ (W ∩ U), fun U V hU hV h => by
    rw [inter_union_distrib_left]; exact κ.union (hW.inter hU) (hW.inter hV) (h.mono inter_subset_right inter_subset_right)⟩

/-- A fan in a space gives a fan in a larger space. -/
noncomputable def Fan.push {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace E] [Nonempty E] (F : Fan Z E) {f : Z → X}
    (hf : ClopenEmb f) : Fan X E where
  whole := f '' F.whole
  sl n := f '' F.sl n
  inf := f ∘ F.inf
  ret := extend f F.ret fun _ => Classical.arbitrary E
  isClopen_whole := hf.isClopen_image F.isClopen_whole
  isClopen_sl n := hf.isClopen_image (F.isClopen_sl n)
  sl_subset n := image_mono (F.sl_subset n)
  sl_disjoint i j hij := (disjoint_image_iff hf.inj).2 (F.sl_disjoint hij)
  inf_mem e := mem_image_of_mem f (F.inf_mem e)
  inf_notMem e n := fun h => F.inf_notMem e n (hf.inj.mem_set_image.1 h)
  cover := by
    rintro _ ⟨z, hz, rfl⟩
    rcases F.cover z hz with ⟨e, rfl⟩ | ⟨n, hn⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inr ⟨n, mem_image_of_mem f hn⟩
  cont_inf := hf.cont.comp F.cont_inf
  cont_ret := by
    have h1 : extend f F.ret (fun _ => Classical.arbitrary E) ∘ f = F.ret := funext fun z => hf.inj.extend_apply _ _ z
    rintro _ ⟨z, hz, rfl⟩
    have h2 : ContinuousAt F.ret z := (F.cont_ret z hz).continuousAt (F.isClopen_whole.2.mem_nhds hz)
    rw [← h1] at h2
    exact (hf.emb.continuousAt_iff.1 h2).continuousWithinAt
  ret_inf e := (hf.inj.extend_apply _ _ _).trans (F.ret_inf e)
  tail U hU := by
    filter_upwards [F.tail (f ⁻¹' U) (hU.preimage hf.cont)] with n hn
    rintro _ ⟨z, hz, rfl⟩
    rw [hf.inj.extend_apply]
    exact hn z hz

section Push

variable {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace E] [Nonempty E] (F : Fan Z E) {f : Z → X} (hf : ClopenEmb f)

theorem Fan.push_ret (z : Z) : (F.push hf).ret (f z) = F.ret z :=
  hf.inj.extend_apply F.ret (fun _ => Classical.arbitrary E) z

theorem Fan.push_over (V : Set E) : (F.push hf).over V = f '' F.over V := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    rw [mem_preimage, push_ret] at h
    exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨mem_image_of_mem f hz, ?_⟩
    rw [mem_preimage, push_ret]; exact h

theorem Fan.push_lift (V : Set E) (n : ℕ) : (F.push hf).lift V n = f '' F.lift V n := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    rw [mem_preimage, push_ret] at h
    exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨mem_image_of_mem f hz, ?_⟩
    rw [mem_preimage, push_ret]; exact h

end Push

/-! ### The space `S` -/

namespace SSpace

variable {𝓕 : Type} (B : Base 𝓕) (Q : Type*) [TopologicalSpace Q] [CompactSpace Q]

/-- The position in the cycle `n` of the points of `A_e`. -/
def pos (e : Bool) (n : ℕ) : ZMod (2 * (n + 2)) := if e then ((n + 2 : ℕ) : ZMod (2 * (n + 2))) else 0

/-- The number of the section `A_e`. -/
def sec (e : Bool) : Fin 3 := if e then 1 else 0

theorem mem_sec {e : Bool} {u : D} : u ∈ D.A (sec e) ↔ u = D.line e 0 ∨ ∃ n, u = D.cyc n (pos e n) := by
  cases e
  · exact D.mem_A_zero
  · exact D.mem_A_one

theorem tendsto_pos (e : Bool) : Tendsto (fun n : ℕ => D.cyc n (pos e n)) atTop (𝓝 (D.line e 0)) := by
  cases e
  · simpa [pos] using D.tendsto_first 0
  · simpa [pos] using D.tendsto_second 0

variable {Q}

/-- **The fan over `A_e`.** -/
def fan (e : Bool) : Fan (SSpace B Q) (Q × B.P) where
  whole := over B Q (sec e)
  sl n := {u | u.1.1 = D.cyc n (pos e n)}
  inf y := ((D.line e 0, y.1), y.2)
  ret u := (u.1.2, u.2)
  isClopen_whole := isClopen_over _
  isClopen_sl n := IsClopen.preimage (s := {D.cyc n (pos e n)}) ⟨isClosed_singleton, D.isOpen_cyc n _⟩ (continuous_fst.comp continuous_fst)
  sl_subset n u hu := mem_over.2 (mem_sec.2 (Or.inr ⟨n, hu⟩))
  sl_disjoint i j hij := disjoint_left.2 fun u hu hu' => hij (by
    have h : D.cyc i (pos e i) = D.cyc j (pos e j) := (Eq.symm hu).trans hu'
    injection h)
  inf_mem y := mem_over.2 (mem_sec.2 (Or.inl rfl))
  inf_notMem y n h := D.noConfusion (show D.line e 0 = D.cyc n (pos e n) from h)
  cover := by
    rintro ⟨⟨u, y⟩, x⟩ hu
    rcases mem_sec.1 (mem_over.1 hu) with h | ⟨n, h⟩
    · exact Or.inl ⟨(y, x), by change u = _ at h; rw [h]⟩
    · exact Or.inr ⟨n, h⟩
  cont_inf := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  cont_ret := ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
  ret_inf _ := rfl
  tail U hU := by
    have h1 : IsClopen {q : D × (Q × B.P) | ((q.1, q.2.1), q.2.2) ∈ U} :=
      hU.preimage ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
    have h2 := (IsLocallyConstant.iff_eventually_eq _).1 (locallyConstant_section h1) (D.line e 0)
    filter_upwards [(tendsto_pos e).eventually h2] with n hn
    rintro ⟨⟨u, y⟩, x⟩ hu
    obtain rfl : u = D.cyc n (pos e n) := hu
    exact Set.ext_iff.1 hn (y, x)

end SSpace

/-! ### The marked terminals -/

namespace Kind

variable {d : ℕ} (K : Kind d) (P : Type*) [TopologicalSpace P] [CompactSpace P]

/-- The points of a clopen set of terminals in the slices of large index. -/
theorem tail_rect {W : Set {q : K.H // forget q ∈ K.terminals}} (hW : IsClopen W) : ∀ᶠ n in atTop, ∀ q : {q : K.H // forget q ∈ K.terminals},
    mark q.1 RWord.nil none = markNo n → (q ∈ W ↔ (⟨inf (forget q.1), q.2⟩ : {q : K.H // forget q ∈ K.terminals}) ∈ W) := by
  have h1 : IsClopen {q : K.H | forget q ∈ K.terminals} := isClopen_terminals.preimage continuous_forget
  obtain ⟨b, hb⟩ := exists_lift ((ClopenEmb.subtypeVal h1).isClopen_image hW) fun q hq => by
    obtain ⟨q', -, rfl⟩ := hq; exact q'.2
  filter_upwards [eventually_gt_atTop (2 * b.toNat + 1)] with n hn q hq
  have h2 := hb (markNo n) (lt_of_le_of_lt (Int.self_le_toNat b) (lt_abs_markNo (by exact_mod_cast hn)))
  have h3 := Set.ext_iff.1 h2 q.1
  constructor
  · intro h
    obtain ⟨q', h4, h5⟩ := (h3.1 ⟨mem_image_of_mem _ h, hq⟩).1
    rwa [show (⟨inf (forget q.1), q.2⟩ : {q : K.H // forget q ∈ K.terminals}) = q' from Subtype.ext h5.symm]
  · intro h
    obtain ⟨q', h4, h5⟩ := (h3.2 ⟨⟨_, h, rfl⟩, hq⟩).1
    rwa [show q = q' from Subtype.ext h5.symm]

/-- **The fan of the marked terminals.** -/
def fan : Fan ({q : K.H // forget q ∈ K.terminals} × P) ({x : K.T // x ∈ K.terminals} × P) where
  whole := univ
  sl n := {z | mark z.1.1 RWord.nil none = markNo n}
  inf y := (⟨inf y.1.1, y.1.2⟩, y.2)
  ret z := (⟨forget z.1.1, z.1.2⟩, z.2)
  isClopen_whole := isClopen_univ
  isClopen_sl n := (Mk.isClopen_singleton _).preimage ((continuous_mark _ _).comp (continuous_subtypeVal.comp continuous_fst))
  sl_subset _ := subset_univ _
  sl_disjoint i j hij := disjoint_left.2 fun z hz hz' => hij (markNo_injective (by
    have h : (markNo i : Mk) = markNo j := (Eq.symm hz).trans hz'
    exact_mod_cast h))
  inf_mem _ := mem_univ _
  inf_notMem y n h := OnePoint.infty_ne_coe _ h
  cover := by
    rintro ⟨q, x⟩ -
    by_cases h : mark q.1 RWord.nil none = OnePoint.infty
    · refine Or.inl ⟨(⟨forget q.1, q.2⟩, x), Prod.ext (Subtype.ext ?_) rfl⟩
      exact (inf_forget (mem_zset_of (none_mem_slots.2 ⟨pres_nil _, (none_mem_slots.1 q.2).2⟩) h)).symm
    · obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.1 h
      obtain ⟨n, rfl⟩ := exists_markNo r
      exact Or.inr ⟨n, hr.symm⟩
  cont_inf := ((continuous_inf.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  cont_ret := (((continuous_forget.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk continuous_snd).continuousOn
  ret_inf _ := rfl
  tail U hU := by
    have : CompactSpace {q : K.H // forget q ∈ K.terminals} := isCompact_iff_compactSpace.1 (isClopen_terminals.preimage continuous_forget).1.isCompact
    obtain ⟨m, W, V, h1, -, -, -, -, -, rfl⟩ := exists_rectangles hU
    filter_upwards [eventually_all.2 fun i => K.tail_rect (h1 i)] with n hn
    rintro ⟨q, x⟩ hz
    simp only [mem_iUnion, mem_prod]
    exact exists_congr fun i => and_congr_left fun _ => hn i q hz

end Kind

end Paper11
