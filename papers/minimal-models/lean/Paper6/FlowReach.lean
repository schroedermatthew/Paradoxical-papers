import Paper6.FlowCuts

/-! # §9.2. Reachability through free traversals

The finite cut inequalities settle the cases of a finite reachable set
or a finite complement. Condition (20) is used precisely for the remaining case.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation

variable {V E : Type} (G : Network V E) (C k : ℤ) (P : Set V) (f : E → ℤ)

/-- Finite support off P and total defect zero in each coset. -/
def balanced (T : Finset V) : Prop :=
  (∀ x, G.defect k f x ≠ 0 → x ∈ T ∧ x ∉ P) ∧
  ∀ v, ∑ x ∈ T.filter (fun x => G.component x = G.component v), G.defect k f x = 0

theorem stays_free {x y : V} (h : G.free C P f x y) : G.component x = G.component y := by
  obtain ⟨_,_,e,rfl,rfl,_⟩ := h
  exact G.stays e

theorem stays_path {x y : V} (hx : x ∉ P) (h : ReflTransGen (G.free C P f) x y) :
    y ∈ G.exterior P x := by
  induction h with
  | refl => exact ⟨rfl,hx⟩
  | tail _ e ih => exact ⟨(G.stays_free C P f e).symm.trans ih.1,e.2.1⟩

theorem closed_out (hf : G.valid C f) (hex : G.expands C k P) (U : Finset V)
    (hn : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P)
    (closed : ∀ x ∈ U, ∀ y, G.free C P f x y → y ∈ U) :
    ∑ x ∈ U, G.defect k f x < 0 := by
  have h := (G.equation23 C k P f hf hex U hn hu).1
  refine h.trans_le (sum_nonpos fun e he => ?_)
  obtain ⟨hs,hd⟩ := (G.mem_boundary _ e).mp he
  split
  · exact le_rfl
  next hp =>
    exact sub_nonpos.mpr (le_of_not_gt fun ht =>
      hd (closed _ hs _ ⟨hu _ hs,hp,e,rfl,rfl,ht⟩))

theorem closed_in (hf : G.valid C f) (hex : G.expands C k P) (U : Finset V)
    (hn : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P)
    (closed : ∀ x ∈ U, ∀ y, G.free C P f y x → y ∈ U) :
    0 < ∑ x ∈ U, G.defect k f x := by
  have h := (G.equation23 C k P f hf hex U hn hu).2
  refine neg_neg_iff_pos.mp (h.trans_le (sum_nonpos fun e he => ?_))
  obtain ⟨hs,hd⟩ := (G.mem_boundary _ e).mp he
  split
  · exact le_rfl
  next hp =>
    refine sub_nonpos.mpr (le_of_not_gt fun ht => hd (closed _ hs _ ?_))
    exact ⟨hp,hu _ hs,G.rev e,rfl,G.reverse e,by rw [(hf e).2]; exact ht⟩

/-- The conclusion when no negative defect is reachable. Applied both to a
positive starting defect and after the repair when all defects vanish. -/
theorem reachable (hf : G.valid C f) (hex : G.expands C k P) (hc : G.crosses C P f)
    {T : Finset V} (hb : G.balanced k P f T) {v : V} (hv : v ∉ P)
    (nonneg : ∀ w, ReflTransGen (G.free C P f) v w → 0 ≤ G.defect k f w) :
    G.defect k f v = 0 ∧ ∀ w ∈ G.exterior P v, ReflTransGen (G.free C P f) v w := by
  let U := {w | ReflTransGen (G.free C P f) v w}
  let W := G.exterior P v \ U
  have sub : U ⊆ G.exterior P v := fun _ h => G.stays_path C P f hv h
  have hu : U.Infinite := by
    intro fin
    have hh := G.closed_out C k P f hf hex fin.toFinset ⟨v,fin.mem_toFinset.mpr .refl⟩
      (fun _ h => (sub (fin.mem_toFinset.mp h)).2)
      (fun _ h _ e => fin.mem_toFinset.mpr (ReflTransGen.tail (fin.mem_toFinset.mp h) e))
    exact hh.not_ge (sum_nonneg fun w hw => nonneg w (fin.mem_toFinset.mp hw))
  have hw : W.Finite := by
    by_contra inf
    obtain ⟨x,hx,_,y,hy,e⟩ := hc v U sub hu inf ∅
    exact hy (ReflTransGen.tail hx e)
  let S := T.filter (fun x => G.component x = G.component v)
  have zero : ∑ x ∈ S, G.defect k f x = 0 := hb.2 v
  have rest (x) (h : x ∈ S) (hs : x ∉ W) : 0 ≤ G.defect k f x := by
    by_contra! hn
    exact hs ⟨⟨(mem_filter.mp h).2,(hb.1 x hn.ne).2⟩,fun he => hn.not_ge (nonneg x he)⟩
  have empty : ¬W.Nonempty := by
    rintro ⟨w,hw'⟩
    have hi : 0 < ∑ x ∈ hw.toFinset, G.defect k f x := by
      refine G.closed_in C k P f hf hex _ ⟨w,hw.mem_toFinset.mpr hw'⟩
        (fun _ h => (hw.mem_toFinset.mp h).1.2) ?_
      intro x hx y e
      obtain ⟨⟨h,_⟩,hn⟩ := hw.mem_toFinset.mp hx
      exact hw.mem_toFinset.mpr ⟨⟨(G.stays_free C P f e).trans h,e.1⟩,
        fun hy => hn (ReflTransGen.tail hy e)⟩
    have eq : ∑ x ∈ S.filter (· ∈ W), G.defect k f x = ∑ x ∈ hw.toFinset, G.defect k f x := by
      refine sum_subset (fun _ h => hw.mem_toFinset.mpr (mem_filter.mp h).2) ?_
      intro x hx hn
      by_contra ne
      have hm := hw.mem_toFinset.mp hx
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(hb.1 x ne).1,hm.1.1⟩,hm⟩)
    have hr : 0 ≤ ∑ x ∈ S.filter (· ∉ W), G.defect k f x :=
      sum_nonneg fun _ h => rest _ (mem_filter.mp h).1 (mem_filter.mp h).2
    have h := sum_filter_add_sum_filter_not S (· ∈ W) (G.defect k f)
    rw [eq,zero] at h
    omega
  refine ⟨?_,fun w h => Classical.byContradiction fun hn => empty ⟨w,h,hn⟩⟩
  by_contra ne
  have hmem : v ∈ S := mem_filter.mpr ⟨(hb.1 v ne).1,rfl⟩
  have h := single_le_sum (f := G.defect k f)
    (fun x hx => rest _ hx (fun e => empty ⟨x,e⟩)) hmem
  rw [zero] at h
  exact ne (le_antisymm h (nonneg v .refl))

end Paper6.Flow.Network
