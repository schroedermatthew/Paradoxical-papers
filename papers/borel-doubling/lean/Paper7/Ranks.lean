import Mathlib.Data.Finset.Sort
import Paper7.Arrays

/-! # Paper 7, §3.1. Matching the ranks at the two ends of an edge

Only two local lists and the color compatibility across each edge are used.
We can also exchange the lists to get the inverse rule for §4.1. -/

open Function Filter Set
namespace Paper7.Ranks
variable {G X C : Type*} [Group G] [MulAction G X] {m n : ℕ}

variable (step : C → G) (src : X → Fin m ↪ C) (dst : X → Fin n ↪ C)
    (link : ∀ x c, c ∈ range (src x) ↔ c ∈ range (dst (step c • x)))

include link in
theorem arrival (p : X × Fin m) :
    let c := src p.1 p.2
    ∃ j, dst (step c • p.1) j = c :=
  (link _ _).mp (mem_range_self _)

noncomputable def rule : Code C X m n :=
  fun p => (src p.1 p.2, (arrival step src dst link p).choose)

theorem rule_spec (p : X × Fin m) :
    let l := rule step src dst link p
    dst (step l.1 • p.1) l.2 = l.1 :=
  (arrival step src dst link p).choose_spec

def tag (step : C → G) (l : Code C X m n) : Code G X m n :=
  fun p => (step (l p).1, (l p).2)

/-- A collision fixes the arrival rank and color, then the source point
by cancellation, and finally the departure rank. -/
theorem rank_bijection : Bijective (dispatch (tag step (rule step src dst link))) := by
  let l := rule step src dst link
  let f := dispatch (tag step l)
  have back (p : X × Fin m) : dst (f p).1 (f p).2 = (l p).1 := rule_spec step src dst link p
  constructor
  · intro a b e
    change f a = f b at e
    have ec : (l a).1 = (l b).1 := by rw [← back, ← back, e]
    have ex : step (l a).1 • a.1 = step (l b).1 • b.1 := congrArg Prod.fst e
    rw [ec] at ex
    have hx := MulAction.injective _ ex
    change src a.1 a.2 = src b.1 b.2 at ec
    rw [hx] at ec
    exact Prod.ext hx ((src b.1).injective ec)
  · rintro ⟨y,j⟩
    let c := dst y j
    let x := (step c)⁻¹ • y
    have ex : step c • x = y := smul_inv_smul _ _
    have hc : c ∈ range (src x) := (link x c).mpr (by rw [ex]; exact mem_range_self _)
    obtain ⟨i,hi⟩ := hc
    have ec : (l (x,i)).1 = c := hi
    have ef : (f (x,i)).1 = y := by
      change step (l (x,i)).1 • x = y
      rw [ec,ex]
    have h := back (x,i)
    rw [ef,ec] at h
    exact ⟨(x,i), Prod.ext ef ((dst y).injective h)⟩

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- Local constancy of both lists gives local constancy of the labels. -/
theorem local_rule (a : IsLocallyConstant src) (b : IsLocallyConstant dst) :
    IsLocallyConstant (rule step src dst link) := by
  let l := rule step src dst link
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  have ha := (IsLocallyConstant.iff_eventually_eq _).mp (a.comp_continuous continuous_fst)
    (p : X × Fin m)
  have hi := (IsLocallyConstant.iff_eventually_eq _).mp
    ((IsLocallyConstant.iff_continuous _).mpr continuous_snd) p
  have hb := (IsLocallyConstant.iff_eventually_eq _).mp
    (b.comp_continuous (continuous_fst.const_smul (step (l p).1))) p
  filter_upwards [ha,hi,hb] with q hq hj eq
  change src q.1 = src p.1 at hq
  change dst (step (l p).1 • q.1) = dst (step (l p).1 • p.1) at eq
  have e : (l q).1 = (l p).1 := by
    change src q.1 q.2 = src p.1 p.2
    rw [hq,hj]
  have hh : dst (step (l q).1 • q.1) (l q).2 = (l q).1 := rule_spec step src dst link q
  rw [e,eq] at hh
  exact Prod.ext e ((dst _).injective (hh.trans (rule_spec step src dst link p).symm))

include link in
theorem clopen [Finite C] (a : IsLocallyConstant src) (b : IsLocallyConstant dst) :
    ClopenEquiv G X m n := by
  let l := rule step src dst link
  have hf : (Set.range l).Finite := Set.toFinite _
  exact ⟨tag step l, (hf.image (fun t => (step t.1,t.2))).subset
    (by rintro _ ⟨p,rfl⟩; exact ⟨l p,Set.mem_range_self _,rfl⟩),
    (local_rule step src dst link a b).comp (fun t => (step t.1,t.2)),
    rank_bijection step src dst link⟩

section Sorted
variable [LinearOrder C] (s : X → Finset C) (h : ∀ x, (s x).card = m)

noncomputable def orderList (u : {t : Finset C // t.card = m}) : Fin m ↪ C :=
  (u.val.orderEmbOfFin u.property).toEmbedding

noncomputable def sorted (x : X) : Fin m ↪ C := orderList ⟨s x,h x⟩

omit [TopologicalSpace X] in

theorem range_sorted (x : X) : range (sorted s h x) = ↑(s x) := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    exact (s x).orderEmbOfFin_mem _ i
  · intro hc
    let e := (s x).orderIsoOfFin (h x)
    exact ⟨e.symm ⟨c,hc⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem locally_sorted (a : IsLocallyConstant s) : IsLocallyConstant (sorted s h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp a x] with y e
  have e' : (⟨s y,h y⟩ : {t : Finset C // t.card = m}) = ⟨s x,h x⟩ := Subtype.ext e
  unfold sorted
  rw [e']

include h in
theorem ranks [Finite C] (a : IsLocallyConstant s) (t : X → Finset C)
    (ht : ∀ x, (t x).card = n) (b : IsLocallyConstant t)
    (edge : ∀ x c, c ∈ s x ↔ c ∈ t (step c • x)) : ClopenEquiv G X m n := by
  apply clopen step _ _ _ (locally_sorted s h a) (locally_sorted t ht b)
  intro x c
  rw [range_sorted, range_sorted]
  exact edge x c

end Sorted
end Paper7.Ranks
