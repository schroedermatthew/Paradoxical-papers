import Mathlib.Topology.Separation.DisjointCover
import Paper5.AmenableSlice
import Paper5.ChargeAmenable

/-!
# Approximately equivariant weights for comparison

For a finite set of translations, capture nine tenths of each probability
on one finite set. A port scored below two fifths cannot have a competing
port scored below two fifths if every overlapping slice charges the pair.
-/

noncomputable section
namespace Paper5.Amenable
open TopologicalSpace Classical Finset Filter

variable {V Γ : Type*} [TopologicalSpace V] [Group Γ]

theorem clopen_choice [CompactSpace V] [ZeroDimensionalSpace V] {I : Type*}
    (U : I → Set V) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : V → I, IsLocallyConstant f ∧ ∀ x, x ∈ U (f x) := by
  have hcover : ⋃ i, U i = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hc x)
  obtain ⟨k,A,hA,he,hd⟩ :=
    (IsOpenCover.of_sets ho hcover).exists_finite_nonempty_disjoint_clopen_cover
  choose g hg using fun i => (hA i).2
  choose r hr using fun x => Set.mem_iUnion.mp (he (Set.mem_univ x))
  refine ⟨fun x => g (r x),?_,fun x => hg _ (hr x)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(A (r x)).isClopen.isOpen.mem_nhds (hr x)] with y hy
  apply congrArg g
  exact by_contra fun h => Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd h)) (hr y) hy

omit [Group Γ] in
theorem finite_mass [CompactSpace V] [ZeroDimensionalSpace V]
    (p : C(V, LOne Γ)) (hp : ∀ x, (p x).IsProb) :
    ∃ S : Finset Γ, ∀ x, (9:ℝ)/10 < ∑ g ∈ S, p x g := by
  let U := fun (s : Finset Γ) => {x | (9:ℝ)/10 < ∑ g ∈ s, p x g}
  have ho (s) : IsOpen (U s) := isOpen_lt continuous_const
    (continuous_finsetSum _ fun g _ => (LOne.continuous_eval g).comp p.continuous)
  have hc (x) : ∃ s, x ∈ U s := by
    have hs := ((LOne.prob_iff _).mp (hp x)).2
    exact (hs.eventually (lt_mem_nhds (by norm_num : (9:ℝ)/10 < 1))).exists
  obtain ⟨f,hf,hm⟩ := clopen_choice U ho hc
  refine ⟨hf.range_finite.toFinset.biUnion id,fun x => lt_of_lt_of_le (hm x) ?_⟩
  exact sum_le_sum_of_subset_of_nonneg (fun g hg => mem_biUnion.mpr
    ⟨f x,by simp,hg⟩)
    (fun g _ _ => (hp x).1 g)

def score (T : Finset Γ) (p : LOne Γ) (f : Γ → Option Port) (i : Port) :=
  ∑ g ∈ T, if f g = some i then p g else 0

omit [Group Γ] in
theorem light (T : Finset Γ) (p : LOne Γ) (hp : p.IsProb) (f : Γ → Option Port) :
    ∃ i, score T p f i < 2/5 := by
  have hu : ∑ i, score T p f i ≤ 1 := by
    unfold score
    rw [sum_comm]
    refine le_trans (b := ∑ g ∈ T, p g) (sum_le_sum fun g _ => ?_)
      (sum_le_hasSum _ (fun g _ => hp.1 g) ((LOne.prob_iff _).mp hp).2)
    cases e : f g with
    | none => simpa only [e, reduceCtorEq, ite_false, sum_const_zero] using hp.1 g
    | some i => simp
  by_contra! h
  have low := sum_le_sum (s := univ) fun i _ => h i
  have h' := low.trans hu
  norm_num [Port] at h'

theorem score_conflict (S T : Finset Γ) (hst : S ⊆ T) (g : Γ) (ht : ∀ s ∈ S, g*s ∈ T)
    (p q : LOne Γ) (hp : p.IsProb) (hq : q.IsProb)
    (hs : (9:ℝ)/10 < ∑ s ∈ S, p s) (he : ‖q - LOne.move g p‖ < 1/10)
    (f r : Γ → Option Port) (i j : Port)
    (cov : ∀ s ∈ S, f s = some i ∨ r (g*s) = some j) :
    4/5 < score T p f i + score T q r j := by
  let a (s : Γ) := if f s = some i then p s else 0
  let b (s : Γ) := if r s = some j then q s else 0
  let d := q - LOne.move g p
  have pa (s) : 0 ≤ a s := by unfold a; split <;> simp [hp.1]
  have pb (s) : 0 ≤ b s := by unfold b; split <;> simp [hq.1]
  have per (s) (h : s ∈ S) : p s ≤ a s + b (g*s) + ‖d (g*s)‖ := by
    rcases cov s h with t|t
    · have e : a s = p s := ite_eq_left t
      linarith [pb (g*s),norm_nonneg (d (g*s))]
    · have e : b (g*s) = q (g*s) := ite_eq_left t
      have eq : d (g*s) = q (g*s) - p s := by
        change q (g*s) - (LOne.move g p) (g*s) = _
        rw [LOne.move_apply,inv_mul_cancel_left]
      have ha := neg_le_abs (d (g*s))
      rw [Real.norm_eq_abs]
      linarith [pa s]
  have h := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib] at h
  have e := fun w : Γ → ℝ =>
    sum_image (f := w) (s := S) (g := fun s => g*s) (mul_right_injective g).injOn
  have ea : ∑ s ∈ S, a s ≤ score T p f i :=
    sum_le_sum_of_subset_of_nonneg hst fun s _ _ => pa s
  have eb : ∑ s ∈ S, b (g*s) ≤ score T q r j := by
    rw [← e b]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ht) fun s _ _ => pb s
  have ed : ∑ s ∈ S, ‖d (g*s)‖ ≤ ‖q - LOne.move g p‖ := by
    rw [← e (fun s => ‖d s‖)]
    exact sum_le_hasSum _ (fun s _ => norm_nonneg _) (LOne.hasSum_norm d)
  linarith


/-- Choose low-score ports, retaining one only when the two endpoints
cannot both have chosen. After augmentation, any remaining unmatched
vertex must still have a low-score conflict. -/
theorem threshold [CompactSpace V] [ZeroDimensionalSpace V] (G : Graph V)
    (f : V → Port → ℝ) (cont : ∀ i, Continuous (fun x => f x i))
    (low : ∀ x, ∃ i, f x i < 2/5) (n : ℕ)
    (hc : ∀ m : G.Matching, m.clean n → ∀ x, m.sel x = none →
      ∀ i y j, G.link x i y j → 4/5 < f x i + f y j) :
    ∃ p : V → Port, IsLocallyConstant p ∧ ∀ x y, ¬G.link x (p x) y (p y) := by
  obtain ⟨a,ha,hl⟩ := clopen_choice (fun i => {x | f x i < 2/5})
    (fun i => isOpen_lt (cont i) continuous_const) low
  let block (x : V) := ∃ y j, G.link x (a x) y j ∧ a y = j
  have loc : IsLocallyConstant block :=
    ha.comp₂ (locallyConstant_pi fun i =>
      G.test i (fun y j => a y = j) fun j => ha.comp (· = j)) fun i r => r i
  let m : G.Matching :=
    { sel := fun x => if block x then none else some (a x)
      lc := loc.comp₂ ha fun c i => if c then none else some i
      safe := by
        intro x i y j e hx hy
        split at hx
        · contradiction
        · rename_i h
          split at hy
          · contradiction
          · exact h ⟨y,j,by rwa [Option.some.inj hx],Option.some.inj hy⟩ }
  obtain ⟨u,clean,h⟩ := m.improve n
  have full (x) : u.sel x ≠ none := by
    intro hx
    have hb : block x := by
      by_contra hn
      have hm := h x hx
      simp [m,hn] at hm
    obtain ⟨y,j,e,rfl⟩ := hb
    have := hc u clean x hx _ y _ e
    have h₁ : f x (a x) < 2/5 := hl x
    have h₂ : f y (a y) < 2/5 := hl y
    linarith
  let pickPort (o : Option Port) := o.getD 0
  have s (x) : u.sel x = some (pickPort (u.sel x)) := by
    cases he : u.sel x
    · exact (full x he).elim
    · rfl
  exact ⟨fun x => pickPort (u.sel x),u.lc.comp pickPort,
    fun x y e => u.safe e (s x) (s y)⟩

end Paper5.Amenable
