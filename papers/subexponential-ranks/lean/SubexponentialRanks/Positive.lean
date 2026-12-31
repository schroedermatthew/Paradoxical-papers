import SubexponentialRanks.Fusion

/-! # §5.1. Failure of the test is Borel and propagates against an edge -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X : Type} {R : X → X → Prop} {A : Set X} {w : X → ℕ} {x y : X}
def rate (n : ℕ) (c : ℝ) : ℝ := Real.logb 2 (1+c) / n
def Bad (R : X → X → Prop) (A : Set X) (w : X → ℕ) (x : X) (i k : ℕ) :=
  0 < i ∧ ∀ m, ∃ n, m ≤ n ∧ 1 / ((k:ℝ)+1) ≤ rate n (prefixes R A w i n x).ncard

theorem rate_mono {a b : ℕ} (n : ℕ) (h : a ≤ b) : rate n (a:ℝ) ≤ rate n (b:ℝ) :=
  div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (add_le_add_right (Nat.cast_le.mpr h) 1)) (Nat.cast_nonneg _)

theorem success : Pass R A w x ↔ ¬ ∃ i k, Bad R A w x i k := by
  constructor
  · rintro h ⟨i,k,e,g⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((h i e).eventually
      (gt_mem_nhds (show 0 < 1/((k:ℝ)+1) by positivity)))
    obtain ⟨n,l,t⟩ := g m
    exact t.not_gt (hm n l)
  intro h i e
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)),?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hb
  apply eventually_atTop.mpr
  by_contra! g
  exact h ⟨i,k,e,fun m => let ⟨n,l,t⟩ := g m; ⟨n,l,hk.le.trans t⟩⟩

variable [MeasurableSpace X]
theorem bad_mono (G : LocallyFinite R) {D : Set X} (l : D ⊆ A) {i k}
    (h : Bad R D w x i k) : Bad R A w x i k := by
  refine ⟨h.1,fun m => ?_⟩
  obtain ⟨n,t,e⟩ := h.2 m
  refine ⟨n,t,e.trans (rate_mono n (ncard_le_ncard ?_ (prefixes_finite G _ _ _ _ _)))⟩
  rintro v ⟨z,g,r,b,k⟩
  exact ⟨z,g,r,fun j => ⟨l (b j).1,(b j).2⟩,k⟩

theorem test_edge (G : LocallyFinite R) (e : R x y) (a : x ∈ A) (h : Pass R A w x) :
    Pass R A w y := by
  intro i p
  let t := max i (w x)
  have b := (h t (p.trans_le (le_max_left _ _))).comp (tendsto_add_atTop_nat 1)
  have u := b.const_mul 2
  rw [mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · exact Eventually.of_forall fun n => div_nonneg
      (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let f (v : Fin (n+1) → X) : Fin (n+2) → X := Fin.cons x v
  have inj : Function.Injective f := by
    intro v z e
    funext j
    simpa only [f,Fin.cons_succ] using congrFun e j.succ
  have sub : ∀ v ∈ prefixes R A w i n y, f v ∈ prefixes R A w t (n+1) x := by
    rintro v ⟨z,rfl,r,c,k⟩
    refine ⟨fun j => Nat.casesOn j x z,rfl,?_,?_,?_⟩
    · rintro (_|j)
      · exact e
      exact r j
    · rintro (_|j)
      · exact ⟨a,le_max_right _ _⟩
      exact ⟨(c j).1,(c j).2.trans (le_max_left _ _)⟩
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact Fin.cons_zero ..
    · simpa [f] using k l
  have cnt := ncard_le_ncard_of_injOn f sub inj.injOn (prefixes_finite G _ _ _ _ _)
  apply (rate_mono n cnt).trans
  let L := Real.logb 2 (1+((prefixes R A w t (n+1) x).ncard:ℝ))
  have nl : 0 ≤ L := Real.logb_nonneg (by norm_num) (by simp)
  change L / n ≤ 2 * (L / (↑(n+1:ℕ):ℝ))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem measurable_pass [StandardBorelSpace X] (G : LocallyFinite R)
    (a : MeasurableSet A) (m : Measurable w) : Measurable (Pass R A w) := by
  have cnt (i n : ℕ) : Measurable fun x => ((prefixes R A w i n x).ncard : ℝ) := by
    have l := Branch.measurable_live G a m i
    have := l.standardBorel
    let e := MeasurableEmbedding.subtypeVal l
    have h := e.measurable_extend (Branch.measurable_count G n)
      (measurable_const (a := (0:ℝ)))
    convert h using 1
    funext x
    by_cases b : x ∈ Branch.Live R A w i
    · exact (Subtype.val_injective.extend_apply (fun u => (Branch.N u n : ℝ)) (fun _ => (0:ℝ)) (⟨x,b⟩ : ↥(Branch.Live R A w i))).symm
    have o : prefixes R A w i n x = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨z,q,r,t,_⟩
      exact b ⟨z,q,r,t⟩
    rw [Function.extend_apply' _ _ _ (by rintro ⟨z,rfl⟩; exact b z.prop),o]
    simp
  simp_rw [show Pass R A w = fun x => ¬ ∃ i k, Bad R A w x i k by
    funext x; exact propext success]
  apply Measurable.not
  apply Measurable.exists
  intro i
  apply Measurable.exists
  intro k
  exact measurable_const.and (Measurable.forall fun b =>
    Measurable.exists fun n => measurable_const.and (measurableSet_le measurable_const
      ((((measurable_const.add (cnt i n)).log).div_const _).div_const _)).mem)

#print axioms measurable_pass
#print axioms test_edge
end Removal
end SubexponentialRanks
