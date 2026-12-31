import Paper6.BaseField

/-! # The finite alphabet and the subgroup obstruction, §§3.1 and 3.3 -/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert
open scoped Pointwise
variable {Γ I : Type} [Group Γ] [Fintype I]

def scale (I : Type) [Fintype I] := 16 * Fintype.card I + 1
abbrev Alphabet (I : Type) [Fintype I] := I → Fin (scale I + 1)
abbrev Rounded (Γ I : Type) [Fintype I] := Field Γ (Alphabet I)

def digit (x : Box I) (i : I) : Fin (scale I + 1) :=
  ⟨⌊(scale I : ℝ) * x.val i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_left (x.bound i).2 (Nat.cast_nonneg (α := ℝ) (scale I))))⟩

def encode : C(Grid Γ I,Rounded Γ I) :=
  ⟨fun u v => digit (u v),continuous_pi fun v =>
    (continuous_of_discreteTopology (f := digit)).comp (Field.at_site v)⟩

def total (s : I → Γ) (w : Rounded Γ I) : ℤ :=
  ∑ i, ((w 1 i).val - ((w (s i)⁻¹ i).val : ℤ))

/-- (5) in units of the grid denominator, at the origin. -/
theorem rounding (s : I → Γ) (u : Grid Γ I) :
    |(total s (encode u) : ℝ) - scale I * div s u 1| ≤ Fintype.card I := by
  have e (v : Γ) (i : I) : (↑(encode u v i).val : ℝ) ≤ scale I * (u v).val i ∧
      scale I * (u v).val i < (↑(encode u v i).val : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) ((u v).bound i).1),Nat.lt_floor_add_one _⟩
  simp only [total,Int.cast_sum,Int.cast_sub,Int.cast_natCast,div,one_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (Fintype.card I : ℝ) = ∑ _i : I, (1 : ℝ) by simp]
  refine Finset.sum_le_sum fun i _ => abs_le.mpr ?_
  constructor <;> linarith [(e 1 i).1,(e 1 i).2,(e (s i)⁻¹ i).1,(e (s i)⁻¹ i).2]

/-- (5), converting the encoded integer back to a rational grid value. -/
theorem equation5 (s : I → Γ) (u : Grid Γ I) (v : Γ) :
    |(total s (v⁻¹ • encode u) : ℝ) / scale I - div s u v| ≤
      (Fintype.card I : ℝ) / scale I ∧ (Fintype.card I : ℝ) / scale I < 1/8 := by
  have h : div s (v⁻¹ • u) 1 = div s u v := by
    unfold div
    apply Finset.sum_congr rfl
    intro i _
    change (u (v⁻¹⁻¹ * 1)).val i - (u (v⁻¹⁻¹ * (1 * (s i)⁻¹))).val i = _
    rw [inv_inv,one_mul,mul_one]
  have e := rounding s (v⁻¹ • u)
  rw [h] at e
  have hs : 0 < (scale I : ℝ) := by unfold scale; positivity
  constructor
  · rw [div_sub' hs.ne',abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right e hs.le
  rw [div_lt_iff₀ hs]
  unfold scale
  push_cast
  linarith [show 0 ≤ (Fintype.card I : ℝ) by positivity]

/-- (6) holds throughout the closure. The strict inequality is a closed
condition on this space because the unscaled total is integer-valued. -/
theorem equation6 (s : I → Γ) {w : Rounded Γ I}
    (h : w ∈ closure (encode '' {u | Good s 1 u})) (v : Γ) :
    1/8 < (total s (v⁻¹ • w) : ℝ) / scale I := by
  have hc : Continuous (total s) := by
    unfold total
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_of_discreteTopology (f := fun a : Alphabet I => ((a i).val : ℤ))).comp
        (Field.at_site 1)).sub ((continuous_of_discreteTopology
          (f := fun a : Alphabet I => ((a i).val : ℤ))).comp (Field.at_site (s i)⁻¹))
  let D := {k : ℤ | 1/8 < (k : ℝ) / scale I}
  refine closure_minimal ?_ ((isClosed_discrete D).preimage
    (hc.comp (continuous_const_smul v⁻¹))) h
  rintro _ ⟨u,⟨b,hb,hb'⟩,rfl⟩
  change 1/8 < (total s (v⁻¹ • encode u) : ℝ) / scale I
  obtain ⟨err,lt⟩ := equation5 s u v
  linarith [(abs_lt.mp (err.trans_lt lt)).1,hb' v]

theorem positive (s : I → Γ) {w : Rounded Γ I}
    (h : w ∈ closure (encode '' {u | Good s 1 u})) : 1 ≤ total s w := by
  have e := equation6 s h 1
  rw [inv_one,one_smul,lt_div_iff₀ (by unfold scale; positivity)] at e
  have p : (0 : ℝ) < total s w := (show 0 < 1/8 * (scale I : ℝ) by
    unfold scale; positivity).trans e
  have ht : 0 < total s w := by exact_mod_cast p
  exact ht

/-- The subgroup has a positive sum of integral differences on the rounded space. -/
theorem no_probability {H : Subgroup Γ} (s : I → H)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (f : C(X,Rounded Γ I)) (he : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hin : ∀ x, f x ∈ closure (encode '' {u | Good (fun i => (s i : Γ)) 1 u})) :
    ¬HasInvariantProbability H X := by
  let _ : ContinuousConstSMul H X := ⟨fun h => continuous_const_smul (h : Γ)⟩
  let a (i : I) : C(X,ℤ) := ⟨fun x => (f x 1 i).val,
    ((continuous_of_discreteTopology (f := fun b : Alphabet I => ((b i).val : ℤ))).comp
      (Field.at_site 1)).comp f.continuous⟩
  apply no_probability_of_positive (f := ∑ i, (a i - pull (s i) (a i)))
    ((differences H X).sum_mem (fun i _ => sub_pull_mem _ _))
  intro x
  apply (positive _ (hin x)).trans_eq
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ((f x 1 i).val : ℤ) - (f ((s i : Γ) • x) 1 i).val
  rw [he]
  change _ = ((f x 1 i).val : ℤ) - (f x ((s i : Γ)⁻¹ * 1) i).val
  rw [mul_one]

end Paper6.Base
