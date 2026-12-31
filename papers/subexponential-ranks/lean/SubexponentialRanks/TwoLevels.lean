import SubexponentialRanks.Sharpness
import SubexponentialRanks.Rates

/-! # §§6.3 and 7.2. Every positive rate and the converse in Proposition 10 -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

open Subdivision

/-- An arbitrarily small positive upper growth rate still permits failure of ranks,
even for the zero cost simultaneously on all subsets and in both directions. -/
theorem sharpness {δ : ℝ} (h : 0 < δ) : ∃ K, 0 < K ∧ (¬ ∃ u, Ranks (graph K) u) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set space) (i : ℕ) (x : space),
      Real.logb 2 (1+((prefixes (graph K) A (fun _ => 0) i n x).ncard:ℝ))/n < δ ∧
      Real.logb 2 (1+((prefixes (flip (graph K)) A (fun _ => 0) i n x).ncard:ℝ))/n < δ := by
  obtain ⟨K,k⟩ := exists_nat_gt (1/δ)
  have p : 0 < (K:ℝ) := lt_trans (by positivity) k
  have q : 1/(K:ℝ) < δ := by rw [div_lt_iff₀ p,mul_comm]; exact (div_lt_iff₀ h).mp k
  have a := Nat.cast_pos.mp p
  refine ⟨K,a,(theoremB K a).2.2.2.2.1,?_⟩
  filter_upwards [rate (forward T K) a q,rate (reverse T K) a q] with n f r A i x
  exact ⟨f _ _ _ _,r _ _ _ _⟩

abbrev W := Shift.V × Bool

def cross (x y : W) := x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 ∨ base T x.1 y.1)

theorem cross_local : LocallyFinite cross ∧ LocallyFinite (flip cross) := by
  have m : Measurable fun z : W × W => cross z.1 z.2 :=
    (measurable_fst.snd.eq measurable_const).and
      ((measurable_snd.snd.eq measurable_const).and
      ((measurable_snd.fst.eq measurable_fst.fst).or
        (base_local.test.comp (measurable_fst.fst.prodMk measurable_snd.fst))))
  refine ⟨⟨m,?_⟩,⟨m.comp measurable_swap,?_⟩⟩
  · intro x
    refine ((finite_range (fun i => (T i x.1,true))).insert (x.1,true)).subset ?_
    rintro ⟨y,b⟩ ⟨_,rfl,h|⟨i,h⟩⟩
    · exact .inl (Prod.ext h rfl)
    · exact .inr ⟨i,Prod.ext h.symm rfl⟩
  intro x
  refine ((finite_range (fun i => ((T i).symm x.1,false))).insert (x.1,false)).subset ?_
  rintro ⟨y,b⟩ ⟨rfl,_,h|⟨i,h⟩⟩
  · exact .inl (Prod.ext h.symm rfl)
  · exact .inr ⟨i,Prod.ext ((T i).symm_apply_eq.mpr h) rfl⟩

theorem base_simple (z : ℕ → Shift.V) (r : Ray (base T) z) : Function.Injective z := by
  have step (i k) : Relation.TransGen (base T) (z i) (z (i+k+1)) := by
    induction k with
    | zero => exact .single (r i)
    | succ k ih => exact ih.tail (r _)
  have ne (i j) (h : i < j) : z i ≠ z j := by
    intro e
    have q := step i (j-i-1)
    rw [show i+(j-i-1)+1 = j by omega,e] at q
    exact no_cycle _ q
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm) (le_of_not_gt fun h => ne _ _ h e)

/-- Even covering just the directed edges by increasing finite Borel
equivalences is impossible. The restriction to level zero would give
eventual ranks for the unsubdivided free shift by Proposition 10 forward. -/
theorem proposition10_counterexample :
    (∀ x y z, cross x y → ¬ cross y z) ∧ (∃ u, Ranks cross u) ∧
    ¬ ∃ E : ℕ → Setoid W, (∀ n, Measurable fun z : W × W => (E n).r z.1 z.2) ∧
      (∀ n x, {y | (E n).r x y}.Finite) ∧
      (∀ i j, i ≤ j → ∀ x y, (E i).r x y → (E j).r x y) ∧
      ∀ x y, cross x y → ∃ n, (E n).r x y := by
  let f (b : Bool) : ℤ := if b then 1 else 0
  refine ⟨fun x y z h g => (by decide : true ≠ false) (h.2.1.symm.trans g.1),
    ⟨fun _ x => f x.2,fun _ => (measurable_of_countable f).comp measurable_snd,
    fun _ => (finite_range f).subset (range_subset_iff.mpr fun _ => mem_range_self _),
    fun x y e => Eventually.of_forall fun _ => by simp [e.1,e.2.1,f]⟩,?_⟩
  rintro ⟨E,m,fin,inc,cov⟩
  let a (x : Shift.V) := (x,false)
  have ma : Measurable a := measurable_id.prodMk measurable_const
  apply base_obstruction
  refine proposition10_forward base_local base_simple (fun n => Setoid.comap a (E n))
    (fun n => (m n).comp ((ma.comp measurable_fst).prodMk (ma.comp measurable_snd)))
    (fun n x => (fin n (a x)).preimage (show Function.Injective a from
      fun _ _ h => congrArg Prod.fst h).injOn)
    (fun i j l x y => inc i j l _ _) ?_
  intro x y e
  obtain ⟨i,b⟩ := cov (a x) (y,true) ⟨rfl,rfl,.inr e⟩
  obtain ⟨j,c⟩ := cov (a y) (y,true) ⟨rfl,rfl,.inl rfl⟩
  exact ⟨max i j,(E _).trans (inc i _ (le_max_left _ _) _ _ b)
    ((E _).symm (inc j _ (le_max_right _ _) _ _ c))⟩

#print axioms proposition10_counterexample
#print axioms sharpness

end SubexponentialRanks.Shift
