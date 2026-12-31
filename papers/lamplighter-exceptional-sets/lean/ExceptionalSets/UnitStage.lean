import ExceptionalSets.UnitTail

/-! # §5. Finite Borel classes on all of the p-adic integers -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets.UnitShift
variable {p : ℕ} [hp : Fact p.Prime]
local instance : MeasurableSpace ℤ_[p] := borel _
local instance : BorelSpace ℤ_[p] := ⟨rfl⟩

def integers (p : ℕ) [Fact p.Prime] : Set ℤ_[p] := range (Int.cast : ℤ → ℤ_[p])
def segment (p : ℕ) [Fact p.Prime] (n : ℕ) : Set ℤ_[p] :=
  (Int.cast : ℤ → ℤ_[p]) '' Icc (-(n:ℤ)) n

theorem segment_sub (n : ℕ) : segment p n ⊆ integers p := image_subset_range _ _

theorem segment_finite (n : ℕ) : (segment p n).Finite := (finite_Icc _ _).image _

theorem segment_mono {n m : ℕ} (e : n ≤ m) : segment p n ⊆ segment p m :=
  image_mono (Icc_subset_Icc (neg_le_neg (by exact_mod_cast e)) (by exact_mod_cast e))

theorem integral_step (x : ℤ_[p]) : x + 1 ∈ integers p ↔ x ∈ integers p := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i-1,by rw [Int.cast_sub,Int.cast_one,e,add_sub_cancel_right]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,by rw [Int.cast_add,Int.cast_one]⟩

/-- Outside the embedded integers, equality of tails. On them the block
[-n,n] is joined and all other points are singletons. -/
def stage (p : ℕ) [Fact p.Prime] (n : ℕ) : Setoid ℤ_[p] where
  r x y := x = y ∨ (x ∈ segment p n ∧ y ∈ segment p n) ∨
    (x ∉ integers p ∧ y ∉ integers p ∧ tail n x = tail n y)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro x y (e|⟨a,b⟩|⟨a,b,h⟩)
      · exact .inl e.symm
      · exact .inr (.inl ⟨b,a⟩)
      · exact .inr (.inr ⟨b,a,h.symm⟩)
    · rintro x y z (rfl|⟨a,b⟩|⟨a,b,h⟩) yz
      · exact yz
      · rcases yz with rfl|⟨_,c⟩|⟨d,_⟩
        · exact .inr (.inl ⟨a,b⟩)
        · exact .inr (.inl ⟨a,c⟩)
        · exact False.elim (d (segment_sub n b))
      · rcases yz with rfl|⟨d,_⟩|⟨_,c,k⟩
        · exact .inr (.inr ⟨a,b,h⟩)
        · exact False.elim (b (segment_sub n d))
        · exact .inr (.inr ⟨a,c,h.trans k⟩)

theorem stage_mono {n m : ℕ} (e : n ≤ m) (x y : ℤ_[p]) :
    (stage p n).r x y → (stage p m).r x y := by
  rintro (h|⟨a,b⟩|⟨a,b,h⟩)
  · exact .inl h
  · exact .inr (.inl ⟨segment_mono e a,segment_mono e b⟩)
  · exact .inr (.inr ⟨a,b,tail_coarser e h⟩)

theorem stage_finite (n : ℕ) (x : ℤ_[p]) : {y | (stage p n).r x y}.Finite := by
  let f (i : Fin (p^n)) := tail n x + (i.val : ℤ_[p])
  apply (((segment_finite n).union (finite_range f)).insert x).subset
  rintro y (rfl|⟨_,b⟩|⟨_,_,e⟩)
  · exact .inl rfl
  · exact .inr (.inl b)
  · refine .inr (.inr ⟨⟨low n y,low_lt n y⟩,?_⟩)
    change tail n x + low n y = y
    rw [e,tail,sub_add_cancel]

theorem stage_measurable (n : ℕ) :
    Measurable fun z : ℤ_[p] × ℤ_[p] => (stage p n).r z.1 z.2 := by
  have a : Measurable fun x : ℤ_[p] => x ∈ segment p n :=
    measurableSet_setOfPred.mp (segment_finite n).measurableSet
  have b : Measurable fun x : ℤ_[p] => x ∉ integers p :=
    measurableSet_setOfPred.mp (countable_range _).measurableSet.compl
  exact (measurable_fst.eq measurable_snd).or
    (((a.comp measurable_fst).and (a.comp measurable_snd)).or
      ((b.comp measurable_fst).and ((b.comp measurable_snd).and
        (((tail_measurable n).comp measurable_fst).eq ((tail_measurable n).comp measurable_snd)))))

theorem stage_step (n : ℕ) {x : ℤ_[p]} (h : x ∉ integers p) :
    (stage p n).r x (x+1) ↔ x ∉ ball n (-1) := by
  rw [← tail_step]
  constructor
  · rintro (e|⟨a,_⟩|⟨_,_,k⟩)
    · exact congrArg (tail n) e
    · exact False.elim (h (segment_sub n a))
    · exact k
  · exact fun eq => .inr (.inr ⟨h,mt (integral_step x).mp h,eq⟩)

theorem separate {x y : ℤ_[p]} (e : x ≠ y) : ∃ n, x ∉ ball n y := by
  obtain ⟨n,h⟩ := PadicInt.exists_pow_neg_lt p (dist_pos.mpr e)
  exact ⟨n,by rw [ball_closed,Metric.mem_closedBall]; exact h.not_ge⟩

theorem eventually_step (x : ℤ_[p]) : ∃ n, (stage p n).r x (x+1) := by
  by_cases h : x ∈ integers p
  · obtain ⟨k,rfl⟩ := h
    obtain ⟨n,g⟩ := exists_nat_ge (|k| + 1)
    refine ⟨n,.inr (.inl ⟨⟨k,?_,rfl⟩,⟨k+1,?_,by rw [Int.cast_add,Int.cast_one]⟩⟩)⟩
    · exact ⟨by linarith [neg_le_abs k],by linarith [le_abs_self k]⟩
    · exact ⟨by linarith [neg_le_abs k],by linarith [le_abs_self k]⟩
  · have e : x ≠ -1 := fun eq => h ⟨-1,by rw [Int.cast_neg,Int.cast_one,eq]⟩
    obtain ⟨n,hn⟩ := separate e
    exact ⟨n,(stage_step n h).mpr hn⟩

/-- The union is the full orbit relation for x ↦ x + 1. -/
theorem stage_union (x y : ℤ_[p]) :
    (∃ n, (stage p n).r x y) ↔ ∃ z : ℤ, y = x + z := by
  constructor
  · rintro ⟨n,rfl|⟨⟨i,_,rfl⟩,⟨j,_,rfl⟩⟩|⟨_,_,e⟩⟩
    · exact ⟨0,by simp⟩
    · exact ⟨j-i,by rw [Int.cast_sub,add_sub_cancel]⟩
    · refine ⟨(low n y : ℤ) - low n x,?_⟩
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      unfold tail at e
      linear_combination -e
  · rintro ⟨z,rfl⟩
    induction z using Int.induction_on with
    | zero =>
      rw [Int.cast_zero,add_zero]
      exact ⟨0,(stage p 0).refl _⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨m,k⟩ := eventually_step (x+(↑(i:ℤ):ℤ_[p]))
      rw [Int.cast_add,Int.cast_one,← add_assoc]
      exact ⟨max n m,(stage p _).trans (stage_mono (le_max_left n m) _ _ h)
        (stage_mono (le_max_right n m) _ _ k)⟩
    | pred i ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨m,k⟩ := eventually_step (x+(↑(-(i:ℤ)):ℤ_[p])-1)
      rw [sub_add_cancel] at k
      rw [Int.cast_sub,Int.cast_one,← add_sub_assoc]
      exact ⟨max n m,(stage p _).trans (stage_mono (le_max_left n m) _ _ h)
        (stage_mono (le_max_right n m) _ _ ((stage p m).symm k))⟩

end ExceptionalSets.UnitShift
