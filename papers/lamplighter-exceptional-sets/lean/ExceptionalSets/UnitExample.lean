import ExceptionalSets.UnitStage

/-! # §5. The identity multiplier and its singleton exceptional set -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets.UnitShift
variable {p : ℕ} [hp : Fact p.Prime]
local instance : MeasurableSpace ℤ_[p] := borel _
local instance : BorelSpace ℤ_[p] := ⟨rfl⟩

theorem outside : ∀ᶠ x : ℤ_[p] in residual ℤ_[p], x ∉ integers p := by
  have avoid (z : ℤ_[p]) : ∀ᶠ x : ℤ_[p] in residual ℤ_[p], x ≠ z := by
    change {z}ᶜ ∈ residual ℤ_[p]
    apply residual_of_dense_open isClosed_singleton.isOpen_compl
    apply dense_iff_inter_open.mpr
    rintro U op ⟨x,hx⟩
    by_cases e : x = z
    · subst z
      obtain ⟨n,s⟩ := ball_basis (op.mem_nhds hx)
      refine ⟨chart x n 1,s (chart_mem _ _ _),?_⟩
      change x + (p:ℤ_[p])^n * 1 ≠ x
      simpa only [mul_one,ne_eq,add_eq_left] using scale_ne p n
    · exact ⟨x,hx,e⟩
  have v : ∀ᶠ x : ℤ_[p] in residual ℤ_[p], ∀ z : ℤ, x ≠ z :=
    eventually_countable_forall.mpr fun z => avoid z
  filter_upwards [v] with x hx
  rintro ⟨i,e⟩
  exact hx i e.symm

def exhaustion (p : ℕ) [Fact p.Prime] :
    Exhaustion (generators (1 : ℤ_[p]ˣ)) univ where
  domain := MeasurableSet.univ
  large := univ_mem
  inv _ _ := mem_univ _
  H n := Setoid.comap Subtype.val (stage p n)
  finite n x := (stage_finite n x.val).preimage Subtype.val_injective.injOn
  borelGraph n := (stage_measurable n).comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd))
  inc e x y := stage_mono e x.val y.val
  hit b x := by
    change ∃ n, (stage p n).r x.val (generators 1 b x.val)
    cases b
    · rw [(generators_apply _ _).1,Units.val_one,one_mul]
      exact ⟨0,(stage p 0).refl _⟩
    · rw [(generators_apply _ _).2,Units.val_one,one_mul]
      exact eventually_step _

theorem union_orbits (x y : (univ : Set ℤ_[p])) :
    (∃ n, ((exhaustion p).H n).r x y) ↔ ∃ z : ℤ, y.val = x.val + z :=
  stage_union x.val y.val

theorem late (n : ℕ) {x : ℤ_[p]} (hx : x ∉ integers p) :
    n < (exhaustion p).wait ⟨x,mem_univ _⟩ ↔ x ∈ ball n (-1) := by
  rw [← not_le, Exhaustion.wait_le]
  suffices (exhaustion p).joined n ⟨x,mem_univ _⟩ ↔ (stage p n).r x (x+1) by
    rw [this,stage_step n hx,not_not]
  change (∀ b, (stage p n).r x (generators 1 b x)) ↔ _
  constructor
  · intro h
    simpa only [(generators_apply _ _).2,Units.val_one,one_mul] using h true
  · rintro h (_|_)
    · rw [(generators_apply _ _).1,Units.val_one,one_mul]
    · rw [(generators_apply _ _).2,Units.val_one,one_mul]
      exact h

theorem exceptional : (exhaustion p).stages.F = {(-1:ℤ_[p])} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro h
    by_contra e
    obtain ⟨n,miss⟩ := separate e
    apply h
    refine ⟨ball n x,ball_open _ _,rfl,n,?_⟩
    filter_upwards [outside] with y hy inside
    apply ((exhaustion p).extended_iff ⟨y,mem_univ _⟩ n).mpr
    rw [← not_lt,late n hy]
    intro m
    apply miss
    rw [← same_ball m,same_ball inside]
    exact rfl
  · rintro rfl ⟨U,op,mem,m,good⟩
    have a := (dense_of_mem_residual (good.and outside)).exists_mem_open
      (op.inter (ball_open m (-1))) ⟨-1,mem,rfl⟩
    obtain ⟨y,⟨ok,hy⟩,hu,inside⟩ := a
    exact ((late m hy).mpr inside).not_ge
      (((exhaustion p).extended_iff ⟨y,mem_univ _⟩ m).mp (ok hu))

theorem wait_minus_one : (exhaustion p).wait ⟨-1,mem_univ _⟩ ≤ 1 := by
  rw [Exhaustion.wait_le]
  change ∀ b, (stage p 1).r (-1) (generators 1 b (-1))
  rintro (_|_)
  · rw [(generators_apply _ _).1,Units.val_one,one_mul]
  · rw [(generators_apply _ _).2,Units.val_one,one_mul,neg_add_cancel]
    exact .inr (.inl ⟨⟨-1,by simp,by simp⟩,⟨0,by simp,by simp⟩⟩)

#print axioms union_orbits
#print axioms late
#print axioms exceptional
#print axioms wait_minus_one
end ExceptionalSets.UnitShift
