import RandomFinitePartitions.Thin
import RandomFinitePartitions.Rooted

/-! # §5. Finite optimization and the weaker probability convention -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}
    {E : Setoid X} {B : Geometry E}
namespace Rooted
variable (T : Rooted R)

open Fixed
include T in
theorem finite_upper [Nonempty X] (g : GraphBalls B R) (n : ℕ) :
    sSup (values (LocalParts B 1 (2^(n+1)))) ≤ 1 / 2^n := by
  let a : Source := { Ω := I, μ := volume }
  let P (u : I) := Setoid.ker (T.top n u)
  have m (x y) : Measurable fun u => P u x y := (T.test n x).eq (T.test n y)
  have cost (Y : Set X) : LocalParts B 1 (2^(n+1)) Y (1/2^n) := by
    refine ⟨by positivity,a,P,m,fun u x _ y _ => T.diameter g n u x y,?_⟩
    intro x _ y _ w
    obtain ⟨z,h,k⟩ := g.split 0 x y w
    obtain rfl := B.zero z y k
    rcases h with h|e
    · subst z
      change volume.real {u | T.top n u x ≠ T.top n u x} ≤ _
      simp
    exact (T.cuts _ _ e n).le
  let x := Classical.arbitrary X
  refine csSup_le ⟨_,{x},finite_singleton x,singleton_nonempty _,rfl⟩ ?_
  rintro _ ⟨Y,_,_,rfl⟩
  exact below (fun _ p => p.1) (cost Y)

abbrev Ω (X : Type) := Thin X × I

def law (X : Type) : Measure (Ω X) := (Thin.law X).prod volume

instance : IsProbabilityMeasure (law X) := by unfold law; infer_instance

def rel (n : ℕ) (s : Ω X) (x y : X) :=
  x = y ∨ x ∈ s.1.points ∧ y ∈ s.1.points ∧ T.top n s.2 x = T.top n s.2 y

def part (g : GraphBalls B R) (n : ℕ) (s : Ω X) : OccasionalBounds.Part X where
  r := T.rel n s
  iseqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (rfl|⟨a,b,k⟩)
      · exact .inl rfl
      · exact .inr ⟨b,a,k.symm⟩
    · rintro x y z (rfl|⟨a,b,k⟩) h
      · exact h
      rcases h with rfl|⟨_,c,t⟩
      · exact .inr ⟨a,b,k⟩
      · exact .inr ⟨a,c,k.trans t⟩
  test := by
    have c : {z : X × X | z.1 ∈ s.1.points ∧ z.2 ∈ s.1.points ∧
        T.top n s.2 z.1 = T.top n s.2 z.2}.Countable :=
      by
        apply (s.1.countable.prod s.1.countable).mono
        exact fun _ h => ⟨h.1,h.2.1⟩
    exact (measurable_fst.eq measurable_snd).or c.measurableSet.mem
  fin x := (B.finite (2^(n+1)) x).subset (by
    rintro y (rfl|⟨_,_,k⟩)
    · exact B.self _ _
    exact T.diameter g _ _ _ _ k)

theorem test_pair (n : ℕ) (x y : X) : Measurable fun s : Ω X => T.rel n s x y :=
  measurable_const.or (((Thin.test x).mem.comp measurable_fst).and
    (((Thin.test y).mem.comp measurable_fst).and
      (((T.test n x).eq (T.test n y)).comp measurable_snd)))

include T in
theorem weak (g : GraphBalls B R) :
    ∃ J : ℕ → Ω X → OccasionalBounds.Part X,
      (∀ n x y, Measurable fun s => (J n s).r x y) ∧
      (∀ n m, n ≤ m → ∀ s x y, (J n s).r x y → (J m s).r x y) ∧
      (∀ n s x y, (J n s).r x y → y ∈ B.W (2^(n+1)) x) ∧
      ∀ n x y, R x y → (law X).real {s | ¬ (J n s).r x y} = 1/2^n := by
  refine ⟨T.part g,T.test_pair,?_,?_,?_⟩
  · rintro n m l s x y (e|⟨a,b,k⟩)
    · exact .inl e
    exact .inr ⟨a,b,(T.nested n m l s.2 x).symm.trans
      ((congrArg (T.top m s.2) k).trans (T.nested n m l s.2 y))⟩
  · rintro n s x y (rfl|⟨_,_,k⟩)
    · exact B.self _ _
    · exact T.diameter g _ _ _ _ k
  intro n x y e
  have mp : MeasurePreserving Prod.fst (law X) (Thin.law X) := measurePreserving_fst
  have eq : {s | ¬ (T.part g n s).r x y} =ᵐ[law X]
      univ ×ˢ {u | T.top n u x ≠ T.top n u y} := by
    filter_upwards [mp.quasiMeasurePreserving.ae (Thin.almost x),
      mp.quasiMeasurePreserving.ae (Thin.almost y)] with s hx hy
    change (¬ T.rel n s x y) ↔ _ ∧ _
    change x ∈ s.1.points at hx
    change y ∈ s.1.points at hy
    by_cases z : x = y <;> simp [rel,hx,hy,z]
  rw [measureReal_congr eq,law,measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  exact T.cuts _ _ e n

end Rooted
end RandomFinitePartitions.Example
