import OccasionalBounds.Application
import OccasionalBounds.Interpretation
import OccasionalBounds.Folner
import OccasionalBounds.Uniform

/-! # Axiom reports and tests of the hypotheses and sharp distinctions -/

#print axioms OccasionalBounds.Uniformization.decompose
#print axioms OccasionalBounds.CountableBorel.listed
#print axioms OccasionalBounds.comparison_of_countableBorel
#print axioms OccasionalBounds.theoremA
#print axioms OccasionalBounds.theoremB
#print axioms OccasionalBounds.theoremB_balls
#print axioms OccasionalBounds.theoremB_increasing
#print axioms OccasionalBounds.corollary1
#print axioms OccasionalBounds.comparison
#print axioms OccasionalBounds.corollary3
#print axioms OccasionalBounds.Stage.pick
#print axioms OccasionalBounds.Stage.keep
#print axioms OccasionalBounds.Stage.finite
#print axioms OccasionalBounds.Stage.borel
#print axioms OccasionalBounds.Method.product
#print axioms OccasionalBounds.Method.collision
#print axioms OccasionalBounds.J.eventually
#print axioms OccasionalBounds.product_listed
#print axioms OccasionalBounds.onDomain_sat_iff
#print axioms OccasionalBounds.few_iff_encard
#print axioms OccasionalBounds.Paths.Reach.minimum
#print axioms OccasionalBounds.Paths.Reach.paths_finite
#print axioms OccasionalBounds.Listing.geometry
#print axioms OccasionalBounds.increasing_product
#print axioms OccasionalBounds.finite_product
#print axioms OccasionalBounds.ball_product
#print axioms OccasionalBounds.Geometry.diameter
#print axioms OccasionalBounds.bound_overlap
#print axioms OccasionalBounds.rightReiter_iff
#print axioms OccasionalBounds.orbit_geometry
#print axioms OccasionalBounds.Sample.maximal
#print axioms OccasionalBounds.Sample.measurable_pick
#print axioms OccasionalBounds.Sample.heavy
#print axioms OccasionalBounds.RightReiter.orbit_liminf
#print axioms OccasionalBounds.cover_pieces
#print axioms OccasionalBounds.pullback_hyperfinite
#print axioms OccasionalBounds.piece_product
#print axioms OccasionalBounds.listed_of_cover
#print axioms OccasionalBounds.IncreasingUnion.listed
#print axioms OccasionalBounds.Geometry.listed

#print axioms OccasionalBounds.Waiting.level_nonempty
#print axioms OccasionalBounds.Waiting.digitMax_attained
#print axioms OccasionalBounds.Waiting.measurable_level
#print axioms OccasionalBounds.Waiting.measurable_digitMax
#print axioms OccasionalBounds.Waiting.branch
#print axioms OccasionalBounds.Waiting.measurable_diagonal
#print axioms OccasionalBounds.lemma2
#print axioms OccasionalBounds.isSigmaCompact_eventuallyLE
#print axioms OccasionalBounds.multiples_escape
#print axioms OccasionalBounds.multiples_escape_sigmaCompact

section WaitingChecks

open Filter

-- Zero thresholds and the empty past are allowed in Lemma 2.
example : ∃ L : ℕ → ℕ → ℕ, Measurable L ∧ ∀ x (v : ℕ → ℕ),
    (¬ ∀ᶠ n in atTop, v n ≤ L x n) → ∃ᶠ n in atTop, 0 < v n :=
  OccasionalBounds.lemma2 (fun _ _ => 0) (fun _ => measurable_const)

-- Even for zero thresholds, occasional success cannot imply eventual success.
example (l : ℕ → ℕ) : ∃ v : ℕ → ℕ, (¬ ∀ᶠ n in atTop, v n ≤ l n) ∧
    ¬ ∀ᶠ n in atTop, 0 < v n := by
  let v (n : ℕ) := if n % 2 = 0 then l n + 1 else 0
  refine ⟨v, ?_, ?_⟩
  · intro h
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    have he := hm (2 * m) (by omega)
    simp [v] at he
  · intro h
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    have ho := hm (2 * m + 1) (by omega)
    simp [v] at ho

-- The Section 6 sequences escape every proposed eventual bound.
example (l : ℕ → ℕ) :
    ∃ v : ℕ → ℕ, (∀ n, 2 ^ (n + 1) ∣ v n) ∧ ¬ ∀ᶠ n in atTop, v n ≤ l n :=
  OccasionalBounds.multiples_escape_sigmaCompact
    (OccasionalBounds.isSigmaCompact_eventuallyLE l)

end WaitingChecks

#print axioms OccasionalBounds.FiniteIndex.measurable_keep
#print axioms OccasionalBounds.FiniteIndex.reps_unique
#print axioms OccasionalBounds.FiniteIndex.reps_cover
#print axioms OccasionalBounds.FiniteIndex.reps_finite
#print axioms OccasionalBounds.FiniteIndex.layer_finite
#print axioms OccasionalBounds.FiniteIndex.measurable_eq
#print axioms OccasionalBounds.FiniteIndex.layer_next
#print axioms OccasionalBounds.FiniteIndex.eventually_subset
#print axioms OccasionalBounds.finiteIndex

section IndexChecks

open OccasionalBounds

-- A successful point covers the two-point class with two singleton subclasses.
example : OnDomain (⊤ : Setoid Bool) (Sat ⊤ (fun x => x = true)) := by
  let D : Listing (⊤ : Setoid Bool) := {
    atIndex := fun x n => if n = 0 then x else decide (n = 1)
    first := fun x => by simp
    borel := fun _ => measurable_of_countable _
    range_eq := by
      intro x
      ext y
      constructor
      · exact fun _ => trivial
      · intro _
        cases y
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩ }
  let H : Chain Bool := ⟨fun _ => discrete Bool, fun _ _ _ h => h⟩
  refine finiteIndex D H (fun _ _ _ _ => trivial) _ (measurable_of_countable _) ?_
  intro _ _
  refine ⟨2, fun z _ => ?_⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt z (by decide)
  exact ⟨i, j, hij, 0, he⟩

-- Without finite index the formula itself can give an infinite layer.
example : ∃ (D : Listing (⊤ : Setoid ℕ)) (H : Chain ℕ),
    (FiniteIndex.layer D H 0 0).Infinite := by
  let D : Listing (⊤ : Setoid ℕ) := {
    atIndex := fun x n => Nat.casesOn n x (fun k => k)
    first := fun _ => rfl
    borel := fun _ => measurable_of_countable _
    range_eq := by
      intro x
      ext y
      exact ⟨fun _ => trivial, fun _ => ⟨y + 1, rfl⟩⟩ }
  let H : Chain ℕ := ⟨fun _ => discrete ℕ, fun _ _ _ h => h⟩
  refine ⟨D, H, Set.infinite_univ.mono fun y _ => ?_⟩
  obtain ⟨a, ha, _, h⟩ := FiniteIndex.reps_cover D H (x := 0) (y := y) trivial
  exact ⟨a, ha, h⟩

end IndexChecks

#print axioms OccasionalBounds.Maxima.measurable_values
#print axioms OccasionalBounds.Maxima.bound_coherent
#print axioms OccasionalBounds.strictBound
#print axioms OccasionalBounds.strictListBound
#print axioms OccasionalBounds.hyperfinite_nonDomination
#print axioms OccasionalBounds.hyperfinite_bounded
#print axioms OccasionalBounds.bounded_nonDomination
#print axioms OccasionalBounds.Graph.restrict
#print axioms OccasionalBounds.of_product
#print axioms OccasionalBounds.local_of_product
#print axioms OccasionalBounds.nonDomination_iff
#print axioms OccasionalBounds.bounded_iff
#print axioms OccasionalBounds.hyperfinite_iff_bounded

section ConsequenceChecks

open OccasionalBounds Filter

-- A one-point base still has a nontrivial product. Exhaust eventual equality
-- with J to supply the product hypothesis independently of Theorem B.
example : LocalBound (⊤ : Setoid Unit) ∧ NonDomination (⊤ : Setoid Unit) ∧
    Bounded (⊤ : Setoid Unit) := by
  let D : Listing (⊤ : Setoid Unit) := {
    atIndex := fun x _ => x
    first := fun _ => rfl
    borel := fun _ => measurable_id
    range_eq := fun x => Set.ext fun y =>
      ⟨fun _ => trivial, fun _ => ⟨0, Subsingleton.elim x y⟩⟩ }
  let P (n : ℕ) : OccasionalBounds.Part (Unit × Seq) := {
    r := fun z w => J n z.2 w.2
    iseqv := ⟨fun _ => J.refl _ _, fun h => J.symm h, fun h k => J.trans h k⟩
    test := (J.test n).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    fin := fun z => (J.finite n z.2).preimage
      (f := Prod.snd) (fun _ _ _ _ e => Prod.ext (Subsingleton.elim _ _) e) }
  obtain ⟨R⟩ := product_listed D
  have hp : ProductBound (⊤ : Setoid Unit) := by
    refine ⟨fun _ _ => 0, measurable_const, R.some
      (p := fun _ z => Beats z.2 (fun _ => 0)) measurable_id
      (fun _ hg => Graph.measurable_beats (measurable_snd.comp hg) measurable_const),
      ⟨P, fun _ _ _ h => J.mono h (Nat.le_succ _)⟩, ?_⟩
    intro z _ w
    exact ⟨fun h => (J.eventually h.2).exists,
      fun ⟨n, hn⟩ => ⟨trivial, eventually_atTop.mpr ⟨n, fun _ hi => J.tail hn hi⟩⟩⟩
  have hf : Hyperfinite (⊤ : Setoid Unit) :=
    ⟨⟨fun _ => discrete Unit, fun _ _ _ h => h⟩, fun x y =>
      ⟨fun _ => ⟨0, Subsingleton.elim x y⟩, fun _ => trivial⟩⟩
  have hn := (nonDomination_iff D hp).mp hf
  exact ⟨local_of_product D hp, hn, (bounded_iff D hp).mpr hn⟩

-- Weak domination at every coordinate is insufficient for strict success.
example (v : Seq) : (∀ n, v n ≤ v n) ∧ ¬ Beats v v :=
  ⟨fun _ => le_rfl, fun h => h (Eventually.of_forall fun _ => le_rfl)⟩

end ConsequenceChecks


open OccasionalBounds Set
open scoped Classical
noncomputable section
namespace GlueProbe
#print axioms glue
#print axioms Gluing.Choice.active_card

def E : Setoid ℕ := Setoid.ker fun _ => ()
def Y (i x : ℕ) := x = i

private theorem one (i : ℕ) : IncreasingUnion (restrict E (Y i)) := by
  let K := restrict E (Y i)
  have id (x y) : K.r x y ↔ x = y := by
    constructor
    · rintro ⟨_, he | ⟨hx, hy⟩⟩
      · exact he
      exact Eq.trans hx (Eq.symm hy)
    · rintro rfl
      exact K.refl _
  refine ⟨fun _ => K, ?_, fun _ _ _ h => h, fun _ _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩
  intro _
  let H : Chain ℕ := ⟨fun _ => discrete ℕ, fun _ _ _ h => h⟩
  exact ⟨H, fun x y => ⟨fun h => ⟨0, (id x y).mp h⟩, fun ⟨_, h⟩ => (id x y).mpr h⟩⟩

/-- One infinite orbit covered by singletons. Every listed map is a permutation.
Without truncation the map to the first piece has an infinite fiber. -/
example : ProductConclusion E ∧
    ∃ (D : Listing E) (A : Gluing.Choice D Y) (z : ℕ × OccasionalBounds.Seq),
      (∀ n, {b | A.addr b.1 < n ∧ A.send b = z}.encard ≤ ↑n) ∧
      {b | A.send b = z}.Infinite := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  let u : ℕ → Equiv.Perm ℕ
    | 0 => 1
    | n+1 => Equiv.swap (e n).1 (e n).2
  let D : Listing E := {
    atIndex := fun x n => u n x
    first := fun _ => rfl
    borel := fun _ => measurable_of_countable _
    range_eq := by
      intro x
      ext y
      constructor
      · exact fun _ => rfl
      · intro _
        obtain ⟨i, hi⟩ := he (x, y)
        exact ⟨i+1, by simp [u, hi]⟩ }
  have fib (i y) : {x | D.atIndex x i = y}.Finite :=
    (Set.finite_singleton y).preimage (u i).injective.injOn
  have m (i) : Measurable (Y i) := measurable_of_countable _
  have pieces (i) := increasing_product (D.restrictTo _ (m i)) (one i)
  refine ⟨glue D fib Y m (fun x => ⟨x, rfl⟩) pieces, ?_⟩
  obtain ⟨A⟩ := Gluing.assign D Y m (fun x => ⟨x, rfl⟩)
  let z : ℕ × OccasionalBounds.Seq := (A.piece 0, fun _ => 0)
  refine ⟨D, A, z, fun n => A.active_card (fun i => (u i).injective) n z, ?_⟩
  intro h
  have f : (Set.univ : Set ℕ).Finite := by
    refine (h.image Prod.fst).subset ?_
    intro n _
    have h₁ : A.point n = A.piece n := A.hit _
    have h₂ : A.piece n = A.piece 0 := A.same rfl
    exact ⟨(n, fun _ => 0), Prod.ext (h₁.trans h₂) rfl, rfl⟩
  exact Set.infinite_univ f

end GlueProbe

open Set Filter OccasionalBounds
open scoped Classical

#print axioms trim
#print axioms ballCondition_of_local
#print axioms Sample.uniform_mass
#print axioms Sample.uniform_error
#print axioms RightFolner.reiter

namespace TrimChecks

def E : Setoid Bool where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

def D : Listing E where
  atIndex x n := if n = 0 then x else !x
  first x := by simp
  borel _ := measurable_of_countable _
  range_eq x := by
    ext y
    constructor
    · exact fun _ => trivial
    · intro _
      by_cases hx : x = y
      · exact ⟨0,hx⟩
      · exact ⟨1,by cases x <;> cases y <;> simp_all⟩

def B : Geometry E where
  W n x := {y | n = 0 → x = y}
  finite _ _ := Set.toFinite _
  borel _ := measurable_of_countable _
  sub _ _ _ _ := trivial
  large _ _ _ := (eventually_ge_atTop 1).mono fun _ hn he => by omega
  self _ _ _ := rfl
  zero _ _ h := h rfl
  symm h he := (h he).symm
  mono hn h he := h (by omega)
  triangle h h' he := (h (by omega)).trans (h' (by omega))

def all : OccasionalBounds.Part Bool where
  toSetoid := E
  test := measurable_of_countable _
  fin _ := Set.toFinite _

theorem hf : Hyperfinite E :=
  ⟨⟨fun _ => all, fun _ _ _ h => h⟩, fun _ _ => ⟨fun h => ⟨0,h⟩,fun _ => trivial⟩⟩

theorem ball : BallCondition B := by
  refine ballCondition_of_local D B 1 Nat.zero_lt_one ?_
  exact fun _ => ⟨E, fun _ _ h => h, hf, fun _ _ _ => ⟨0,1,by decide,trivial⟩⟩

example : ¬ ∃ H : Chain Bool, (∀ x y, E.r x y ↔ ∃ t, (H.stage t).r x y) ∧
    ∀ t x y, (H.stage t).r x y → y ∈ B.W 0 x := by
  rintro ⟨H,hH,h⟩
  obtain ⟨t,ht⟩ := (hH true false).mp trivial
  have bad := B.zero _ _ (h t _ _ ht)
  cases bad

end TrimChecks

namespace TrimChecks
open OccasionalBounds Filter

theorem inc : IncreasingUnion E :=
  ⟨fun _ => E,fun _ => hf,fun _ _ _ h => h,fun _ _ => ⟨fun h => ⟨0,h⟩,fun h => h.choose_spec⟩⟩

theorem subsets : FiniteSubsets E :=
  ⟨fun _ => all,fun _ _ _ h => h,fun _ => ⟨1,by decide,fun _ _ _ =>
    Eventually.of_forall fun _ _ _ => ⟨0,1,by decide,trivial⟩⟩⟩

example : ProductConclusion E := theoremB D.countableBorel (.inr (.inl subsets))
example : ProductConclusion E := theoremB_balls B ball
example : NonDomination E := (corollary1 inc).mp hf
example : LocalBound E := by
  obtain ⟨L,m,g,_⟩ := theoremA inc
  exact ⟨L,m,g⟩

example : ¬ Few all 0 {true} := by
  intro h
  obtain ⟨i,j,ne,_⟩ := h (fun _ => true) (fun _ => rfl)
  exact ne (Fin.ext (by omega))

end TrimChecks

section CaptureCheck
open OccasionalBounds Filter

-- A full application on a singleton, including the real liminf in (5).
example : ProductConclusion (⊤ : Setoid Unit) := by
  let E : Setoid Unit := ⊤
  let u := Sample.uniform ({1} : Finset Unit) (singleton_folner.nonempty 0)
  have hf : Hyperfinite E :=
    ⟨⟨fun _ => discrete Unit,fun _ _ _ h => h⟩,fun x y =>
      ⟨fun _ => ⟨0,Subsingleton.elim x y⟩,fun _ => trivial⟩⟩
  have act (g : Unit) : Measurable fun x : Unit => g • x := measurable_of_countable _
  have orb (x y) : E.r x y ↔ ∃ g : Unit, g • x = y :=
    ⟨fun _ => ⟨1,Subsingleton.elim ..⟩,fun _ => trivial⟩
  have cap : Capture (fun _ => u) E (fun _ => E) := by
    intro x
    refine ⟨x,trivial,0,?_⟩
    have val : u.peak E x = 1 := by
      unfold Sample.peak Sample.cell Sample.mass
      convert u.total using 1
      exact Finset.sum_congr rfl fun i _ => ite_eq_left (show E.r _ _ from trivial)
    simp [val]
  exact (corollary3 act orb singleton_folner.reiter (fun _ => E)
    (fun _ _ _ h => h) (fun _ => hf) cap).1

end CaptureCheck
