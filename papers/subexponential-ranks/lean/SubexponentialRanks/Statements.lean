import SubexponentialRanks.Main
import SubexponentialRanks.TreeBound
import SubexponentialRanks.TwoLevels
import SubexponentialRanks.FreeAction

/-! # §§1, 5–7. Statements and immediate consequences -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
open Removal
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

/-- §5.1. Measurability, restriction and propagation in the chosen direction. -/
theorem lemma4 (G : LocallyFinite R) (A : Set X) (a : MeasurableSet A)
    (w : X → ℕ) (m : Measurable w) :
    Measurable (Pass R A w) ∧ (∀ D ⊆ A, ∀ x, Pass R A w x → Pass R D w x) ∧
    ∀ x ∈ A, ∀ y, R x y → Pass R A w x → Pass R A w y := by
  refine ⟨measurable_pass G a m,?_,fun _ b _ e => test_edge G e b⟩
  intro D t x h
  rw [success] at h ⊢
  exact fun ⟨i,k,b⟩ => h ⟨i,k,bad_mono G t b⟩

/-- §5.2. Simultaneous choice of a point and a set meeting every request. -/
theorem lemma5 {J : Type} [Countable J] {q : J → ℕ → Finset J → X → Prop}
    {F : O → X → J → Prop} {a}
    (m : ∀ j n U, Measurable (q j n U)) (h : Progress q a F) : Model q a :=
  bounded m h

/-- §5.2. All vertices have disappeared at a countable stage. -/
theorem lemma6 (G : LocallyFinite R) (F : LocallyFinite (flip R)) (w : ℕ → X → ℕ)
    (m : ∀ i, Measurable (w i)) (h : TestsFor R w) :
    ∃ i : O, i < ω₁ ∧ K R w i = ∅ :=
  extinction w G F m h (K R w) (decrease R w) (below R w)

/-- §1. A sufficient condition counting even the paths with no infinite extension.
The constant cost zero passes at every point of every subset. -/
theorem all_paths (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x)
    (h : ∀ x, Slow fun n => (walks R n x).ncard) : ∃ u, Ranks R u := by
  have f (n) (x) : (walks R n x).Finite := by
    induction n generalizing x with
    | zero => exact finite_singleton _
    | succ n ih => exact ((G.finite x).biUnion fun y _ => ih y).image _
  refine theoremA_ca G F acyclic ⟨fun _ _ => 0,fun _ => measurable_const,?_⟩
  rintro A ⟨x,hx⟩ _
  refine ⟨x,hx,0,.inl fun i _ => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h x)
  · intro n
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)
  intro n
  refine rate_mono n (ncard_le_ncard_of_injOn List.ofFn ?_ List.ofFn_injective.injOn (f n x))
  rintro v ⟨z,rfl,r,_,t⟩
  rw [show v = fun j => z j.val from funext t]
  exact segment_walk r n

/-- Lemma 8 on the interval shift. The binary factor has its own two conclusions. -/
theorem lemma8 :
    Gap Shift.μ (fun b => Shift.T b) ∧
    (∀ u, Measurable u → 1/30 < delta Shift.μ (fun b => Shift.T b) u) ∧
    Gap Shift.Binary.ρ Shift.Binary.Tb ∧
    (∀ u, Measurable u → 1/30 < delta Shift.Binary.ρ Shift.Binary.Tb u) :=
  ⟨Shift.lemma8,fun _ m => lemma8_consequence Shift.pres Shift.lemma8 m,Shift.Binary.binary_gap,
    fun _ m => Shift.Binary.quantitative m⟩

/-- §6.3. Existential graph formulation with the sharp path count. -/
theorem theoremB (k : ℕ) (p : 0 < k) :
    ∃ R : Shift.space → Shift.space → Prop,
      LocallyFinite R ∧ LocallyFinite (flip R) ∧
      (∀ x, {y | R x y}.ncard ≤ 2 ∧ {y | R y x}.ncard ≤ 2) ∧
      (∀ x, ¬ Relation.TransGen R x x) ∧ (¬ ∃ u, Ranks R u) ∧
      ∀ n x, (walks R n x).ncard ≤ 2^((n+k-1)/k) ∧
        (walks (flip R) n x).ncard ≤ 2^((n+k-1)/k) := by
  obtain ⟨a,b,c,d,e,h⟩ := Shift.theoremB k p
  exact ⟨_,⟨a,fun x => (b x).1⟩,⟨a.comp measurable_swap,fun x => (c x).1⟩,
    fun x => ⟨(b x).2,(c x).2⟩,d,e,h⟩

/-- Finite increasing Borel equivalences covering all edges. -/
def Covered (R : X → X → Prop) :=
  ∃ E : ℕ → Setoid X, (∀ n, Measurable fun z : X × X => (E n).r z.1 z.2) ∧
      (∀ n x, {y | (E n).r x y}.Finite) ∧
      (∀ i j, i ≤ j → ∀ x y, (E i).r x y → (E j).r x y) ∧
      ∀ x y, R x y → ∃ n, (E n).r x y

omit [StandardBorelSpace X] in
/-- §7.2. The relaxation in which only edges have to be covered suffices. -/
theorem hyperfinite_cover
    (E : ℕ → Setoid X) (m : ∀ n, Measurable fun z : X × X => (E n).r z.1 z.2)
    (f : ∀ n x, {y | (E n).r x y}.Finite)
    (inc : ∀ i j, i ≤ j → ∀ x y, (E i).r x y → (E j).r x y)
    (eq : ∀ x y, Relation.ReflTransGen (Adj R) x y ↔ ∃ n, (E n).r x y) :
    Covered R := ⟨E,m,f,inc,fun x y e => (eq x y).mp (.single (.inl e))⟩

/-- §7.2. The positive and negative assertions together. -/
theorem proposition10 (G : LocallyFinite R) (ac : ∀ x, ¬ Relation.TransGen R x x) :
    (Covered R → ∃ u, Ranks R u) ∧
    ∃ S : Shift.W → Shift.W → Prop, LocallyFinite S ∧ LocallyFinite (flip S) ∧
      (∀ x, ¬ Relation.TransGen S x x) ∧
      (∀ x y z, S x y → ¬ S y z) ∧ (∃ u, Ranks S u) ∧ ¬ Covered S := by
  constructor
  · rintro ⟨E,m,f,i,c⟩
    refine proposition10_forward G ?_ E m f i c
    intro z r
    have step (i k) : Relation.TransGen R (z i) (z (i+k+1)) := by
      induction k with
      | zero => exact .single (r i)
      | succ k ih => exact ih.tail (r _)
    have ne (i j) (h : i < j) : z i ≠ z j := by
      intro e
      have q := step i (j-i-1)
      rw [show i+(j-i-1)+1 = j by omega,e] at q
      exact ac _ q
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm) (le_of_not_gt fun h => ne _ _ h e)
  obtain ⟨q,h,t⟩ := Shift.proposition10_counterexample
  refine ⟨_,Shift.cross_local.1,Shift.cross_local.2,?_,q,h,t⟩
  intro x e
  have ends {x y} (u : Relation.TransGen Shift.cross x y) : x.2 = false ∧ y.2 = true := by
    induction u with
    | single a => exact ⟨a.1,a.2.1⟩
    | tail _ a ih => exact ⟨ih.1,a.2.1⟩
  exact (by decide : false ≠ true) ((ends e).1.symm.trans (ends e).2)

end SubexponentialRanks
