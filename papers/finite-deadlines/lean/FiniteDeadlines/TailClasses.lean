import FiniteDeadlines.Coordinates

/-! # §4.2. Invariant thresholds, running bounds and tail relations -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

structure Data (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  B : Balls G
  μ : ℕ → X → Sample G
  weights : ∀ n, Coordinates (μ n)
  common : ∀ ⦃x y⦄, orbitRel G X x y → ∀ᶠ n in atTop, μ n x = μ n y
  reiter : ∀ x, Reiter fun n => μ n x
  P : ℕ → Setoid X
  graph : ∀ i, Measurable fun z : X × X => P i z.1 z.2
  b : ℕ → ℕ
  size : ∀ i x, (cell (P i) x).encard ≤ ↑(b i)
  t : ℕ → X → ℕ
  mt : ∀ n, Measurable (t n)
  agree : Agrees G t
  d : X → ℕ
  md : Measurable d
  fixed : ∀ ⦃x y⦄, orbitRel G X x y → d x = d y
  success : ∀ x, ∀ᶠ n in atTop, 2 / ((d x : ℝ)+2) ≤ (μ n x).M (P (t n x)) x

namespace Data
variable (D : Data G X)

def c (n : ℕ) (x : X) := D.b (D.t n x) * (D.μ n x).support.card
def q := envelope D.c

theorem q_pos (n : ℕ) (x : X) : 1 ≤ D.q n x :=
  (Nat.succ_le_succ (Nat.zero_le n)).trans (le_max_left _ _)

theorem q_ge (n : ℕ) (x : X) : D.c n x ≤ D.q n x :=
  (le_running D.c le_rfl x).trans (le_max_right _ _)

theorem mq [Countable G] (n : ℕ) : Measurable (D.q n) := by
  have mc (i) : Measurable (D.c i) :=
    (measurable_of_countable (fun z : ℕ × ℕ => D.b z.1 * z.2)).comp
      ((D.mt i).prodMk (D.weights i).card)
  exact (measurable_of_countable (fun a => max (n+1) a)).comp (running_measurable mc n)

theorem q_agree : Agrees G D.q := by
  apply envelope_agrees
  intro x y e
  obtain ⟨n,hn⟩ := D.agree e
  obtain ⟨j,hj⟩ := eventually_atTop.1 (D.common e)
  exact ⟨n+j,fun i hi => by rw [c,c,hn i (by omega),hj i (by omega)]⟩

def Y (m : ℕ) (x : X) := ∀ n ≥ m, 2 / ((D.d x : ℝ)+2) ≤ (D.μ n x).M (D.P (D.t n x)) x

def E (m : ℕ) : Setoid X where
  r x y := orbitRel G X x y ∧ (x = y ∨ (D.Y m x ∧ D.Y m y)) ∧
    ∀ n ≥ m, D.t n x = D.t n y ∧ D.q n x = D.q n y ∧ D.μ n x = D.μ n y
  iseqv := by
    refine ⟨fun x => ⟨(orbitRel G X).refl x,.inl rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_⟩
    · rintro x y ⟨o,h,e⟩
      exact ⟨(orbitRel G X).symm o,h.imp Eq.symm And.symm,fun n hn =>
        ⟨(e n hn).1.symm,(e n hn).2.1.symm,(e n hn).2.2.symm⟩⟩
    · rintro x y z ⟨o,h,e⟩ ⟨o',h',e'⟩
      refine ⟨(orbitRel G X).trans o o',?_,fun n hn =>
        ⟨(e n hn).1.trans (e' n hn).1,(e n hn).2.1.trans (e' n hn).2.1,
          (e n hn).2.2.trans (e' n hn).2.2⟩⟩
      rcases h with rfl | h
      · exact h'
      rcases h' with rfl | h'
      · exact .inr h
      exact .inr ⟨h.1,h'.2⟩

theorem inc {i j : ℕ} (le : i ≤ j) {x y : X} (e : D.E i x y) : D.E j x y :=
  ⟨e.1,e.2.1.imp id fun h => ⟨fun n hn => h.1 n (le.trans hn),fun n hn =>
    h.2 n (le.trans hn)⟩,fun n hn => e.2.2 n (le.trans hn)⟩

theorem reaches {x y : X} (o : orbitRel G X x y) : ∃ m, D.E m x y := by
  obtain ⟨a,ha⟩ := D.agree o
  obtain ⟨b,hb⟩ := D.q_agree o
  obtain ⟨u,hu⟩ := eventually_atTop.1 (D.success x)
  obtain ⟨v,hv⟩ := eventually_atTop.1 (D.success y)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (D.common o)
  exact ⟨a+b+u+v+j,o,.inr ⟨fun n hn => hu n (by omega),fun n hn => hv n (by omega)⟩,
    fun n hn => ⟨ha n (by omega),hb n (by omega),hj n (by omega)⟩⟩

variable [MeasurableConstSMul G X] [Countable G]

theorem y_test (m : ℕ) : Measurable (D.Y m) :=
  Measurable.forall fun n => measurable_const.imp
    (((measurable_of_countable (fun a : ℕ => 2/((a:ℝ)+2))).comp D.md).le'
      (vary (D.mt n) (f := fun i x => (D.μ n x).M (D.P i) x)
        fun i => (D.weights n).maximum (D.graph i) measurable_id))

variable [StandardBorelSpace X]

theorem test (m : ℕ) : Measurable fun z : X × X => D.E m z.1 z.2 := by
  have ho : Measurable fun z : X × X => orbitRel G X z.1 z.2 :=
    Measurable.exists fun g : G => (measurable_snd.const_smul g).eq measurable_fst
  exact ho.and (((measurable_fst.eq measurable_snd).or
    (((D.y_test m).comp measurable_fst).and ((D.y_test m).comp measurable_snd))).and
    (Measurable.forall fun n => measurable_const.imp
      ((((D.mt n).comp measurable_fst).eq ((D.mt n).comp measurable_snd)).and
        ((((D.mq n).comp measurable_fst).eq ((D.mq n).comp measurable_snd)).and
          (D.weights n).equal))))

end Data
end FiniteDeadlines
