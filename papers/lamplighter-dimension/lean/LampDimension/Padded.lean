import LampDimension.Incidence
import LampDimension.Joint

/-! §4. From simultaneous choices of priorities to a list of Borel partitions. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}
variable {X : Type} [MulAction W X] {M Q : ℕ} {ε : ℝ}

theorem majority {G : Fin M → Prop}
    (few : ((univ.filter fun i => ¬ G i).card:ℝ) ≤ ε*M) :
    (1-ε)*M ≤ number G := by
  have t : number G + ((univ.filter fun i => ¬ G i).card:ℝ) = M := by
    unfold number
    rw [← Nat.cast_add,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  linarith

variable [MeasurableSpace X]

def Padded (X : Type) [MulAction W X] [MeasurableSpace X] (s M G D : ℕ) (ε : ℝ) :=
  ∃ (R : Fin M → Setoid X) (q : Fin M → X → ℤ),
    (∀ i, Measurable fun z : X × X => (R i).r z.1 z.2) ∧
    (∀ i, Measurable (q i)) ∧ (∀ i x, 0 ≤ q i x ∧ q i x ≤ G) ∧
    (∀ i, BoundedCell D (R i)) ∧
    ∀ x, (1-ε)*M ≤ number (fun i => simultaneous s (R i) (q i) x)

variable [StandardBorelSpace X] [MeasurableConstSMul W X]

theorem to_list (stab : ∀ x : X, ∀ g : W, g • x = x → g.height = 0)
    (em : m = h+2*s) (hp : 0 < H) (f : X → Prio M H Q) (mf : Measurable f)
    (few : ∀ x, ¬ Prio.bad ε (tickets H (desc m h r) x)
      (tickets H (desc m m (r+2*s)) x) f) :
    Padded X s M (2*m) (2*(r+2*s+4*m+m)) ε := by
  let A := desc m (h+s) (r+s)
  have act_meas (d : Frame m) : Measurable fun x : X => land x d :=
    measurable_const_smul _
  choose y j my mj sel using fun i : Fin M => select (positive m (h+s) (r+s)) hp
    (fun x => f x i) ((measurable_pi_apply i).comp mf)
    (fun d => weight_meas A _ (act_meas d))
  refine ⟨fun i => Setoid.ker (y i),fun i => clock m (j i),
    fun i => ((my i).comp measurable_fst).eq ((my i).comp measurable_snd),
    fun i => measurable_const.sub (mj i),fun i => clock_bound (sel i) (by omega),
    fun i => cell_bound (sel i) (by omega) (by omega),fun x => ?_⟩
  have t := few x
  rw [Prio.bad,not_lt] at t
  exact (majority t).trans (number_mono (fun i => force (sel i) stab em x))

end LampDimension.Routes
