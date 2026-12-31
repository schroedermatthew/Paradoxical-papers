import OccasionalBounds.Windows
import OccasionalBounds.Waiting
import OccasionalBounds.SigmaCompact
import OccasionalBounds.FiniteIndex

/-! # §§3–4. From occasional good stages to the product theorem -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Successful points and the compactness assertion of Theorem B. -/
def ProductConclusion (E : Setoid X) : Prop :=
  ∃ L : X → Seq, Measurable L ∧
    OnDomain (ProductRel E) (Sat (ProductRel E) (fun z => Beats z.2 (L z.1))) ∧
    ∀ x, IsSigmaCompact {v | ¬ Beats v (L x)}

theorem measurable_beats (L : X → Seq) (m : Measurable L) :
    Measurable fun z : X × Seq => Beats z.2 (L z.1) := by
  simp only [Beats,eventually_atTop]
  exact (Measurable.exists fun i => Measurable.forall fun j => measurable_const.imp
    (measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply j).comp (m.comp measurable_fst))).mem).not

/-- Invariant of the finite mergers. Different hypotheses use different
invariants, but the threshold and diagonal arguments are common. -/
structure Method (E : Setoid X) [StandardBorelSpace X] where
  W : Windows E
  q : X → ℕ
  mq : Measurable q
  ok : ∀ n, Stage E n → Prop
  initial : ok 0 (Stage.start E)
  advance : ∀ n (S : Stage E n), ok n S → ∀ P : S.Pick,
    ∃ M : Menu E n, ok (n+1) (Stage.merge P M) ∧ Works P M W q

namespace Method
variable [StandardBorelSpace X] (A : Method E)

abbrev State (n : ℕ) := {S : Stage E n // A.ok n S}

variable (D : Listing E)

def point {n : ℕ} (s : A.State n) : s.val.Pick := (Stage.pick D s.val).some

def menu {n : ℕ} (s : A.State n) : Menu E n :=
  (A.advance n s.val s.property (A.point D s)).choose

def successor {n : ℕ} (s : A.State n) : A.State (n+1) :=
  ⟨Stage.merge (A.point D s) (A.menu D s),
    (A.advance n s.val s.property (A.point D s)).choose_spec.1⟩

def run : ∀ n, A.State n
  | 0 => ⟨Stage.start E,A.initial⟩
  | n+1 => A.successor D (run n)

def stages : Chain (X × Seq) where
  stage n := (A.run D n).val.F
  step n := Stage.keep (A.point D (A.run D n)) (A.menu D (A.run D n))

theorem thresholds (s : Hist) : ∃ b : X → ℕ, Measurable b ∧ ∀ x t, b x < t →
    Few ((A.menu D (A.run D s.1)).Q (pad s) t) (A.q x)
      (candidates (A.point D (A.run D s.1)) A.W x (pad s)) :=
   cutoff (A.point D (A.run D s.1)) (A.menu D (A.run D s.1))
  A.W D A.mq (A.advance s.1 _ (A.run D s.1).property (A.point D (A.run D s.1))).choose_spec.2
  (pad s)

def wait (x : X) (s : Hist) : ℕ := (A.thresholds D s).choose x

theorem zero_tail (v : Seq) (n : ℕ) : pad (hist n v) = paste n v (fun _ => 0) := by
  funext i
  by_cases h : i < n <;> simp [pad,hist,paste,h]

/-- At a successful stage the finite parameter change can be made before
reading the next digit. A collision in the menu is permanent. -/
theorem collision (x : X) (v : Seq) (n : ℕ) (h : A.wait D x (hist n v) < v n)
    (z : Fin (A.q x + 1) → X × Seq)
    (inW : ∀ i, (z i).1 ∈ A.W.W n x) (inJ : ∀ i, J n v (z i).2) :
    ∃ i j, i ≠ j ∧ ((A.stages D).stage (n+1)).r (z i) (z j) := by
  let s := A.run D n
  let P := A.point D s
  let M := A.menu D s
  have few : Few (M.Q (pad (hist n v)) (v n)) (A.q x)
      (candidates P A.W x (pad (hist n v))) := (A.thresholds D (hist n v)).choose_spec.2 x (v n) h
  rw [zero_tail,M.early _ _ le_rfl] at few
  have inside (i) : P.p (z i) ∈ candidates P A.W x (paste n v (fun _ => 0)) :=
    ⟨change n (z i) (fun _ => 0),⟨inW i,(inJ i).cut _ _⟩,P.early _ _ le_rfl _⟩
  obtain ⟨i,j,ne,pair⟩ := few (fun i => P.p (z i)) inside
  refine ⟨i,j,ne,show Stage.joins P M (z i) (z j) from ⟨(inJ i).symm.trans (inJ j),?_⟩⟩
  rwa [← M.same _ _ (inJ i),← (inJ i).tail le_rfl]

include A D in
/-- Choose one waiting function before either the parameters or the finite test tuple. -/
theorem product : ProductConclusion E := by
  obtain ⟨L,mL,good⟩ := lemma2 (A.wait D) (fun s => (A.thresholds D s).choose_spec.1)
  refine ⟨L,mL,?_,fun x => ?_⟩
  · obtain ⟨enum⟩ := product_listed D
    apply finiteIndex enum (A.stages D) (fun n => (A.run D n).val.sub) _ (measurable_beats L mL)
    rintro ⟨x,v⟩ hit
    refine ⟨A.q x,fun z hz => ?_⟩
    have late : ∀ᶠ n in atTop, ∀ i, (z i).1 ∈ A.W.W n x ∧ J n v (z i).2 :=
      eventually_all.mpr fun i =>
        (A.W.large _ _ (hz i).1).and (J.eventually (hz i).2)
    obtain ⟨n,b,a⟩ := ((good x v hit).and_eventually late).exists
    obtain ⟨i,j,d,e⟩ := A.collision D x v n b z (fun i => (a i).1) (fun i => (a i).2)
    exact ⟨i,j,d,n+1,e⟩
  · simpa only [Beats,not_not] using isSigmaCompact_eventuallyLE (L x)

end Method
end OccasionalBounds
