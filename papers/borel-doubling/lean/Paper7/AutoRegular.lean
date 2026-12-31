import Paper7.AutoWords

/-!
# Paper 7, §9.1. Regularity of bounded traversal

Every finite plan reads finitely many labels and colors. Consequently
pointwise stabilization of both input tables gives pointwise stabilization
of the output words. In particular we can approximate forward and inverse
words by locally constant choices in dimension zero.
-/

noncomputable section
open Classical Filter
namespace Paper7.Auto
open Port Pairing

variable {I X : Type}

def selectPlan (z : Option (Letter I) × (Letter I → List (Letter I))) : List (Letter I) :=
  match z.1 with
  | none => []
  | some e => e :: z.2 e

theorem plan_limit (g : I → X ≃ X) {d : X → Port I → Option (Letter I)}
    {u : ℕ → X → Port I → Option (Letter I)}
    (h : ∀ x p, ∀ᶠ n in atTop, u n x p = d x p) (k : ℕ) (x : X) (p : Port I) :
    ∀ᶠ n in atTop, plan g (u n) k x p = plan g d k x p := by
  induction k generalizing x p with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    cases he : d x p with
    | none =>
      filter_upwards [h x p] with n hn
      rw [plan,plan,hn,he]
    | some e =>
      filter_upwards [h x p,ih (act g e x) (incoming e)] with n hn h'
      simp only [plan,hn,he,h']

variable [Fintype I]

section Measurable

variable [MeasurableSpace X] (g : I → X ≃ X) (hg : ∀ i, Measurable (g i))
    (hg' : ∀ i, Measurable (g i).symm)

include hg hg'

omit [Fintype I] in
theorem act_measurable (e : Letter I) : Measurable (act g e) := by
  rcases e with ⟨(_|_),i⟩
  · exact hg' i
  · exact hg i

theorem plan_borel (d : X → Port I → Option (Letter I))
    (hd : ∀ p, BorelChoice (fun x => d x p)) (k : ℕ) (p : Port I) :
    BorelChoice (fun x => plan g d k x p) := by
  induction k generalizing p with
  | zero =>
    intro y
    by_cases hy : [] = y <;> simp [plan,hy]
  | succ k ih =>
    have h := borel_table (fun x e => plan g d k (act g e x) (incoming e))
      (fun e => (ih (incoming e)).pre (act_measurable g hg hg' e))
    exact ((hd p).prod h).comp selectPlan

omit [Fintype I] in
theorem read_measurable (w : List (Letter I)) : Measurable (read g w) := by
  induction w with
  | nil => exact measurable_id
  | cons e w ih => exact ih.comp (act_measurable g hg hg' e)

theorem read_choice {w : X → List (Letter I)} (hw : BorelChoice w) :
    Measurable (fun x => read g (w x) x) := by
  intro A hA
  have e : (fun x => read g (w x) x) ⁻¹' A =
      ⋃ j : List (Letter I), {x | w x = j} ∩ read g j ⁻¹' A := by ext; simp
  rw [e]
  exact MeasurableSet.iUnion fun j => (hw j).inter (read_measurable g hg hg' j hA)

theorem words_borel [LinearOrder I] {a : X → I} {c : X → ℕ}
    (ha : BorelChoice a) (hc : BorelChoice c) : BorelChoice (words g a c) := by
  have ht : BorelChoice (deck g a c) :=
    ha.prod ((borel_table (fun x i => a ((g i).symm x)) (fun i => ha.pre (hg' i))).prod
      (hc.prod (follow_borel g hg ha hc)))
  exact plan_borel g hg hg' (command g a c) (fun p => ht.comp (fun z => instruction z p)) 4 here

end Measurable

section Topology

variable [TopologicalSpace X] (g : I → X ≃ X) (hg : ∀ i, Continuous (g i))
    (hg' : ∀ i, Continuous (g i).symm)

include hg hg'

omit [Fintype I] in
theorem act_continuous (e : Letter I) : Continuous (act g e) := by
  rcases e with ⟨(_|_),i⟩
  · exact hg' i
  · exact hg i

theorem plan_local (d : X → Port I → Option (Letter I))
    (hd : ∀ p, IsLocallyConstant (fun x => d x p)) (k : ℕ) (p : Port I) :
    IsLocallyConstant (fun x => plan g d k x p) := by
  induction k generalizing p with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Eventually.of_forall fun _ => rfl
  | succ k ih =>
    have h := local_table (fun x e => plan g d k (act g e x) (incoming e))
      (fun e => (ih (incoming e)).comp_continuous (act_continuous g hg hg' e))
    exact ((hd p).prodMk h).comp selectPlan

theorem words_local [LinearOrder I] {a : X → I} {c : X → ℕ}
    (ha : IsLocallyConstant a) (hc : IsLocallyConstant c) : IsLocallyConstant (words g a c) := by
  have ht : IsLocallyConstant (deck g a c) :=
    ha.prodMk ((local_table (fun x i => a ((g i).symm x))
      (fun i => ha.comp_continuous (hg' i))).prodMk (hc.prodMk (follow_local g hg ha hc)))
  exact plan_local g hg hg' (command g a c) (fun p => ht.comp (fun z => instruction z p)) 4 here

end Topology

variable [LinearOrder I]

theorem words_limit (g : I → X ≃ X) {a : X → I} {c : X → ℕ}
    {u : ℕ → X → I} {v : ℕ → X → ℕ}
    (ha : ∀ x, ∀ᶠ n in atTop, u n x = a x) (hc : ∀ x, ∀ᶠ n in atTop, v n x = c x)
    (x : X) : ∀ᶠ n in atTop, words g (u n) (v n) x = words g a c x := by
  refine plan_limit g (d := command g a c) (u := fun n => command g (u n) (v n)) ?_ 4 x here
  intro y p
  filter_upwards [ha y,eventually_all.mpr (fun i => ha ((g i).symm y)),hc y,
    follow_limit g ha hc y] with n h1 h2 h3 h4
  have e : deck g (u n) (v n) y = deck g a c y :=
    Prod.ext h1 (Prod.ext (funext h2) (Prod.ext h3 h4))
  exact congrArg (fun z => instruction z p) e

end Paper7.Auto

