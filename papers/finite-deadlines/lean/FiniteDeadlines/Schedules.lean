import FiniteDeadlines.FiniteIndex

/-! §§3.4 and 4.1. The first capturing stage, Borel maxima and eventual
agreement. §4.4 uses the same class maximum to bound an arbitrary Borel function. -/

namespace FiniteDeadlines

open MulAction Finset
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X]

/-- Equation (8), with inclusion of x automatic by reflexivity. -/
def Captures (R : Setoid X) (S : Finset G) (x : X) : Prop :=
  ∀ g ∈ S, R x (g • x)

/-- Equality from a cutoff allowed to depend on the pair. -/
def Agrees (G : Type*) [Group G] [MulAction G X] (t : ℕ → X → ℕ) : Prop :=
  ∀ ⦃x y⦄, orbitRel G X x y → ∃ N, ∀ n ≥ N, t n x = t n y

/-- Running maximum through and including n. -/
def running (f : ℕ → X → ℕ) (n : ℕ) (x : X) : ℕ :=
  (range (n+1)).sup (fun i => f i x)

theorem running_le {f : ℕ → X → ℕ} {x : X} {n m : ℕ} :
    running f n x ≤ m ↔ ∀ i, i ≤ n → f i x ≤ m := by
  simp [running]

theorem le_running (f : ℕ → X → ℕ) {i n : ℕ} (le : i ≤ n) (x : X) :
    f i x ≤ running f n x :=
  running_le.mp le_rfl i le

variable [MeasurableSpace X]

theorem running_measurable {f : ℕ → X → ℕ} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (running f n) := by
  have hm (m : ℕ) : Measurable fun x => running f n x ≤ m := by
    simp_rw [running_le]
    exact Measurable.forall fun i =>
      measurable_const.imp ((measurable_of_countable (fun a => a ≤ m)).comp (hf i))
  apply measurable_to_countable'
  intro m
  change MeasurableSet {x | running f n x = m}
  have eq (k : ℕ) : k = m ↔ k ≤ m ∧ ∀ j, k ≤ j → m ≤ j :=
    ⟨fun h => ⟨h.le, fun _ hj => h.ge.trans hj⟩, fun h => le_antisymm h.1 (h.2 k le_rfl)⟩
  simp_rw [eq]
  exact ((hm m).and (Measurable.forall fun j => (hm j).imp measurable_const)).setOf

variable {F : ℕ → Setoid X} [MeasurableConstSMul G X]

/-- §3.4. The first time at which the entire sample lies in the base cell is Borel. -/
theorem first_stage (h : Tower G F) (ex : Exhausts G F) (S : Finset G) :
    ∃ T : X → ℕ, Measurable T ∧ ∀ x i, T x ≤ i ↔ Captures (F i) S x := by
  have hit (x : X) : ∃ i, Captures (F i) S x := by
    exact common_stage S.finite_toSet (fun g i => F i x (g • x))
      (fun _ _ _ le r => h.inc le r)
      (fun g _ => ex ((orbitRel G X).symm (show orbitRel G X (g • x) x from ⟨g, rfl⟩)))
  refine ⟨fun x => Nat.find (hit x), measurable_find hit ?_, ?_⟩
  · intro i
    have eq (x : X) : Captures (F i) S x ↔ ∀ g : S, F i x (g.val • x) :=
      ⟨fun a g => a g g.property, fun a g hg => a ⟨g, hg⟩⟩
    simp_rw [eq]
    exact (Measurable.forall fun g : S =>
      (h.test i).comp (measurable_id.prodMk (measurable_const_smul g.val))).setOf
  · intro x i
    exact ⟨fun le g hg => h.inc le (Nat.find_spec (hit x) g hg), Nat.find_min' (hit x)⟩

variable [Countable G]

/-- Borel maximum on one finite class. It is characterized by its upper bounds. -/
theorem class_max (h : Tower G F) (n : ℕ) (f : X → ℕ) (hf : Measurable f) :
    ∃ b : X → ℕ, Measurable b ∧ ∀ x m, b x ≤ m ↔ ∀ y, F n x y → f y ≤ m := by
  have bound (x : X) : ∃ m : ℕ, ∀ y, F n x y → f y ≤ m := by
    obtain ⟨m, hm⟩ := ((h.finite n x).image f).exists_le
    exact ⟨m, fun y r => hm _ ⟨y, r, rfl⟩⟩
  refine ⟨fun x => Nat.find (bound x), measurable_find bound ?_, ?_⟩
  · intro m
    have eq (x : X) : (∀ y, F n x y → f y ≤ m) ↔
        ∀ g : G, F n x (g • x) → f (g • x) ≤ m := by
      refine ⟨fun a g => a _, fun a y r => ?_⟩
      obtain ⟨g, rfl⟩ := (orbitRel G X).symm (h.inside r)
      exact a g r
    simp_rw [eq]
    exact (Measurable.forall fun g =>
      ((h.test n).comp (measurable_id.prodMk (measurable_const_smul g))).imp
        ((measurable_of_countable (fun k => k ≤ m)).comp
          (hf.comp (measurable_const_smul g)))).setOf
  · exact fun x _ => ⟨fun le y r => (Nat.find_spec (bound x) y r).trans le,
      Nat.find_min' (bound x)⟩

/-- §4.4, Corollary 7 forward. The class maximum works for every Borel waiting time. -/
theorem corollary7_forward (hf : Hyperfinite G X) (f : ℕ → X → ℕ)
    (hm : ∀ n, Measurable (f n)) :
    ∃ b : ℕ → X → ℕ, (∀ n, Measurable (b n)) ∧
      (∀ n x, f n x ≤ b n x) ∧ Agrees G b := by
  obtain ⟨F, h, ex⟩ := hf
  choose b hb spec using fun n => class_max h n (f n) (hm n)
  refine ⟨b, hb, fun n x => (spec n x _).mp le_rfl x ((F n).refl x), ?_⟩
  intro x y r
  obtain ⟨i, hi⟩ := ex r
  refine ⟨i, fun n le => ?_⟩
  have sub (a c : X) (e : F n a c) : b n a ≤ b n c :=
    (spec n a _).mpr fun z hz => (spec n c _).mp le_rfl z ((F n).trans ((F n).symm e) hz)
  exact le_antisymm (sub x y (h.inc le hi)) (sub y x ((F n).symm (h.inc le hi)))

/-- §4.1. Formula (9) on any increasing finite-class exhaustion. The stage
indices start at zero, so adding n+1 keeps even the first deadline positive. -/
theorem capture_schedule (h : Tower G F) (ex : Exhausts G F) (S : ℕ → Finset G) :
    ∃ t : ℕ → X → ℕ, (∀ n, Measurable (t n)) ∧
      (∀ x, StrictMono fun n => t n x) ∧ Agrees G t ∧
      ∀ n x, 0 < t n x ∧ Captures (F (t n x)) (S n) x := by
  choose T hT spec using fun n => first_stage h ex (S n)
  choose b hb bound using fun n => class_max h n (running T n) (running_measurable hT n)
  have le (n : ℕ) (x y : X) (r : F n x y) : running T n y ≤ b n x :=
    (bound n x _).mp le_rfl y r
  refine ⟨fun n x => n+1 + b n x, ?_, ?_, ?_, ?_⟩
  · exact fun n => (measurable_of_countable (fun k => n+1 + k)).comp (hb n)
  · intro x
    apply strictMono_nat_of_lt_succ
    intro n
    have step : b n x ≤ b (n+1) x := by
      apply (bound n x _).mpr
      intro y r
      exact running_le.mpr fun i hi =>
        (le_running T (Nat.le_succ_of_le hi) y).trans (le _ x y (h.inc (Nat.le_succ n) r))
    exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self _) step
  · intro x y r
    obtain ⟨i, hi⟩ := ex r
    refine ⟨i, fun n hn => ?_⟩
    have sub (a c : X) (e : F n a c) : b n a ≤ b n c :=
      (bound n a _).mpr fun z hz => le n c z ((F n).trans ((F n).symm e) hz)
    exact congrArg (n+1 + ·)
      (le_antisymm (sub x y (h.inc hn hi)) (sub y x ((F n).symm (h.inc hn hi))))
  · intro n x
    exact ⟨Nat.add_pos_left (Nat.succ_pos _) _, (spec n x _).mp
      ((le_running T le_rfl x).trans ((le n x x ((F n).refl x)).trans (Nat.le_add_left _ _)))⟩

end
end FiniteDeadlines
