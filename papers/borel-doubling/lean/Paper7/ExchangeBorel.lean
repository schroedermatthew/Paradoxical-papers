import Paper7.ExchangeBase

/-!
# Paper 7, §15.3. Borel simultaneous moves

Use a countable Borel coloring for each fixed displacement. In one
color class no source can participate in two distinct exchanges.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

def Regular (s : Plan n R) := ∀ a, MeasurableSet {z | s z = a}

def finish (s : Plan n R) (z : X n) := run (s z).val z

theorem measurable_action (q : Γ n) : Measurable (fun z : X n => q • z) :=
  (continuous_const_smul q).measurable

theorem measurable_run (w : List (Palette n)) : Measurable (run w) :=
  measurable_action _

theorem Regular.finish_measurable {s : Plan n R} (hs : Regular s) : Measurable (finish s) := by
  intro U hU
  have e : finish s ⁻¹' U = ⋃ a : W n R, {z | s z = a} ∩ run a.val ⁻¹' U := by
    ext z
    simp [finish]
  rw [e]
  exact MeasurableSet.iUnion fun a => (hs a).inter (measurable_run _ hU)

theorem measurable_cost (q r : Γ n) (w : List (Palette n)) :
    Measurable (fun z : X n => cost (q • z) w (r • z)) := by
  induction w with
  | nil => exact measurable_const
  | cons c w ih =>
    have e := measurableSet_eq_fun ((measurable_run w).comp (measurable_action r))
      (measurable_action q)
    exact (measurable_const.ite e measurable_const).add ih

theorem measurable_left (q : Γ n) (w : List (Palette n)) :
    Measurable (fun z : X n => cost (q • z) w z) := by
  simpa using measurable_cost q 1 w

theorem measurable_improves {s : Plan n R} (hs : Regular s) (t : Template n R) :
    MeasurableSet {z | Improves s t z} := by
  let := Arrays.Example.countable n
  let before (q : Γ n) (z : X n) :=
    cost (q • z) t.a.val z + cost (q • z) t.b.val (t.g • z)
  let after (q : Γ n) (z : X n) :=
    cost (q • z) t.c.val z + cost (q • z) t.d.val (t.g • z)
  have mb (q) : Measurable (before q) :=
    (measurable_left _ _).add (measurable_cost _ _ _)
  have ma (q) : Measurable (after q) :=
    (measurable_left _ _).add (measurable_cost _ _ _)
  have e : {z | Improves s t z} =
      {z | s z = t.a} ∩ ({z | s (t.g • z) = t.b} ∩
      (({z | t.g • z = z}ᶜ ∪ { _u | t.c = t.d}) ∩
      ({z | run t.c.val z = run t.b.val (t.g • z)} ∩
      ({z | run t.d.val (t.g • z) = run t.a.val z} ∩
      ((⋂ q, {z | after q z ≤ before q z}) ∩
      ((⋃ q ∈ products n R, {z | after q z < before q z}) ∩
       (⋃ q ∈ products n R, {z | after (q*t.g) z < before (q*t.g) z}))))))) := by
    ext z
    simp only [mem_inter_iff,mem_union,mem_compl_iff,mem_ofPred_eq,mem_iUnion,mem_iInter,exists_prop,
      or_iff_not_imp_left,not_not,after,before,mul_smul]
    exact ⟨fun h => ⟨h.left,h.right,h.fixed,h.first,h.second,h.drops,h.near,h.far⟩,
      fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩
  rw [e]
  have mc : MeasurableSet { _u : X n | t.c = t.d} := by
    by_cases h : t.c = t.d <;> simp [h]
  refine (hs _).inter (((hs _).preimage (measurable_action t.g)).inter
    (((measurableSet_eq_fun (measurable_action _) measurable_id).compl.union mc).inter
    ((measurableSet_eq_fun (measurable_run _) ((measurable_run _).comp (measurable_action _))).inter
    ((measurableSet_eq_fun ((measurable_run _).comp (measurable_action _)) (measurable_run _)).inter
    ((MeasurableSet.iInter fun q => measurableSet_le (ma q) (mb q)).inter
    (MeasurableSet.inter ?_ ?_))))))
  · exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_lt (ma q) (mb q)
  · exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_lt (ma _) (mb _)

structure Paint (t : Template n R) where
  shade : X n → ℕ
  borel : Measurable shade
  separates : ∀ z, t.g • z ≠ z → shade z ≠ shade (t.g • z)

def paint (t : Template n R) : Paint t := by
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  let : StandardBorelSpace (X n) := by infer_instance
  have h := Greedy.stages (fun _ : Unit => fun z : X n => t.g • z)
    (fun _ => measurable_action _)
  exact ⟨h.choose,h.choose_spec.1,fun z => h.choose_spec.2 z ()⟩

abbrev Round (n R : ℕ) := Template n R × ℕ

def fires (s : Plan n R) (r : Round n R) (z : X n) :=
  (paint r.1).shade z = r.2 ∧ Improves s r.1 z

def update (s : Plan n R) (r : Round n R) (z : X n) : W n R :=
  if fires s r z then r.1.c else if fires s r (r.1.g⁻¹ • z) then r.1.d else s z

def mate (s : Plan n R) (r : Round n R) (z : X n) : X n :=
  if fires s r z then r.1.g • z else if fires s r (r.1.g⁻¹ • z) then r.1.g⁻¹ • z else z

theorem Regular.update {s : Plan n R} (hs : Regular s) (r : Round n R) : Regular (update s r) := by
  have m : MeasurableSet {z | fires s r z} :=
    ((paint _).borel (measurableSet_singleton r.2)).inter (measurable_improves hs _)
  let : MeasurableSpace (W n R) := ⊤
  let : MeasurableSingletonClass (W n R) := ⟨fun _ => trivial⟩
  have ms : Measurable s := measurable_to_countable' hs
  have mu : Measurable (Exchange.update s r) :=
    measurable_const.ite m (measurable_const.ite (m.preimage (measurable_action _)) ms)
  exact fun a => mu (measurableSet_singleton a)

end Paper7.TreeGame.Exchange
