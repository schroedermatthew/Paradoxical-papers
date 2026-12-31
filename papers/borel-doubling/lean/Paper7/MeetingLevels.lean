import Paper7.MarkPartition
import Paper7.NetworkBoundary
import Paper7.NetworkMeasurable

/-! # Paper 7, §§14.1–14.4. Passing from completed levels to chosen layers

All tests in the partition are on rooted types. A translated parent need
not be the least representative of its finite class. The equations below
use the common reading on that entire class.
-/

noncomputable section
open Function Set Classical MeasureTheory Paper7.Layer Paper7.Threshold Paper7.Barrier
  Paper2.EdgeGame
namespace Paper7.TreeGame
variable {n : ℕ} [NeZero n]

/-- Exactly the boundary, descent and propagation hypotheses of Lemma 5. -/
structure Propagation (p : EdgeField n) (g t : X n → Palette n) (d : X n → ℕ) : Prop where
  flow : ∀ i, Measurable (p i)
  borel : ∀ i, MeasurableSet {x | t x = i}
  decrease : ∀ x, g x ∈ (star x).out → d (turn (g x) x) < d x
  outgoing : ∀ x, t x ∈ (star x).out
  force : ∀ c, ∃ σ : First ℕ, ∀ b, GoodEdge p g c (head c (againstSecond σ b) b)
  next : ∀ x, (∀ i ∈ (star x).inc, GoodEdge p g i x) →
    GoodEdge p g (t x) (turn (t x) x) ∧
    ((∃ i ∈ (star x).inc, 0 < p i x) → 0 < p (t x) (turn (t x) x))

abbrev Letter (n : ℕ) := Fin (n+1)
abbrev Label (n : ℕ) := ↥(free (TreeGroup n))

structure Levels (p : EdgeField n) (g : X n → Palette n) where
  read : List (Letter n) → Label n → X n
  color : List (Letter n) → Label n → Letter n → Palette n
  mr : ∀ w, Measurable (read w)
  mc : ∀ w i, Measurable (fun x => color w x i)
  stable : ClassInvariant branchMap read
  consistent : ClassInvariant branchMap color
  unique : ∀ w x, Injective (color w x)
  out : ∀ w x c, c ∈ (star (read w x)).out ↔ ∃ i, color w x i = c
  step : ∀ w x i, turn (color w x i) (read w x) = read (w ++ [i]) x
  bottom : ∀ x c, c ∈ (star (read [] x)).inc → GoodEdge p g c (read [] x)
  parents : ∀ w x i c, c ∈ (star (read (w ++ [i]) x)).inc ↔
    ∃ b, color w (arm branchMap w i b • x) i = c

variable {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
namespace Levels
variable (L : Levels p g) (R : Propagation p g t d)

def ready (w : List (Letter n)) (x : Label n) : Prop :=
  ∀ c ∈ (star (L.read w x)).inc, GoodEdge p g c (L.read w x)

def selected (w : List (Letter n)) (x : Label n) :=
  ((L.out w x _).mp (R.outgoing (L.read w x))).choose

theorem spec (w : List (Letter n)) (x : Label n) :
    L.color w x (L.selected R w x) = t (L.read w x) :=
  ((L.out w x _).mp (R.outgoing (L.read w x))).choose_spec

theorem selected_iff (w : List (Letter n)) (x : Label n) (i : Letter n) :
    L.selected R w x = i ↔ L.color w x i = t (L.read w x) :=
  ⟨fun h => h ▸ L.spec R w x,fun h => L.unique w x ((L.spec R w x).trans h.symm)⟩

theorem choice : Choice branchMap (L.selected R) L.ready where
  measurable w := by
    have mt : Measurable t := measurable_to_countable' R.borel
    apply measurable_to_countable'
    intro i
    change MeasurableSet {x | L.selected R w x = i}
    simp only [L.selected_iff R]
    exact measurableSet_eq_fun (L.mc w i) (mt.comp (L.mr w))
  invariant := by
    intro w a ha x
    rw [L.selected_iff,L.stable w a ha,L.consistent w a ha,L.spec]
  stable := by
    intro w a ha x
    unfold ready
    rw [L.stable w a ha]
  bottom := L.bottom
  propagate := by
    intro w i x h c hc
    obtain ⟨b,rfl⟩ := (L.parents w x i c).mp hc
    let y := arm branchMap w i b • x
    have eq : L.color w y i = t (L.read w y) := (L.selected_iff R _ _ _).mp (h b).1
    have step : turn (L.color w y i) (L.read w y) = L.read (w ++ [i]) x :=
      (L.step w y i).trans (L.stable _ _ (arm_mem branchMap w i b) x)
    change GoodEdge p g (L.color w y i) _
    rw [← step,eq]
    exact (R.next _ (h b).2).1

theorem realize : Nonempty (Realization branchMap (L.selected R) L.ready) :=
  successive_layers (L.choice R)

end Levels
end Paper7.TreeGame
