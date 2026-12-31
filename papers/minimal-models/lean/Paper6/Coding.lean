import Paper6.Borel

/-! # Encoding the exterior values in binary labels (§7.3)
T indexes the label positions. A finite alphabet of size n uses the n
words with a single set bit. The width can depend on the position.
Only positions outside protection and in retained rows are used. -/
namespace Paper6
open Function Set
abbrev Bits := ℕ → Bool

def prepend (n v : ℕ) (b : Bits) : Bits :=
  fun i => if i < n then decide (i = v) else b (i-n)

theorem prepend_inj {n v w : ℕ} {b c : Bits} (hv : v < n)
    (h : prepend n v b = prepend n w c) : v = w ∧ b = c := by
  constructor
  · simpa [prepend,hv] using congrFun h v
  · ext i
    simpa [prepend] using congrFun h (i+n)

variable {Γ T R L : Type} [Group Γ] [MulAction Γ T] [MulAction Γ L]
  [MulAction Γ R] [MeasurableSpace L]

open scoped Classical in
noncomputable def packed (π : L → R) (b : L → T → Bits) (free : R → T → Prop)
    (width : T → ℕ) (value : L → T → ℕ) (x : L) (t : T) : Bits :=
  if free (π x) t then prepend (width t) (value x t) (b x t) else b x t

variable (π : L → R) (b : L → T → Bits) (free : R → T → Prop)
  (width : T → ℕ) (value : L → T → ℕ)

omit [MeasurableSpace L] in
/-- Given the base and the marks, decode the old label and every
unprescribed value. Prescribed positions never change. -/
theorem packed_injective (bound : ∀ x t, free (π x) t → value x t < width t)
    (determined : ∀ x y, π x = π y → b x = b y →
      (∀ t, free (π x) t → value x t = value y t) → x = y) :
    Injective (fun x => (π x, packed π b free width value x)) := by
  intro x y h
  obtain ⟨e,labels⟩ := Prod.mk.inj h
  have atSite (t) := congrFun labels t
  have equiv (t) : free (π y) t ↔ free (π x) t := by rw [e]
  refine determined _ _ e (funext fun t => ?_) (fun t ht => ?_)
  · by_cases ht : free (π x) t
    · exact (prepend_inj (bound x t ht) (by simpa [packed,equiv,ht] using atSite t :
        prepend (width t) (value x t) (b x t) = prepend (width t) (value y t) (b y t))).2
    · simpa [packed,equiv,ht] using atSite t
  · exact (prepend_inj (bound x t ht) (by simpa [packed,equiv,ht] using atSite t :
        prepend (width t) (value x t) (b x t) = prepend (width t) (value y t) (b y t))).1

theorem packed_measurable (mb : Measurable b)
    (mf : ∀ t, MeasurableSet {x | free (π x) t}) (mv : ∀ t, Measurable fun x => value x t) :
    Measurable (packed π b free width value) := by
  classical
  apply measurable_pi_iff.mpr
  intro t
  have bt : Measurable (fun x => b x t) := (measurable_pi_apply t).comp mb
  refine Measurable.ite (mf t) ?_ bt
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i < width t
  · simp only [prepend, ite_eq_left hi]
    exact (measurable_of_countable (fun v : ℕ => decide (i = v))).comp (mv t)
  · simp only [prepend, ite_eq_right hi]
    exact (measurable_pi_apply _).comp bt

omit [MeasurableSpace L] in
theorem packed_equivariant
    (ep : ∀ (g : Γ) x, π (g • x) = g • π x)
    (eb : ∀ (g : Γ) x t, b (g • x) (g • t) = b x t)
    (ef : ∀ (g : Γ) r t, free (g • r) (g • t) ↔ free r t)
    (ew : ∀ (g : Γ) t, width (g • t) = width t)
    (ev : ∀ (g : Γ) x t, value (g • x) (g • t) = value x t)
    (g : Γ) (x : L) (t : T) :
    packed π b free width value (g • x) (g • t) = packed π b free width value x t := by
  classical
  have eq : free (π (g • x)) (g • t) ↔ free (π x) t := by rw [ep, ef]
  simp only [packed,eb,ew,ev]
  exact if_congr eq rfl rfl

end Paper6
