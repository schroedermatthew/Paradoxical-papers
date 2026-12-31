import OccasionalBounds.Basic

/-! # §§2–3. The product relation, prefix cutoffs and finite parameter changes -/

noncomputable section
namespace OccasionalBounds
open Filter Function Set
open scoped Classical

def paste (n : ℕ) (v u : Seq) : Seq := fun i => if i < n then v i else u i

def pad (s : Hist) : Seq := fun i => if h : i < s.1 then s.2 ⟨i,h⟩ else 0

def hist (n : ℕ) (v : Seq) : Hist := ⟨n,fun i => v i.val⟩

def J (n : ℕ) (v w : Seq) : Prop :=
  ∀ i, v i = w i ∨ (i < n ∧ v i ≤ n ∧ w i ≤ n)

namespace J
variable {n m : ℕ} {v w u : Seq}

theorem refl (n : ℕ) (v : Seq) : J n v v := fun _ => .inl rfl

theorem symm (h : J n v w) : J n w v := by
  intro i
  rcases h i with e|⟨a,b,c⟩
  · exact .inl e.symm
  · exact .inr ⟨a,c,b⟩

theorem trans (h : J n v w) (k : J n w u) : J n v u := by
  intro i
  specialize h i
  specialize k i
  omega

theorem mono (h : J n v w) (e : n ≤ m) : J m v w := fun i =>
  (h i).imp id fun a => ⟨lt_of_lt_of_le a.1 e,a.2.1.trans e,a.2.2.trans e⟩

theorem tail (h : J n v w) {i : ℕ} (e : n ≤ i) : v i = w i :=
  (h i).resolve_right (fun a => (not_lt.mpr e) a.1)

theorem cut (h : J n v w) (m : ℕ) (u : Seq) : J n (paste m v u) (paste m w u) := by
  intro i
  by_cases a : i < m
  · simpa only [paste,ite_eq_left a] using h i
  · exact .inl (by simp [paste,a])

theorem test (n : ℕ) : Measurable fun p : Seq × Seq => J n p.1 p.2 := by
  apply Measurable.forall
  intro i
  have a : Measurable (fun p : Seq × Seq => p.1 i) := (measurable_pi_apply i).comp measurable_fst
  have b : Measurable (fun p : Seq × Seq => p.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (a.eq b).or (measurable_const.and
    ((measurableSet_le a measurable_const).mem.and (measurableSet_le b measurable_const).mem))

theorem finite (n : ℕ) (v : Seq) : {w | J n v w}.Finite := by
  let f (w : Seq) (i : Fin n) : Fin (n+1) := ⟨min n (w i),by omega⟩
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro w hw u hu e
  funext i
  by_cases a : i < n
  · have h : min n (w i) = min n (u i) := congrArg Fin.val (congrFun e ⟨i,a⟩)
    have b := hw i
    have c := hu i
    omega
  · exact (J.tail hw (le_of_not_gt a)).symm.trans (J.tail hu (le_of_not_gt a))

theorem eventually (h : v =ᶠ[atTop] w) : ∀ᶠ k in atTop, J k v w := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop n, eventually_all.mpr
    (fun i : Fin n => eventually_ge_atTop (max (v i) (w i)))] with k hk hv
  intro i
  by_cases a : i < n
  · exact .inr ⟨lt_of_lt_of_le a hk,max_le_iff.mp (hv ⟨i,a⟩)⟩
  · exact .inl (hn i (le_of_not_gt a))
end J

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def ProductRel (E : Setoid X) : Setoid (X × Seq) where
  r x y := E.r x.1 y.1 ∧ x.2 =ᶠ[atTop] y.2
  iseqv := ⟨fun _ => ⟨E.refl _,EventuallyEq.rfl⟩,fun h => ⟨E.symm h.1,h.2.symm⟩,
    fun h k => ⟨E.trans h.1 k.1,h.2.trans k.2⟩⟩

/-- Change finitely many digits and independently enumerate the first coordinate. -/
theorem product_listed (D : Listing E) : Nonempty (Listing (ProductRel E)) := by

  let : Nonempty (ℕ × Hist) := ⟨(0,hist 0 (fun _ => 0))⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × Hist)
  let f (x : X × Seq) : ℕ → X × Seq
    | 0 => x
    | i+1 => (D.atIndex x.1 (e i).1,paste (e i).2.1 (pad (e i).2) x.2)
  refine ⟨⟨f,fun _ => rfl,?_,?_⟩⟩
  · rintro (_|i)
    · exact measurable_id
    · apply ((D.borel (e i).1).comp measurable_fst).prodMk
      apply Measurable.of_eval
      intro j
      by_cases h : j < (e i).2.1
      · simp only [paste,ite_eq_left h]; exact measurable_const
      · simp only [paste,ite_eq_right h]; exact (measurable_pi_apply j).comp measurable_snd
  · intro x
    ext y
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact (ProductRel E).refl x
      · refine ⟨D.related _ _,eventually_atTop.2 ⟨(e i).2.1,fun j hj => ?_⟩⟩
        exact (ite_eq_right (not_lt.mpr hj)).symm
    · rintro ⟨a,b⟩
      obtain ⟨k,hk⟩ := D.locate a
      obtain ⟨n,hn⟩ := eventually_atTop.1 b
      obtain ⟨i,hi⟩ := he (k,hist n y.2)
      refine ⟨i+1,?_⟩
      simp only [f,hi,hk]
      refine Prod.ext rfl ?_
      change paste n (pad (hist n y.2)) x.2 = y.2
      funext j
      by_cases h : j < n
      · simp [paste,pad,hist,h]
      · simpa [paste,hist,h] using hn j (le_of_not_gt h)
end OccasionalBounds
