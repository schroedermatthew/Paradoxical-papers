import Paper1.Involutions
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # §§1–2. Paths with a vertex cap and the finite branching argument -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

/-- A single orientation. These arguments need no uniform bound on degrees. -/
structure LocallyFinite (R : X → X → Prop) : Prop where
  test : Measurable fun p : X × X => R p.1 p.2
  finite : ∀ x, {y | R x y}.Finite

def Ranks (R : X → X → Prop) (u : ℕ → X → ℤ) :=
  (∀ n, Measurable (u n)) ∧ (∀ n, (range (u n)).Finite) ∧
    ∀ x y, R x y → ∀ᶠ n in atTop, u n x < u n y

def Ray (R : X → X → Prop) (z : ℕ → X) := ∀ i, R (z i) (z (i+1))

def Unbounded (R : X → X → Prop) (w : X → ℕ) :=
  Measurable w ∧ ∀ z, Ray R z → ∀ m, ∃ i, m < w (z i)

/-- Existence of a segment with n vertices, with no constraint after its end. -/
def Long (R : X → X → Prop) (A : X → Prop) (n : ℕ) (x : X) :=
  ∃ z : ℕ → X, z 0 = x ∧ (∀ i, i < n → A (z i)) ∧ ∀ i, i+1 < n → R (z i) (z (i+1))

variable {A : X → Prop} {x y : X} {n m : ℕ}

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem zero (R : X → X → Prop) (A : X → Prop) (x : X) : Long R A 0 x :=
  ⟨fun _ => x,rfl,fun i h => by omega,fun i h => by omega⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem Long.start (h : Long R A (n+1) x) : A x := by
  obtain ⟨z,rfl,a,_⟩ := h
  exact a 0 (by omega)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem Long.shorten (h : Long R A n x) (l : m ≤ n) : Long R A m x := by
  obtain ⟨z,rfl,a,b⟩ := h
  exact ⟨z,rfl,fun i hi => a i (hi.trans_le l),fun i hi => b i (hi.trans_le l)⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem Long.prepend (e : R x y) (a : A x) (h : Long R A n y) : Long R A (n+1) x := by
  obtain ⟨z,rfl,b,c⟩ := h
  let v : ℕ → X := fun i => Nat.casesOn i x z
  refine ⟨v,rfl,?_,?_⟩
  · rintro (_|i) hi
    · exact a
    · exact b i (by omega)
  · rintro (_|i) hi
    · exact e
    · exact c i (by omega)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem extend_iff : Long R A (n+2) x ↔ A x ∧ ∃ y, R x y ∧ Long R A (n+1) y := by
  constructor
  · rintro ⟨z,rfl,a,b⟩
    exact ⟨a 0 (by omega),z 1,b 0 (by omega),fun i => z (i+1),rfl,
      fun i hi => a (i+1) (by omega),fun i hi => b (i+1) (by omega)⟩
  · rintro ⟨a,y,e,h⟩
    exact h.prepend e a

/-- A finite section of the edge relation can be searched Borelly. -/
theorem search (G : LocallyFinite R) {p : X → X → Prop}
    (m : Measurable fun z : X × X => p z.1 z.2) :
    Measurable fun x => ∃ y, R x y ∧ p x y := by
  obtain ⟨F,mF,c,u⟩ := Paper1.exists_partial_functions G.test.setOf G.finite
  let f i := Paper1.swapAlong (F i)
  have mf (i) : Measurable (f i) := Paper1.measurable_swapAlong (mF i) (u i)
  have eq : (fun x => ∃ y, R x y ∧ p x y) = fun x => ∃ i, R x (f i x) ∧ p x (f i x) := by
    funext x
    apply propext
    refine ⟨?_,fun ⟨i,e,t⟩ => ⟨_,e,t⟩⟩
    rintro ⟨y,e,t⟩
    have mem : (x,y) ∈ ⋃ i, F i := by rw [c]; exact e
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact ⟨i,by rw [show f i x = y from Paper1.swapAlong_eq (u i) hi]; exact ⟨e,t⟩⟩
  rw [eq]
  exact Measurable.exists fun i => (G.test.and m).comp (measurable_id.prodMk (mf i))

theorem long_borel (G : LocallyFinite R) (a : Measurable A) (n : ℕ) :
    Measurable (Long R A n) := by
  cases n with
  | zero =>
    rw [show Long R A 0 = (fun _ => True) by funext x; exact propext (iff_true_intro (zero R A x))]
    exact measurable_const
  | succ n =>
    induction n with
    | zero =>
      suffices Long R A 1 = A by rwa [this]
      funext x
      exact propext ⟨Long.start,fun h => ⟨fun _ => x,rfl,fun _ _ => h,fun i hi => by omega⟩⟩
    | succ n ih =>
      rw [show Long R A (n+2) = fun x => A x ∧ ∃ y, R x y ∧ Long R A (n+1) y from
        funext fun _ => propext extend_iff]
      exact a.and (search G (p := fun _ y => Long R A (n+1) y) (ih.comp measurable_snd))

omit [StandardBorelSpace X] in
/-- König's argument. An arbitrarily long path always has a successor
with the same property, even though degrees may be unbounded globally. -/
theorem ray_of_long (G : LocallyFinite R) (h : ∀ n, Long R A n x) :
    ∃ z, z 0 = x ∧ Ray R z ∧ ∀ i, A (z i) := by
  let Good (v : X) := ∀ n, Long R A n v
  have step (v : Subtype Good) : ∃ w : Subtype Good, R v.val w.val := by
    by_contra bad
    have late : ∀ᶠ n in atTop, ∀ y ∈ {y | R v.val y}, ¬ Long R A (n+1) y := by
      apply (G.finite v.val).eventually_all.mpr
      intro y hy
      have hn : ¬ ∀ n, Long R A n y := fun gy => bad ⟨⟨y,gy⟩,hy⟩
      obtain ⟨k,hk⟩ := not_forall.mp hn
      exact (eventually_ge_atTop k).mono fun n l hn => hk (hn.shorten (by omega))
    obtain ⟨n,hn⟩ := late.exists
    obtain ⟨y,e,j⟩ := (extend_iff.mp (v.prop (n+2))).2
    exact hn y e j
  choose next ok using step
  let z (n : ℕ) := next^[n] (⟨x,h⟩ : Subtype Good)
  refine ⟨fun n => (z n).val,rfl,fun i => ?_,fun i => ((z i).prop 1).start⟩
  simpa only [z, Function.iterate_succ_apply'] using ok (z i)

end SubexponentialRanks
