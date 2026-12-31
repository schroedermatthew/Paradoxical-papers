import Paper7.BarrierLaw

/-!
# Paper 7, §12.4. Distance walks from a single interior

A good sample has all its internal vertices covered at once. The proof
below descends to an empty type and only then chooses the requested walk.
The projection to rooted types is allowed to identify distinct vertices.
-/

open MeasureTheory Function

namespace Paper7.Barrier

variable {Ω C Y : Type} [MeasurableSpace Ω] [Fintype C] {μ : Measure Ω}
  {L : InteriorLaw C μ} {K : ℕ} {step : C → Y → Y} {d : Y → ℕ}

/-- Two elementary properties of the distance to a complete section. -/
structure GraphDistance (step : C → Y → Y) (d : Y → ℕ) : Prop where
  upper : ∀ i x, d x ≤ d (step i x) + 1
  closer : ∀ x, 0 < d x → ∃ i, d (step i x) + 1 = d x

/-- The type is stored in reverse order. -/
def heightLabel : List Bool → ℕ
  | [] => 0
  | true::w => heightLabel w + 1
  | false::w => heightLabel w - 1

/-- The geometric and distance data of a rooted interior. For a positive
label all steps stay in the interior. At a zero label there is a reserved
edge whose exterior endpoint passes the distance test at zero flow. -/
structure Interior (L : InteriorLaw C μ) (step : C → Y → Y) (d : Y → ℕ) (K : ℕ) where
  pt : Ω → Y
  word : Ω → List Bool
  child : Ω → Bool → C
  append : ∀ x b, word (L.turn (child x b) x) = b :: word x
  projects : ∀ x b, pt (L.turn (child x b) x) = step (child x b) (pt x)
  parent : ∀ x, word x ≠ [] → ∃ i, word (L.turn i x) = (word x).tail
  covered : ∀ x, L.hole x = 0 → 0 < d (pt x)
  closed : ∀ x i, 0 < heightLabel (word x) →
    ∃ j, pt (L.turn j x) = step i (pt x) ∧
      heightLabel (word x) ≤ heightLabel (word (L.turn j x)) + 1
  reserved : ∀ x, heightLabel (word x) = 0 → (∀ i, L.cost i x = 0) →
    ∃ i, d (step i (pt x)) ≤ K

def InteriorLaw.Safe (L : InteriorLaw C μ) (x : Ω) : Prop :=
  ∀ w : List C, L.Good (w.foldr L.turn x)

theorem InteriorLaw.Safe.reroot {x : Ω} (h : L.Safe x) (i : C) : L.Safe (L.turn i x) := by
  intro w
  simpa using h (w ++ [i])

/-- Admissible profiles may stay level. -/
def Profile (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ j, a (j+1) ≤ a j + 1 ∧ a j ≤ a (j+1) + 1

/-- The least value above or at a with the parity of j. -/
def parityLift (a : ℕ → ℕ) (j : ℕ) := a j + (j + a j) % 2

theorem parity_step {a : ℕ → ℕ} (ha : Profile a) (j : ℕ) :
    parityLift a (j+1) = parityLift a j + 1 ∨
    parityLift a j = parityLift a (j+1) + 1 := by
  obtain ⟨h₁,h₂⟩ := ha.2 j
  unfold parityLift
  omega

namespace Interior

variable (T : Interior L step d K)

/-- A good sample can be rooted at the empty type. -/
theorem empty_type [IsProbabilityMeasure μ] : ∃ x, L.Safe x ∧ T.word x = [] := by
  obtain ⟨x,hx⟩ := L.full
  suffices ∀ m : ℕ, ∀ y, (T.word y).length = m → L.Safe y →
      ∃ z, L.Safe z ∧ T.word z = [] from this _ x rfl hx
  intro m
  induction m with
  | zero =>
    intro y hy h
    exact ⟨y,h,List.length_eq_zero_iff.mp hy⟩
  | succ m ih =>
    intro y hy h
    obtain ⟨i,hi⟩ := T.parent y (by intro he; simp [he] at hy)
    exact ih (L.turn i y) (by rw [hi,List.length_tail,hy]; omega) (h.reroot i)

/-- The lower bound follows a shortest route to the omitted set. -/
theorem lower (hd : GraphDistance step d) (x : Ω) (safe : L.Safe x) :
    heightLabel (T.word x) + 1 ≤ d (T.pt x) := by
  generalize hm : d (T.pt x) = m
  induction m generalizing x with
  | zero =>
    have := T.covered x (safe []).1
    omega
  | succ m ih =>
    by_cases h : 0 < heightLabel (T.word x)
    · obtain ⟨i,hi⟩ := hd.closer (T.pt x) (by omega)
      obtain ⟨j,hj,hz⟩ := T.closed x i h
      have prev := ih (L.turn j x) (safe.reroot j) (by rw [hj]; omega)
      omega
    · omega

/-- The upper bound follows zero children until a reserved position exists. -/
theorem upper (hd : GraphDistance step d) (x : Ω) (safe : L.Safe x) :
    d (T.pt x) ≤ heightLabel (T.word x) + 1 + K := by
  generalize hm : heightLabel (T.word x) = m
  induction m generalizing x with
  | zero =>
    obtain ⟨i,hi⟩ := T.reserved x hm (safe []).2
    have := hd.upper i (T.pt x)
    omega
  | succ m ih =>
    have prev := ih (L.turn (T.child x false) x) (safe.reroot _)
      (by rw [T.append,heightLabel,hm]; omega)
    rw [T.projects] at prev
    have := hd.upper (T.child x false) (T.pt x)
    omega

/-- The label sequence of the chosen ray is the parity-adjusted profile. -/
def follow (x : Ω) (a : ℕ → ℕ) : ℕ → Ω
  | 0 => x
  | j+1 =>
    let y := follow x a j
    L.turn (T.child y (decide (parityLift a j < parityLift a (j+1)))) y

theorem follow_safe {x : Ω} (hx : L.Safe x) (a : ℕ → ℕ) (j : ℕ) :
    L.Safe (T.follow x a j) := by
  induction j with
  | zero => exact hx
  | succ j ih => exact ih.reroot _

theorem follow_label {x : Ω} (h : T.word x = []) {a : ℕ → ℕ} (ha : Profile a) (j : ℕ) :
    heightLabel (T.word (T.follow x a j)) = parityLift a j ∧
      (T.word (T.follow x a j)).length = j := by
  induction j with
  | zero => simp [follow,h,heightLabel,parityLift,ha.1]
  | succ j ih =>
    simp only [follow,T.append,List.length_cons,ih.2,and_true]
    rcases parity_step ha j with e|e
    · rw [decide_eq_true (by omega),heightLabel,ih.1,e]
    · rw [decide_eq_false (by omega),heightLabel,ih.1,e]
      omega

theorem follows (x : Ω) (a : ℕ → ℕ) (j : ℕ) :
    ∃ i, step i (T.pt (T.follow x a j)) = T.pt (T.follow x a (j+1)) :=
  ⟨_,(T.projects _ _).symm⟩

theorem bounds (hd : GraphDistance step d) {x : Ω} (hx : L.Safe x) (h : T.word x = [])
    {a : ℕ → ℕ} (ha : Profile a) (j : ℕ) :
    a j + 1 ≤ d (T.pt (T.follow x a j)) ∧ d (T.pt (T.follow x a j)) ≤ a j + (K+2) := by
  have safe := T.follow_safe hx a j
  have lo := T.lower hd _ safe
  have up := T.upper hd _ safe
  rw [(T.follow_label h ha j).1] at lo up
  unfold parityLift at lo up
  omega

end Interior

/-- The conclusion of Theorem 2, with constant B. -/
def Tracks (step : C → Y → Y) (d : Y → ℕ) (B : ℕ) : Prop :=
  ∃ x : Y, ∀ a, Profile a → ∃ y : ℕ → Y, y 0 = x ∧
    (∀ j, ∃ i, step i (y j) = y (j+1)) ∧ ∀ j, a j + 1 ≤ d (y j) ∧ d (y j) ≤ a j + B

/-- One root works before the profile is chosen. -/
theorem Interior.distance_walks [IsProbabilityMeasure μ]
    (T : Interior L step d K) (hd : GraphDistance step d) : Tracks step d (K+2) := by
  obtain ⟨x,hx,h⟩ := T.empty_type
  exact ⟨T.pt x,fun a ha => ⟨fun j => T.pt (T.follow x a j),rfl,T.follows x a,T.bounds hd hx h ha⟩⟩

omit [Fintype C] in
/-- Transfer through an equivariant map preserving distance. -/
theorem Tracks.map {Y' : Type} {step' : C → Y' → Y'} {d' : Y' → ℕ} (h : Tracks step d K)
    (φ : Y → Y') (he : ∀ i x, φ (step i x) = step' i (φ x))
    (hd : ∀ x, d' (φ x) = d x) : Tracks step' d' K := by
  obtain ⟨x,hx⟩ := h
  refine ⟨φ x,fun a ha => ?_⟩
  obtain ⟨y,rfl,walk,bounds⟩ := hx a ha
  refine ⟨fun i => φ (y i),rfl,fun j => ?_,fun j => by rw [hd]; exact bounds j⟩
  obtain ⟨i,hi⟩ := walk j
  exact ⟨i, by rw [← he,hi]⟩

end Paper7.Barrier
