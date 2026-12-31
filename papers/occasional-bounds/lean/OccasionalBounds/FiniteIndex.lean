import OccasionalBounds.Basic

/-!
# Section 4. Extending a finite exhaustion across finitely many classes

The union of the stages of `H` plays the role of `F`. Retain the first
point of each such class in the listing at `x`. On the saturation of `u`
there are finitely many retained points, with no uniform bound required.
-/

open Set Filter
open scoped Classical

namespace OccasionalBounds

namespace FiniteIndex

variable {X : Type} [MeasurableSpace X] {E : Setoid X} (D : Listing E) (H : Chain X)

/-- Keep precisely the indices not joined to any earlier entry at any stage. -/
def keep (x : X) (i : ℕ) : Prop :=
  ∀ j, j < i → ¬ ∃ n, (H.stage n).r (D.atIndex x j) (D.atIndex x i)

/-- The paper's `T(x)`, with one point for each class of the union of the stages. -/
def reps (x : X) : Set X :=
  {a | ∃ i, keep D H x i ∧ D.atIndex x i = a}

theorem measurable_keep (i : ℕ) : Measurable fun x => keep D H x i := by
  refine Measurable.forall fun j => Measurable.imp measurable_const (Measurable.not ?_)
  exact Measurable.exists fun n => (H.stage n).test.comp ((D.borel j).prodMk (D.borel i))

theorem self_mem_reps (x : X) : x ∈ reps D H x :=
  ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), D.first x⟩

theorem reps_related {x a : X} (h : a ∈ reps D H x) : E.r x a := by
  obtain ⟨i, _, rfl⟩ := h
  exact D.related x i

/-- Two retained representatives that merge must be the same point. -/
theorem reps_unique {x a b : X} (ha : a ∈ reps D H x) (hb : b ∈ reps D H x)
    {n : ℕ} (hab : (H.stage n).r a b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hj i hij ⟨n, hab⟩)
  · rw [hij]
  · exact False.elim (hi j hij ⟨n, (H.stage n).iseqv.symm hab⟩)

/-- The least index whose entry eventually joins `y` survives the test. -/
theorem reps_cover {x y : X} (hxy : E.r x y) :
    ∃ a ∈ reps D H x, ∃ n, (H.stage n).r a y := by
  have h : ∃ i n, (H.stage n).r (D.atIndex x i) y := by
    obtain ⟨i, rfl⟩ := D.locate hxy
    exact ⟨i, 0, (H.stage 0).iseqv.refl _⟩
  obtain ⟨n, hn⟩ := Nat.find_spec h
  refine ⟨_, ⟨Nat.find h, ?_, rfl⟩, n, hn⟩
  rintro j hj ⟨m, hm⟩
  exact Nat.find_min h hj ⟨max m n, (H.stage (max m n)).iseqv.trans
    (H.later (le_max_left _ _) hm) (H.later (le_max_right _ _) hn)⟩

/-- A bound at any one point of the class suffices for finiteness of `T(x)`. -/
theorem reps_finite {u : X → Prop}
    (small : ∀ x, u x → ∃ q : ℕ, ∀ z : Fin (q + 1) → X, (∀ i, E.r x (z i)) →
      ∃ i j, i ≠ j ∧ ∃ n, (H.stage n).r (z i) (z j))
    {x : X} (hx : Sat E u x) : (reps D H x).Finite := by
  obtain ⟨y, hxy, hy⟩ := hx
  obtain ⟨q, hq⟩ := small y hy
  by_contra hinf
  let e := Set.Infinite.natEmbedding (reps D H x) hinf
  obtain ⟨i, j, hij, n, hn⟩ := hq (fun i => (e i.val).val) fun i =>
    E.iseqv.trans (E.iseqv.symm hxy) (reps_related D H (e i.val).property)
  have he := reps_unique D H (e i.val).property (e j.val).property hn
  exact hij (Fin.ext (e.injective (Subtype.ext he)))

/-- The union of the level-`n` classes of the retained representatives. -/
def layer (n : ℕ) (x : X) : Set X :=
  {y | ∃ a ∈ reps D H x, (H.stage n).r a y}

theorem self_mem_layer (n : ℕ) (x : X) : x ∈ layer D H n x :=
  ⟨x, self_mem_reps D H x, (H.stage n).iseqv.refl _⟩

theorem layer_finite {x : X} (hx : (reps D H x).Finite) (n : ℕ) : (layer D H n x).Finite := by
  refine (hx.biUnion (t := fun a => {y | (H.stage n).r a y})
    (fun a _ => (H.stage n).fin a)).subset ?_
  rintro y ⟨a, ha, hay⟩
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hay⟩

theorem measurable_mem_layer {Y : Type} [MeasurableSpace Y] {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable fun t => g t ∈ layer D H n (f t) := by
  have e : (fun t => g t ∈ layer D H n (f t)) =
      fun t => ∃ i, keep D H (f t) i ∧ (H.stage n).r (D.atIndex (f t) i) (g t) := by
    funext t
    apply propext
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, ha⟩
      exact ⟨i, hi, ha⟩
    · rintro ⟨i, hi, ha⟩
      exact ⟨_, ⟨i, hi, rfl⟩, ha⟩
  rw [e]
  exact Measurable.exists fun i => ((measurable_keep D H i).comp hf).and
    ((H.stage n).test.comp (((D.borel i).comp hf).prodMk hg))

variable (sub : ∀ n x y, (H.stage n).r x y → E.r x y)

include sub in
theorem layer_related {n : ℕ} {x y : X} (h : y ∈ layer D H n x) : E.r x y := by
  obtain ⟨a, ha, hay⟩ := h
  exact E.iseqv.trans (reps_related D H ha) (sub n a y hay)

include sub in
theorem measurable_subset {Y : Type} [MeasurableSpace Y] {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable fun t => layer D H n (f t) ⊆ layer D H n (g t) := by
  have e : (fun t => layer D H n (f t) ⊆ layer D H n (g t)) =
      fun t => ∀ z, E.r (f t) z → z ∈ layer D H n (f t) → z ∈ layer D H n (g t) := by
    funext t
    exact propext ⟨fun h _ _ hz => h hz, fun h _ hz => h _ (layer_related D H sub hz) hz⟩
  rw [e]
  exact D.all hf fun _ hz =>
    (measurable_mem_layer D H hf hz n).imp (measurable_mem_layer D H hg hz n)

include sub in
theorem measurable_eq (n : ℕ) :
    Measurable fun z : X × X => layer D H n z.1 = layer D H n z.2 := by
  simp only [Set.Subset.antisymm_iff]
  exact (measurable_subset D H sub measurable_fst measurable_snd n).and
    (measurable_subset D H sub measurable_snd measurable_fst n)

/-- The next layer is the saturation of the current one by the next stage. -/
theorem layer_next (n : ℕ) (x : X) :
    layer D H (n + 1) x = {z | ∃ a ∈ layer D H n x, (H.stage (n + 1)).r a z} := by
  ext z
  constructor
  · rintro ⟨a, ha, haz⟩
    exact ⟨a, ⟨a, ha, (H.stage n).iseqv.refl _⟩, haz⟩
  · rintro ⟨a, ⟨b, hb, hba⟩, haz⟩
    exact ⟨b, hb, (H.stage (n + 1)).iseqv.trans (H.step n b a hba) haz⟩

/-- Once each representative at `x` joins one at `y`, the whole layer at
`x` lies in the layer at `y`. The finite list allows one common time. -/
theorem eventually_subset {x y : X} (hx : (reps D H x).Finite) (hxy : E.r x y) :
    ∀ᶠ n in atTop, layer D H n x ⊆ layer D H n y := by
  have h : ∀ᶠ n in atTop, ∀ a ∈ reps D H x, a ∈ layer D H n y := by
    refine hx.eventually_all.mpr fun a ha => ?_
    have hya := E.iseqv.trans (E.iseqv.symm hxy) (reps_related D H ha)
    obtain ⟨b, hb, m, hm⟩ := reps_cover D H hya
    exact (eventually_ge_atTop m).mono fun _ hmn => ⟨b, hb, H.later hmn hm⟩
  refine h.mono fun n hn z hz => ?_
  obtain ⟨a, ha, haz⟩ := hz
  obtain ⟨b, hb, hba⟩ := hn a ha
  exact ⟨b, hb, (H.stage n).iseqv.trans hba haz⟩

/-- Equality of layers on the saturated domain, with singletons outside it. -/
def stage [MeasurableEq X] (sub : ∀ n x y, (H.stage n).r x y → E.r x y)
    (s : X → Prop) (ms : Measurable s) (fin : ∀ x, s x → (reps D H x).Finite)
    (n : ℕ) : Part X where
  r x y := x = y ∨ s x ∧ s y ∧ layer D H n x = layer D H n y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy, he⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx, he.symm⟩
    · rintro x y z (rfl | ⟨hx, hy, hxy⟩) hyz
      · exact hyz
      rcases hyz with rfl | ⟨_, hz, he⟩
      · exact Or.inr ⟨hx, hy, hxy⟩
      · exact Or.inr ⟨hx, hz, hxy.trans he⟩
  test := (measurable_fst.eq measurable_snd).or ((ms.comp measurable_fst).and
    ((ms.comp measurable_snd).and (measurable_eq D H sub n)))
  fin x := by
    by_cases hx : s x
    · refine (layer_finite D H (fin x hx) n).subset ?_
      rintro y (rfl | ⟨_, _, he⟩)
      · exact self_mem_layer D H n x
      · rw [he]
        exact self_mem_layer D H n y
    · refine (Set.finite_singleton x).subset ?_
      rintro y (rfl | ⟨hs, _⟩)
      · exact Set.mem_singleton _
      · exact absurd hs hx

end FiniteIndex

open FiniteIndex

/-- Section 4, proof of Theorem B. Extend a Borel finite exhaustion on
classes with finite index, even if the index bound varies by point.
The pigeonhole hypothesis is needed only at points of `u`. -/
theorem finiteIndex {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
    (D : Listing E) (H : Chain X)
    (sub : ∀ n x y, (H.stage n).r x y → E.r x y)
    (u : X → Prop) (mu : Measurable u)
    (small : ∀ x, u x → ∃ q : ℕ, ∀ z : Fin (q + 1) → X, (∀ i, E.r x (z i)) →
      ∃ i j, i ≠ j ∧ ∃ n, (H.stage n).r (z i) (z j)) :
    OnDomain E (Sat E u) := by
  have ms : Measurable (Sat E u) :=
    D.some (p := fun _ y => u y) measurable_id fun _ hg => mu.comp hg
  have fin : ∀ x, Sat E u x → (reps D H x).Finite :=
    fun _ hx => reps_finite D H small hx
  refine ⟨ms, ⟨stage D H sub (Sat E u) ms fin, ?_⟩, ?_⟩
  · rintro n x y (rfl | ⟨hx, hy, he⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hx, hy, ?_⟩
      rw [layer_next, layer_next, he]
  · intro x hx y
    constructor
    · intro hxy
      have hy : Sat E u y := by
        obtain ⟨z, hxz, hz⟩ := hx
        exact ⟨z, E.iseqv.trans (E.iseqv.symm hxy) hxz, hz⟩
      obtain ⟨n, hn, hm⟩ := ((eventually_subset D H (fin x hx) hxy).and
        (eventually_subset D H (fin y hy) (E.iseqv.symm hxy))).exists
      exact ⟨n, Or.inr ⟨hx, hy, Set.Subset.antisymm hn hm⟩⟩
    · rintro ⟨n, rfl | ⟨_, _, he⟩⟩
      · exact E.iseqv.refl _
      · apply layer_related D H sub (n := n)
        rw [he]
        exact self_mem_layer D H n y

end OccasionalBounds
