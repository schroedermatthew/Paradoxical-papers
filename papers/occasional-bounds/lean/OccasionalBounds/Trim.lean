import OccasionalBounds.Balls

/-! # §5. Last levels of bounded diameter and the ball condition

For a hyperfinite subrelation, at time t keep the last level at most t
whose entire cell has diameter at most t. Members of this cell see the
same cells at every later level. The resulting partitions increase.
-/

noncomputable section
open Set Filter
open scoped Classical

namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

namespace Trim

variable (B : Geometry E)

/-- The test is on all pairs of the cell, not only distances from its base. -/
def Fits (P : Part X) (t : ℕ) (x : X) : Prop :=
  ∀ u, P.r x u → ∀ v, P.r x v → v ∈ B.W t u

/-- Countably many pairs of addresses suffice for each diameter test. -/
theorem measurable_fits (D : Listing E) (P : Part X)
    (sub : ∀ x y, P.r x y → E.r x y) (t : ℕ) : Measurable (Fits B P t) := by
  have he : Fits B P t = fun x =>
      ∀ i, P.r x (D.atIndex x i) → ∀ j, P.r x (D.atIndex x j) →
        D.atIndex x j ∈ B.W t (D.atIndex x i) := by
    funext x
    apply propext
    constructor
    · exact fun h i hi j hj => h _ hi _ hj
    · intro h u hu v hv
      obtain ⟨i,rfl⟩ := D.locate (sub _ _ hu)
      obtain ⟨j,rfl⟩ := D.locate (sub _ _ hv)
      exact h i hu j hv
  rw [he]
  exact Measurable.forall fun i =>
    (P.test.comp (measurable_id.prodMk (D.borel i))).imp (Measurable.forall fun j =>
      (P.test.comp (measurable_id.prodMk (D.borel j))).imp
        ((B.borel t).comp ((D.borel i).prodMk (D.borel j))))

theorem fits_of_related {P : Part X} {t : ℕ} {x y : X}
    (h : P.r x y) (hf : Fits B P t x) : Fits B P t y :=
  fun u hu v hv => hf u (P.trans h hu) v (P.trans h hv)

/-- Each particular finite class eventually passes the diameter test. -/
theorem eventually_fits (P : Part X) (sub : ∀ x y, P.r x y → E.r x y) (x : X) :
    ∀ᶠ t in atTop, Fits B P t x := by
  unfold Fits
  exact (P.fin x).eventually_all.mpr fun u hu =>
    (P.fin x).eventually_all.mpr fun v hv =>
      B.large u v (sub u v (P.trans (P.symm hu) hv))

variable (H : Chain X)

/-- The selected level at time t. -/
def last (t : ℕ) (x : X) : ℕ :=
  Nat.findGreatest (fun k => Fits B (H.stage k) t x) t

variable (zero : ∀ x y, (H.stage 0).r x y → x = y)

include zero in
theorem fits_last (t : ℕ) (x : X) : Fits B (H.stage (last B H t x)) t x := by
  apply Nat.findGreatest_spec (P := fun k => Fits B (H.stage k) t x) (m := 0) (Nat.zero_le t)
  intro u hu v hv
  rw [← zero x u hu,← zero x v hv]
  exact B.self t x

include zero in
/-- Each selected cell has one level in common. For the reverse inequality,
    use that the two points remain related at the second point's level. -/
theorem same_last (t : ℕ) {x y : X} (h : (H.stage (last B H t x)).r x y) :
    last B H t x = last B H t y := by
  have hle : last B H t x ≤ last B H t y :=
    Nat.le_findGreatest (Nat.findGreatest_le _) (fits_of_related B h (fits_last B H zero t x))
  have hy := H.later hle h
  exact le_antisymm hle (Nat.le_findGreatest (Nat.findGreatest_le _)
    (fits_of_related B ((H.stage _).symm hy) (fits_last B H zero t y)))

include zero in
/-- For measurability it suffices to test whether some eligible level
    contains the pair, since the last eligible class contains all of them. -/
theorem selected_iff (t : ℕ) (x y : X) :
    (H.stage (last B H t x)).r x y ↔
      ∃ k, k ≤ t ∧ Fits B (H.stage k) t x ∧ (H.stage k).r x y := by
  constructor
  · exact fun h => ⟨last B H t x,Nat.findGreatest_le _,fits_last B H zero t x,h⟩
  · exact fun ⟨_,hk,hf,h⟩ => H.later (Nat.le_findGreatest hk hf) h

variable (D : Listing E) (sub : ∀ n x y, (H.stage n).r x y → E.r x y)

/-- Section 5, the Borel partition at time t. -/
def part (t : ℕ) : Part X where
  r x y := (H.stage (last B H t x)).r x y
  iseqv := by
    constructor
    · exact fun x => (H.stage _).refl x
    · intro x y h
      rw [← same_last B H zero t h]
      exact (H.stage _).symm h
    · intro x y z hxy hyz
      rw [← same_last B H zero t hxy] at hyz
      exact (H.stage _).trans hxy hyz
  test := by
    simp_rw [selected_iff B H zero]
    exact Measurable.exists fun k => measurable_const.and
      (((measurable_fits B D (H.stage k) (sub k) t).comp measurable_fst).and (H.stage k).test)
  fin x := (H.stage _).fin x

/-- A previously eligible level is still eligible at the next time. -/
def chain : Chain X where
  stage := part B H zero D sub
  step := by
    intro t x y h
    have hf := fits_last B H zero t x
    have hf' : Fits B (H.stage (last B H t x)) (t+1) x :=
      fun u hu v hv => B.mono (Nat.le_succ t) (hf u hu v hv)
    exact H.later (Nat.le_findGreatest
      ((Nat.findGreatest_le _).trans (Nat.le_succ t)) hf') h

end Trim

/-- Section 5, Corollary 3. Replace any hyperfinite exhaustion by one
    whose cells have diameter at most t at time t. -/
theorem trim [StandardBorelSpace X] (D : Listing E) (B : Geometry E) {K : Setoid X}
    (sub : ∀ x y, K.r x y → E.r x y) (hf : Hyperfinite K) :
    ∃ H : Chain X, (∀ x y, K.r x y ↔ ∃ t, (H.stage t).r x y) ∧
      ∀ t x y, (H.stage t).r x y → y ∈ B.W t x := by
  obtain ⟨J,hJ⟩ := hf
  let H := Chain.start J
  have hH : ∀ x y, K.r x y ↔ ∃ n, (H.stage n).r x y := Chain.start_exhausts hJ
  have zero : ∀ x y, (H.stage 0).r x y → x = y := fun _ _ h => h
  have hs : ∀ n x y, (H.stage n).r x y → E.r x y :=
    fun n x y h => sub _ _ ((hH x y).mpr ⟨n,h⟩)
  refine ⟨Trim.chain B H zero D hs,?_,?_⟩
  · intro x y
    constructor
    · intro hxy
      obtain ⟨n,hn⟩ := (hH x y).mp hxy
      obtain ⟨t,ht,hf⟩ := ((eventually_ge_atTop n).and
        (Trim.eventually_fits B (H.stage n) (hs n) x)).exists
      exact ⟨t,(Trim.selected_iff B H zero t x y).mpr ⟨n,ht,hf,hn⟩⟩
    · rintro ⟨t,ht⟩
      exact (hH x y).mpr ⟨Trim.last B H t x,ht⟩
  · intro t x y h
    exact Trim.fits_last B H zero t x x ((H.stage _).refl _) y h

/-- Section 5, the last passage to condition 3 on a fixed piece. At each
    radius one hyperfinite subrelation works on the whole piece. -/
theorem ballCondition_of_local [StandardBorelSpace X] (D : Listing E) (B : Geometry E)
    (q : ℕ) (hq : 0 < q)
    (h : ∀ r : ℕ, ∃ K : Setoid X, (∀ x y, K.r x y → E.r x y) ∧ Hyperfinite K ∧
      ∀ x (z : Fin (q+1) → X), (∀ i, z i ∈ B.W (r+1) x) →
        ∃ i j, i ≠ j ∧ K.r (z i) (z j)) : BallCondition B := by
  choose K sub hf few using h
  choose H exhaust diam using fun r => trim D B (sub r) (hf r)
  refine ⟨fun r => (H r).stage,?_,fun r t => ⟨t,diam r t⟩,
    fun x => ⟨q,hq,fun r => ?_⟩⟩
  · exact fun r t x y hxy => sub r x y ((exhaust r x y).mpr ⟨t,hxy⟩)
  have fin := B.finite (r+1) x
  have pairs : ∀ᶠ t in atTop, ∀ y ∈ B.W (r+1) x, ∀ z ∈ B.W (r+1) x,
      (K r).r y z → ((H r).stage t).r y z := by
    refine fin.eventually_all.mpr fun y _ => fin.eventually_all.mpr fun z _ => ?_
    by_cases hyz : (K r).r y z
    · exact ((H r).eventually_in ((exhaust r y z).mp hyz)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ he => (hyz he).elim
  filter_upwards [pairs] with t ht
  intro z hz
  obtain ⟨i,j,hij,he⟩ := few r x z hz
  exact ⟨i,j,hij,ht _ (hz i) _ (hz j) he⟩

end OccasionalBounds
