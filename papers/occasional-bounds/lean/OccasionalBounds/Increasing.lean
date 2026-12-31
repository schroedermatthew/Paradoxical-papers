import OccasionalBounds.Product
import OccasionalBounds.Paths

/-! # §3. Increasing unions and their finite tests -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

namespace Chain
/-- Insert equality to ensure that at least one level is always available. -/
def start [MeasurableEq X] (H : Chain X) : Chain X where
  stage := fun n => match n with
    | 0 => discrete X
    | i + 1 => H.stage i
  step := by
    rintro (_ | n) x y h
    · change x = y at h
      exact h ▸ (H.stage 0).refl x
    · exact H.step n x y h

theorem start_exhausts [MeasurableEq X] {H : Chain X} {K : Setoid X}
    (h : ∀ x y, K.r x y ↔ ∃ n, (H.stage n).r x y) (x y : X) :
    K.r x y ↔ ∃ n, ((start H).stage n).r x y := by
  constructor
  · intro hxy
    obtain ⟨n,hn⟩ := (h x y).mp hxy
    exact ⟨n+1,hn⟩
  · rintro ⟨(_ | n),hn⟩
    · change x = y at hn
      exact hn ▸ K.refl x
    · exact (h x y).mpr ⟨n,hn⟩

variable (H : Chain X)

theorem eventually_in {x y : X} (h : ∃ i, (H.stage i).r x y) :
    ∀ᶠ i in atTop, (H.stage i).r x y := by
  obtain ⟨j,hj⟩ := h
  exact (eventually_ge_atTop j).mono (fun _ e => H.later e hj)

/-- A fixed finite set inside a single class is eventually captured at once. -/
theorem together (x : X) (A : Set X) (f : A.Finite)
    (s : ∀ y ∈ A, ∃ i, (H.stage i).r x y) :
    ∀ᶠ t in atTop, Few (H.stage t) 1 A := by
  let : Finite A := f.to_subtype
  have e : ∀ᶠ t in atTop, ∀ y : A, (H.stage t).r x y.val :=
    eventually_all.mpr (fun y => H.eventually_in (s _ y.prop))
  filter_upwards [e] with t ht
  intro z hz
  exact ⟨0,1,by decide,(H.stage t).trans ((H.stage t).symm (ht ⟨_,hz 0⟩)) (ht ⟨_,hz 1⟩)⟩
end Chain

/-- §2, condition 1. At stage n intersect the finite test with Lₙ.
The selected representative and its point are already Lₙ-related. -/
theorem increasing_product [StandardBorelSpace X] (D : Listing E) (h : IncreasingUnion E) :
    ProductConclusion E := by
  obtain ⟨L,finite,inc,exhaust⟩ := h
  choose H₀ h₀ using finite
  let H n := (H₀ n).start
  have hH (n) (x y) : (L n).r x y ↔ ∃ i, ((H n).stage i).r x y :=
    Chain.start_exhausts (h₀ n) x y
  let W : Windows E := {
    W := fun n x => D.geometry.positive.W n x ∩ {y | (L n).r x y}
    finite := fun n x => (D.geometry.positive.finite n x).subset inter_subset_left
    borel := fun n => by
      refine (D.geometry.positive.borel n).and ?_
      change Measurable fun z : X × X => (L n).r z.1 z.2
      simp_rw [hH n]
      exact Measurable.exists fun t => ((H n).stage t).test
    sub := fun _ _ _ e => D.geometry.positive.sub _ _ _ e.1
    large := fun x y e => by
      obtain ⟨i,hi⟩ := (exhaust x y).mp e
      filter_upwards [D.geometry.positive.large _ _ e,eventually_ge_atTop i] with j hj le
      refine ⟨hj,?_⟩
      change (L j).r x y
      clear hj
      induction j,le using Nat.le_induction with
      | base => exact hi
      | succ t _ ih => exact inc t _ _ ih }
  let ok (n : ℕ) (S : Stage E n) := ∀ a b, S.F.r a b → (L n).r a.1 b.1
  suffices Nonempty (Method E) from this.some.product D
  refine ⟨⟨W,fun _ => 1,measurable_const,ok,?_,?_⟩⟩
  · exact fun a b (e : a = b) => e ▸ (L 0).refl _
  intro n S old P
  let M : Menu E n := {
    Q := fun _ => (H n).stage
    sub := fun _ t x y a => (exhaust x y).mpr ⟨n,(hH n x y).mpr ⟨t,a⟩⟩
    same := fun _ _ _ => rfl
    early := fun _ _ _ _ => rfl }
  have within (a : X × Seq) : (L n).r a.1 (P.p a) := by
    obtain ⟨_,e⟩ := P.hit a
    exact old _ _ e
  refine ⟨M,?_,?_⟩
  · intro a b e
    have mid := (hH n (P.p a) (P.p b)).mpr ⟨a.2 n,e.2⟩
    exact inc n _ _ ((L n).trans (within a) ((L n).trans mid ((L n).symm (within b))))
  · intro x v
    apply (H n).together x _ (candidates_finite P W x v)
    rintro _ ⟨a,ha,rfl⟩
    exact (hH n _ _).mp ((L n).trans ha.1.2 (within a))

end OccasionalBounds
