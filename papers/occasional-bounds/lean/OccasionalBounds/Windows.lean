import OccasionalBounds.Merge

/-! # §3, equations (3)–(4). Finite sets of representatives and Borel cutoffs -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X} {n : ℕ}

/-- A set meets at most q cells iff no q+1 of its points lie in distinct cells. -/
def Few (P : Part X) (q : ℕ) (A : Set X) : Prop :=
  ∀ z : Fin (q+1) → X, (∀ i, z i ∈ A) → ∃ i j, i ≠ j ∧ P.r (z i) (z j)

theorem Few.subset {P : Part X} {q : ℕ} {A B : Set X} (h : Few P q B) (s : A ⊆ B) :
    Few P q A := fun z hz => h z (fun i => s (hz i))

/-- Finite Borel windows eventually containing each related point. -/
structure Windows (E : Setoid X) where
  W : ℕ → X → Set X
  finite : ∀ n x, (W n x).Finite
  borel : ∀ n, Measurable fun p : X × X => p.2 ∈ W n p.1
  sub : ∀ n x y, y ∈ W n x → E.r x y
  large : ∀ x y, E.r x y → ∀ᶠ n in atTop, y ∈ W n x

variable {S : Stage E n} (P : S.Pick) (M : Menu E n) (W : Windows E)

def candidates (x : X) (v : Seq) : Set X :=
  P.p '' (W.W n x ×ˢ {w | J n v w})

theorem candidates_finite (x : X) (v : Seq) : (candidates P W x v).Finite :=
  ((W.finite _ _).prod (J.finite _ _)).image P.p

theorem candidates_sub (x : X) (v : Seq) : candidates P W x v ⊆ {y | E.r x y} := by
  rintro _ ⟨z,h,rfl⟩
  obtain ⟨_,e⟩ := P.hit z
  exact E.trans (W.sub _ _ _ h.1) (S.base _ _ e)

/-- Countably many tests suffice, using the enumerated class and
the finite parameter class of a fixed continuation. -/
theorem measurable_few (D : Listing E) (v : Seq) (Q : Part X) (q : ℕ) :
    Measurable fun x => Few Q q (candidates P W x v) := by
  let I := ℕ × {w // J n v w}
  let : Finite {w // J n v w} := (J.finite n v).to_subtype
  let f (i : I) (x : X) : X × Seq := (D.atIndex x i.1,i.2.val)
  have mf (i : I) : Measurable (f i) := (D.borel i.1).prodMk measurable_const
  let active (i : I) (x : X) := (f i x).1 ∈ W.W n x
  have ma (i) : Measurable (active i) :=
    (W.borel n).comp (measurable_id.prodMk (mf i).fst)
  have e : (fun x => Few Q q (candidates P W x v)) =
      fun x => ∀ a : Fin (q+1) → I, (∀ i, active (a i) x) →
        ∃ i j, i ≠ j ∧ Q.r (P.p (f (a i) x)) (P.p (f (a j) x)) := by
    funext x
    apply propext
    constructor
    · intro h a ha
      exact h (fun i => P.p (f (a i) x)) (fun i => ⟨f (a i) x,⟨ha i,(a i).2.prop⟩,rfl⟩)
    · intro h z hz
      have pre (i) : ∃ k : I, active k x ∧ P.p (f k x) = z i := by
        obtain ⟨⟨y,w⟩,⟨hy,hw⟩,e⟩ := hz i
        obtain ⟨a,rfl⟩ := D.locate (W.sub _ _ y hy)
        exact ⟨(a,⟨w,hw⟩),hy,e⟩
      choose a ha he using pre
      obtain ⟨i,j,ij,hij⟩ := h a ha
      exact ⟨i,j,ij,by rwa [he,he] at hij⟩
  rw [e]
  refine Measurable.forall fun a => (Measurable.forall fun i => ma (a i)).imp ?_
  exact Measurable.exists fun i => Measurable.exists fun j => measurable_const.and
    (Q.test.comp ((P.meas.comp (mf (a i))).prodMk (P.meas.comp (mf (a j)))))

def Works (q : X → ℕ) :=
  ∀ x v, ∀ᶠ t in atTop, Few (M.Q v t) (q x) (candidates P W x v)

/-- Choose the least strict cutoff for each fixed prefix. -/
theorem cutoff (D : Listing E) {q : X → ℕ} (mq : Measurable q)
    (h : Works P M W q) (v : Seq) :
    ∃ b : X → ℕ, Measurable b ∧ ∀ x t, b x < t →
      Few (M.Q v t) (q x) (candidates P W x v) := by
  let ok (x : X) (k : ℕ) := ∀ t, k < t → Few (M.Q v t) (q x) (candidates P W x v)
  have ex (x) : ∃ k, ok x k := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h x v)
    exact ⟨k,fun t ht => hk t ht.le⟩
  refine ⟨fun x => Nat.find (ex x),measurable_find ex (fun k => ?_),fun x => Nat.find_spec (ex x)⟩
  have m (t) : Measurable fun x => Few (M.Q v t) (q x) (candidates P W x v) := by
    have e (x) : Few (M.Q v t) (q x) (candidates P W x v) ↔
        ∃ i, q x = i ∧ Few (M.Q v t) i (candidates P W x v) :=
      ⟨fun a => ⟨_,rfl,a⟩,fun ⟨_,rfl,a⟩ => a⟩
    simp_rw [e]
    exact Measurable.exists fun i => (mq.eq measurable_const).and (measurable_few P W D v _ i)
  exact (Measurable.forall fun t => (measurable_const.imp (m t))).setOf
end OccasionalBounds
