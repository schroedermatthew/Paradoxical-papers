import Paper5.ReductionMetric
import Paper5.ColorLayers

/-!
# Shapes, marks and their radii in §12.1

Scales are indexed from zero. Thus the n previous scales are the
indices in range n. A mark is a center together with a scale. The
flow coordinates of (M1) are independent of the metric assertions.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

abbrev Mark (G : Type) := G × ℕ

structure Shape (G : Type) where
  B : Finset G
  inner : Finset (Mark G)
  diam : ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  R : ℕ
  q : ℕ
  δ : ℝ

variable {G : Type} [Group G] {S : Finset G} (D : Proper S)
  (J : ℕ → Shape G) (M : ℕ → Set G)

def T (s : Shape G) := s.L + s.diam
def Q (n : ℕ) := ∑ i ∈ range n, (J i).q
def loss (n : ℕ) := ∑ i ∈ range n, (J i).δ
def width (i : ℕ) := (J i).R + T (J i) + Q J i

def copySet (g : G) (A : Finset G) := A.image (g * ·)
def hole (g : G) (i : ℕ) := copySet g (J i).B

theorem mem_hole (g : G) (i : ℕ) (v : G) :
    v ∈ hole J g i ↔ ∃ u ∈ (J i).B, g*u = v :=
  Finset.mem_image

theorem hole_card (g : G) (i : ℕ) : (hole J g i).card = (J i).B.card :=
  Finset.card_image_of_injective _ (mul_right_injective g)

theorem copy_subset {g h : G} {i j : ℕ} (e : hole J h i ⊆ (J j).B) :
    hole J (g*h) i ⊆ hole J g j := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hv
  exact (mem_hole J _ _ _).mpr ⟨h*u,e ((mem_hole J _ _ _).mpr ⟨u,hu,rfl⟩),
    (mul_assoc _ _ _).symm⟩

/-- A local list contains only smaller holes, and already includes all
their descendants. This is the transitivity maintained in §12.2. -/
def ListOK (n : ℕ) (B : Finset G) (Λ : Finset (Mark G)) :=
  ∀ g i, (g,i) ∈ Λ → i < n ∧ hole J g i ⊆ B ∧
    ∀ h j, (h,j) ∈ (J i).inner → (g*h,j) ∈ Λ

/-- The numerical bounds of (30) and the data needed for Lemma 14. -/
structure Ready (C l : ℝ) (n : ℕ) : Prop where
  one : ∀ i < n, 1 ∈ (J i).B
  good : ∀ i < n, Good S C l (J i).B
  diam : ∀ i < n, ∀ a ∈ (J i).B, ∀ b ∈ (J i).B, D.d a b ≤ (J i).diam
  inner : ∀ i < n, ListOK J i (J i).B (J i).inner
  pos : ∀ i < n, 0 < (J i).δ
  a_bound : ∀ i < n, C * S.card * (J i).B.card ≤ (J i).δ * (J i).a
  b_bound : ∀ i < n, C * S.card ≤ (J i).δ * (J i).b
  a_gap : ∀ i < n, 2*(J i).a ≤ (J i).L
  b_gap : ∀ i < n, 2*(J i).b+1 ≤ (J i).L
  mono : ∀ i j, i ≤ j → j < n → (J i).L ≤ (J j).L
  radius : ∀ i < n, T (J i) + Q J i + (J i).a + (J i).diam ≤ (J i).R
  size : ∀ i < n, (J i).q = width J i + (J i).diam + (J i).a

/-- The mark part of (M1), together with (M2) and (M3). -/
structure Marked (n : ℕ) : Prop where
  nested : ∀ i < n, ∀ g ∈ M i, ∀ h j, (h,j) ∈ (J i).inner → g*h ∈ M j
  far : ∀ i j, i ≤ j → j < n → ∀ g ∈ M i, ∀ h ∈ M j, (g,i) ≠ (h,j) →
    (h⁻¹*g,i) ∉ (J j).inner → ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y
  cover : ∀ i < n, ∀ v, ∃ g ∈ M i, D.d v g ≤ (J i).R

/-- Formula (31) with the point witnessing the distance included explicitly. -/
def Covered (n : ℕ) (B : Finset G) (Λ : Finset (Mark G)) : Prop :=
  ∀ j < n, ∀ v u, u ∈ B → D.d v u ≤ T (J j) → ∃ g, (g,j) ∈ Λ ∧ D.d v g ≤ (J j).R

variable {D J M} {n : ℕ} {C l : ℝ}

theorem Ready.radius_hole (hr : Ready D J C l n) {i : ℕ} (hi : i < n)
    {g x : G} (hx : x ∈ hole J g i) : D.d g x ≤ (J i).diam := by
  obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hx
  simpa using (D.left g 1 u).trans_le (hr.diam i hi 1 (hr.one i hi) u hu)

theorem Marked.separated (h : Marked D J M n) (hr : Ready D J C l n)
    {i : ℕ} (hi : i < n) {g g' : G} (hg : g ∈ M i) (hg' : g' ∈ M i) (ne : g ≠ g') :
    ∀ x ∈ hole J g i, ∀ y ∈ hole J g' i, 2*(J i).a < D.d x y :=
  fun x hx y hy => (hr.a_gap i hi).trans_lt (h.far i i le_rfl hi _ hg _ hg'
    (fun e => ne (Prod.mk.inj e).1)
    (fun he => (lt_irrefl i) (hr.inner i hi _ _ he).1) x hx y hy)

theorem Ready.prefix (hr : Ready D J C l n) {m : ℕ} (h : m ≤ n) : Ready D J C l m :=
  ⟨fun i hi => hr.one i (hi.trans_le h),fun i hi => hr.good i (hi.trans_le h),
    fun i hi => hr.diam i (hi.trans_le h),fun i hi => hr.inner i (hi.trans_le h),
    fun i hi => hr.pos i (hi.trans_le h),fun i hi => hr.a_bound i (hi.trans_le h),
    fun i hi => hr.b_bound i (hi.trans_le h),fun i hi => hr.a_gap i (hi.trans_le h),
    fun i hi => hr.b_gap i (hi.trans_le h),fun i j hij hj => hr.mono i j hij (hj.trans_le h),
    fun i hi => hr.radius i (hi.trans_le h),fun i hi => hr.size i (hi.trans_le h)⟩

theorem Marked.prefix (hm : Marked D J M n) {m : ℕ} (h : m ≤ n) : Marked D J M m :=
  ⟨fun i hi => hm.nested i (hi.trans_le h),fun i j hij hj => hm.far i j hij (hj.trans_le h),
    fun i hi => hm.cover i (hi.trans_le h)⟩

end Paper5.Reduction.Shapes
