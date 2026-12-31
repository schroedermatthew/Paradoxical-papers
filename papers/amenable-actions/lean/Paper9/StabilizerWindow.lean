import Paper9.StabilizerPatch

/-! §8.3. A finite class can be used as soon as all its points
have entered the current patch. On a stratum this condition depends
only on the class. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {X G : Type} [Group G] [TopologicalSpace X] [MulAction G X]

def images (F : Finset G) (x : X) : Finset X := F.image fun g => g • x

omit [TopologicalSpace X] in
theorem mem_images {F : Finset G} {x y : X} :
    y ∈ images F x ↔ ∃ g ∈ F, g • x = y := mem_image

structure Lists (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (Y : Set X) where
  T : ℕ → X → Finset G
  J : ℕ → Finset G
  sub : ∀ n x, x ∈ Y → T n x ⊆ J n
  lc : ∀ n x, x ∈ Y → ∀ᶠ y in 𝓝 x, y ∈ Y → T n y = T n x
  self : ∀ n x, x ∈ Y → x ∈ images (T n x) x
  inY : ∀ n x, x ∈ Y → ∀ y ∈ images (T n x) x, y ∈ Y

variable {Y : Set X}

def Lists.Merges (p : Lists G X Y) (x y : X) : Prop :=
  ∀ᶠ n in atTop, images (p.T n x) x = images (p.T n y) y

structure Window (p : Lists G X Y) (O : ℕ → Set X) where
  patch : ∀ n, Extension Y (p.T n) (p.J n) (O n)

theorem makeWindow [SecondCountableTopology X] [ZeroDimensionalSpace X]
    (p : Lists G X Y) (O : ℕ → Set X) (ho : ∀ n, IsOpen (O n)) (hy : ∀ n, Y ⊆ O n) :
    Nonempty (Window p O) := by
  refine ⟨⟨fun n => Classical.choice (extend Y (p.T n) (p.J n) (O n) (ho n) (hy n)
    (p.lc n) ?_ (p.sub n))⟩⟩
  intro x hx
  obtain ⟨g,hg,_⟩ := mem_images.mp (p.self n x hx)
  exact ⟨g,hg⟩

namespace Window
variable {p : Lists G X Y} {O : ℕ → Set X} (w : Window p O)

def active (n m : ℕ) (x : X) : Prop := ((w.patch n).val m x).Nonempty

def allowed (n m : ℕ) (x : X) : Prop :=
  w.active n m x ∧ ∀ g ∈ (w.patch n).val m x, w.active n m (g • x)

theorem allowed_lc [ContinuousConstSMul G X] (n m : ℕ) : LC (w.allowed n m) := by
  intro x
  let v := (w.patch n).val m
  have a : ∀ᶠ y in 𝓝 x, ∀ g ∈ v x, v (g • y) = v (g • x) :=
    (v x).eventually_all.mpr fun g _ =>
      ((w.patch n).lc m).comp (continuous_const_smul g) x
  filter_upwards [a,(w.patch n).lc m x] with y e ey
  unfold v at e
  unfold allowed active
  rw [ey]
  exact congrArg (And _) (propext ⟨fun h g hg => by rw [← e _ hg]; exact h _ hg,
    fun h g hg => by rw [e _ hg]; exact h _ hg⟩)

theorem persists {n m : ℕ} {x : X} (h : w.allowed n m x) {k : ℕ} (he : m ≤ k) :
    w.allowed n k x := by
  unfold allowed active
  rw [(w.patch n).stays _ _ h.1 _ he]
  exact ⟨h.1,fun g hg => by rw [(w.patch n).stays _ _ (h.2 g hg) _ he]; exact h.2 g hg⟩

theorem criterion {x : X} (hx : x ∈ Y) (n m : ℕ) :
    w.allowed n m x ↔ ∀ z ∈ images (p.T n x) x, w.active n m z := by
  constructor
  · intro h z hz
    obtain ⟨g,hg,rfl⟩ := mem_images.mp hz
    exact h.2 g (by rwa [(w.patch n).correct _ _ h.1 hx])
  intro h
  have a := h x (p.self n x hx)
  refine ⟨a,fun g hg => h _ (mem_images.mpr ⟨_,?_,rfl⟩)⟩
  rwa [← (w.patch n).correct _ _ a hx]

theorem eventually_allowed {x : X} (hx : x ∈ Y) (n : ℕ) :
    ∀ᶠ m in atTop, w.allowed n m x := by
  simp_rw [w.criterion hx n]
  exact (images (p.T n x) x).eventually_all.mpr fun z hz =>
    (w.patch n).cover z (p.inY n _ hx z hz)

def list (m : ℕ) : ℕ → X → Finset G
  | 0,_ => {1}
  | k+1,x => if w.allowed k m x then (w.patch k).val m x else list m k x

theorem list_lc [ContinuousConstSMul G X] (m k : ℕ) : LC (w.list m k) := by
  induction k with
  | zero => intro x; exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    intro x
    filter_upwards [ih x,(w.patch k).lc m x,w.allowed_lc k m x] with y h1 h2 h3
    rw [list,list,h1,h2,h3]

theorem nonempty (m k : ℕ) (x : X) : (w.list m k x).Nonempty := by
  induction k with
  | zero => exact singleton_nonempty _
  | succ k ih =>
    rw [list]
    split
    · exact (show w.allowed k m x by assumption).1
    exact ih

def available (p : Lists G X Y) (k : ℕ) : Finset G := insert 1 ((range k).biUnion p.J)

theorem sub (m k : ℕ) (x : X) : w.list m k x ⊆ available p k := by
  induction k with
  | zero => exact singleton_subset_iff.mpr (mem_insert_self ..)
  | succ k ih =>
    intro g hg
    rw [list] at hg
    split at hg
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),
        (w.patch k).sub m _ hg⟩)
    rcases mem_insert.mp (ih hg) with e|e
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨n,hn,hg⟩ := mem_biUnion.mp e
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨n,mem_range.mpr
      ((mem_range.mp hn).trans (Nat.lt_succ_self _)),hg⟩)

end Window
end Paper9.Embed
