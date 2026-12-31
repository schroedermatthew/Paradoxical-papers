import Paper9.EmbedComponents
import Paper9.EmbedStage

/-! From bounded clopen component covers to rows for free actions.
Freeness turns membership in a component into a test of the exact
displacement, which is locally constant. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {Q Y : Type} [Group Q] [MulAction Q Y]

def Free (Q Y : Type) [Group Q] [MulAction Q Y] :=
  ∀ x : Y, Function.Injective (fun g : Q => g • x)

theorem Free.of_fixed (h : ∀ (g : Q) (x : Y), g • x = x → g = 1) : Free Q Y := by
  intro x g u e
  change g • x = u • x at e
  have k := h (u⁻¹*g) x (by rw [mul_smul,e,inv_smul_smul])
  exact (inv_mul_eq_one.mp k).symm

namespace Path

def words (A : Finset Q) : ℕ → Finset Q
  | 0 => {1}
  | n+1 => words A n ∪ A * words A n

theorem bounded (A : Finset Q) (V : Set Y) (x : Y) (n : ℕ) :
    moves A V x n ⊆ words A n := by
  induction n with
  | zero =>
    rw [moves,words]
    split
    · exact Subset.rfl
    exact empty_subset _
  | succ n ih =>
    intro g hg
    rcases mem_union.mp hg with h|h
    · exact mem_union_left _ (ih h)
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp (mem_filter.mp h).1
    exact mem_union_right _ (mem_mul.mpr ⟨_,hu,_,ih hv,rfl⟩)

variable [TopologicalSpace Y] [ContinuousConstSMul Q Y]

theorem lc (A : Finset Q) {V : Set Y} (hv : IsClopen V) (n : ℕ) :
    LC (fun x => moves A V x n) := by
  induction n with
  | zero =>
    intro x
    filter_upwards [lc_mem hv x] with y e
    simp only [moves,e]
  | succ n ih =>
    intro x
    filter_upwards [ih x,(A * moves A V x n).eventually_all.mpr (fun g _ =>
      (lc_mem hv).comp (continuous_const_smul g) x)] with y e h
    rw [moves,moves,grow,grow,e]
    exact congrArg (fun B : Finset Q => moves A V x n ∪ B) (filter_congr fun g hg => iff_of_eq (h g hg))

def row (A : Bag Q ⊤) (V : Set Y) (hv : IsClopen V) (c : ℕ)
    (h : ∀ x : Y, ∃ F : Finset Y, F.card ≤ c ∧ ∀ y, Path A.A V x y → y ∈ F)
    (free : Free Q Y) : Row Q Y ⊤ where
  E := Path A.A V
  sym p := p.sym A.inv
  trans := Path.trans
  M := words A.A c
  sub _ _ := trivial
  bound := by
    intro x y p
    obtain ⟨g,hg,e⟩ := complete _ _ _ c (stable _ _ _ (free x) (h x)) p
    exact ⟨g,bounded _ _ _ _ hg,e⟩
  edge := by
    intro g _
    have eq : (fun x => Path A.A V x (g • x)) = fun x => g ∈ moves A.A V x c := by
      funext x
      apply propext
      refine ⟨fun p => ?_,sound _ _ _ _ _⟩
      obtain ⟨u,hu,e⟩ := complete _ _ _ c (stable _ _ _ (free x) (h x)) p
      rwa [← free x e]
    rw [eq]
    exact (lc _ hv c).map (fun F => g ∈ F)

end Path

theorem Dimension.rows [TopologicalSpace Y] [ContinuousConstSMul Q Y] {b : ℕ}
    (h : Dimension Q Y b) (free : Free Q Y) : DimRows Q Y ⊤ b := by
  intro F hF
  obtain ⟨a,he⟩ := Bag.includes _ _ hF
  obtain ⟨V,hv,cover,c,bound⟩ := h a.A a.inv
  refine ⟨fun i => Path.row a (V i) (hv i) c (bound i) free,?_,?_⟩
  · intro i g hg x hx hy
    exact Path.step hx g (he hg) (Path.right hy)
  intro x
  obtain ⟨i,hi⟩ := cover x
  exact ⟨i,Path.start hi⟩

end Paper9.Embed
