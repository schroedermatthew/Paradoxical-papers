import Paper5.ReductionRoutes

/-! # §9.2. Finite cuts in a locally finite multigraph

Each edge has two traversals, interchanged by reversal. This representation
keeps parallel arrows distinct. For the graph of §4, fixed traversals carry
the two antisymmetric coordinates and a backward traversal of an extra
arrow has the negative of its forward value. The component index is the coset.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset

/-- A finite list of all traversals starting at each vertex. The map
component is constant along edges. Its values can be representatives of
cosets, or equal to the vertices themselves in a graph of isolated vertices. -/
structure Network (V E : Type) where
  src : E → V
  rev : E → E
  invol : Function.Involutive rev
  out : V → Finset E
  mem : ∀ x e, e ∈ out x ↔ src e = x
  component : V → V
  stays : ∀ e, component (src e) = component (src (rev e))

namespace Network
variable {V E : Type} (G : Network V E) (C k : ℤ) (P : Set V) (f : E → ℤ)

def dst (e : E) := G.src (G.rev e)
@[simp] theorem reverse (e : E) : G.dst (G.rev e) = G.src e := congrArg G.src (G.invol e)
def adj (x y : V) := ∃ e, G.src e = x ∧ G.dst e = y
def valid := ∀ e, |f e| ≤ C ∧ f (G.rev e) = - f e
def divergence (x : V) := ∑ e ∈ G.out x, f e
def defect (x : V) := k - G.divergence f x
def free (x y : V) := x ∉ P ∧ y ∉ P ∧ ∃ e, G.src e = x ∧ G.dst e = y ∧ f e < C
def exterior (v : V) := {x | G.component x = G.component v ∧ x ∉ P}

/-- (20) indexed by distinct starting vertices. Local finiteness means
infinitely many free traversals require infinitely many such vertices. -/
def crosses : Prop :=
  ∀ v U, U ⊆ G.exterior P v → U.Infinite → (G.exterior P v \ U).Infinite →
    ∀ T : Finset V, ∃ x ∈ U, x ∉ T ∧ ∃ y ∉ U, G.free C P f x y

def boundary (U : Finset V) :=
  (U.biUnion G.out).filter fun e => G.dst e ∉ U

theorem mem_boundary (U : Finset V) (e : E) :
    e ∈ G.boundary U ↔ G.src e ∈ U ∧ G.dst e ∉ U := by
  simp [boundary,G.mem]

/-- Expansion used in (23), with the factor C already multiplied in. -/
def expands : Prop :=
  ∀ U : Finset V, U.Nonempty → (∀ x ∈ U, x ∉ P) →
    (U.card : ℤ) * |k| <
      C * ((G.boundary U).card - 2 * ((G.boundary U).filter fun e => G.dst e ∈ P).card : ℤ)

def capacity (U : Finset V) : ℤ :=
  ∑ e ∈ G.boundary U, if G.dst e ∈ P then 0 else C - f e

/-- Cancellation of the internal traversals by reversal. -/
theorem sum_divergence (hf : G.valid C f) (U : Finset V) :
    ∑ x ∈ U, G.divergence f x = ∑ e ∈ G.boundary U, f e := by
  let W := U.biUnion G.out
  have mem (e) : e ∈ W ↔ G.src e ∈ U := by simp [W,G.mem]
  let I := W.filter fun e => G.dst e ∈ U
  have flip : ∀ e ∈ I, G.rev e ∈ I := by
    intro e he
    simp only [I,mem_filter,mem,G.reverse] at he ⊢
    exact ⟨he.2,he.1⟩
  have hi : (∑ e ∈ I, f e) = ∑ e ∈ I, -f e := by
    exact sum_nbij' G.rev G.rev flip flip (fun e _ => G.invol e) (fun e _ => G.invol e)
      (fun e _ => by rw [(hf e).2,neg_neg])
  rw [sum_neg_distrib] at hi
  have hz : (∑ e ∈ I, f e) = 0 := by omega
  have h : ∑ e ∈ W, f e = ∑ x ∈ U, G.divergence f x := by
    refine sum_biUnion ?_
    intro x _ y _ hxy
    exact disjoint_left.mpr fun e he hd =>
      hxy (((G.mem _ _).mp he).symm.trans ((G.mem _ _).mp hd))
  rw [← h,← sum_filter_add_sum_filter_not W (fun e => G.dst e ∈ U) f]
  exact congrArg (· + ∑ e ∈ G.boundary U, f e) hz |>.trans (zero_add _)

/-- Outward inequality in (23). Each edge into P costs at most C. -/
theorem capacity_gt (hf : G.valid C f) (hex : G.expands C k P)
    (U : Finset V) (hn : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P) :
    ∑ x ∈ U, G.defect k f x < G.capacity C P f U := by
  have h : (∑ e ∈ G.boundary U, (C - if G.dst e ∈ P then 2*C else 0)) ≤
      (∑ e ∈ G.boundary U, f e) + G.capacity C P f U := by
    unfold capacity
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have := abs_le.mp (hf e).1
    split <;> omega
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  simp only [defect,sum_sub_distrib,sum_const,nsmul_eq_mul,G.sum_divergence C f hf]
  have hk := mul_le_mul_of_nonneg_left (le_abs_self k) (Int.natCast_nonneg U.card)
  linarith only [h,hk,hex U hn hu]

theorem neg_valid (hf : G.valid C f) : G.valid C (-f) := by
  intro e
  simp [abs_neg,(hf e).1,(hf e).2]

/-- (23). The inward capacity is obtained by reversing the signs. -/
theorem equation23 (hf : G.valid C f) (hex : G.expands C k P)
    (U : Finset V) (hn : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P) :
    (∑ x ∈ U, G.defect k f x < G.capacity C P f U) ∧
    -(∑ x ∈ U, G.defect k f x) < G.capacity C P (-f) U := by
  refine ⟨G.capacity_gt C k P f hf hex U hn hu,?_⟩
  have hx : G.expands C (-k) P := by simpa only [expands,abs_neg] using hex
  have he (x) : G.defect (-k) (-f) x = -G.defect k f x := by
    simp only [defect,divergence,Pi.neg_apply,sum_neg_distrib]
    ring
  simpa only [he,sum_neg_distrib] using G.capacity_gt C (-k) P (-f) (G.neg_valid C f hf) hx U hn hu

end Network
end Paper6.Flow
