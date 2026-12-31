import Mathlib.Topology.Separation.Hausdorff
import Paper9.ShiftCosets

/-! The two cylinder constructions in the proof of condition (I). -/

open Set
open scoped Classical
namespace Paper9.Shift

variable {G : Type} [Group G] {H : Subgroup G} {x : G → Bool}

/-- Constancy on right H-cosets. -/
def Fixed (H : Subgroup G) (x : G → Bool) : Prop :=
  ∀ a b, a*b⁻¹ ∈ H → x a = x b

lemma fixed_iff : Fixed H x ↔ ∀ g ∈ H, binaryShift g x = x := by
  constructor
  · intro h g hg
    exact funext fun t => h _ _ (by simpa using H.inv_mem hg)
  · intro h a b he
    have hh := congrFun (h _ (H.inv_mem he)) b
    simpa [binaryShift] using hh

lemma closed_fixed (H : Subgroup G) : IsClosed {x : G → Bool | Fixed H x} := by
  simp only [fixed_iff,ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_binaryShift g) continuous_id

lemma coset_trans {a b c : G} (hab : a*b⁻¹ ∈ H) (hbc : b*c⁻¹ ∈ H) : a*c⁻¹ ∈ H := by
  simpa [mul_assoc] using H.mul_mem hab hbc

lemma coset_symm {a b : G} (hab : a*b⁻¹ ∈ H) : b*a⁻¹ ∈ H := by
  simpa using H.inv_mem hab

lemma coset_iff {a b : G} (hab : a*b⁻¹ ∈ H) (c : G) :
    a*c⁻¹ ∈ H ↔ b*c⁻¹ ∈ H :=
  ⟨coset_trans (coset_symm hab),coset_trans hab⟩

/-- Prescribe different values on two fresh cosets. -/
theorem separate (lf : LocallyFiniteGroup G) (h : Avoid H) (hx : Fixed H x)
    {g : G} (hg : g ∉ H) (A : Finset G) :
    ∃ y : G → Bool, Fixed H y ∧ (∀ a ∈ A, y a = x a) ∧ binaryShift g y ≠ y := by
  obtain ⟨t,ht,hu⟩ := fresh_pair lf h A g
  let u := g⁻¹*t
  let y (a : G) := if a*t⁻¹ ∈ H then true else if a*u⁻¹ ∈ H then false else x a
  refine ⟨y,?_,?_,?_⟩
  · intro a b hab
    simp only [y,coset_iff hab t,coset_iff hab u,hx a b hab]
  · intro a ha
    have e : a*t⁻¹ ∉ H := fun ha' => ht a ha (coset_symm ha')
    have f : a*u⁻¹ ∉ H := fun ha' => hu a ha (coset_symm ha')
    simp [y,e,f]
  · intro e
    have he : y u = y t := congrFun e t
    have hu' : u*t⁻¹ ∉ H := by simpa [u] using hg
    simp [y,hu'] at he

/-- If the assignment is compatible with L on A, fill in whole L-cosets. -/
lemma extend (L : Subgroup G) (A : Finset G)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a*b⁻¹ ∈ L → x a = x b) :
    ∃ y : G → Bool, Fixed L y ∧ ∀ a ∈ A, y a = x a := by
  let p (t : G) := ∃ a ∈ A, t*a⁻¹ ∈ L ∧ x a = true
  let y (t : G) := if p t then true else false
  refine ⟨y,?_,?_⟩
  · intro a b hab
    have hp : p a ↔ p b := by simp only [p,coset_iff hab]
    simp only [y,hp]
  · intro a ha
    have hp : p a ↔ x a = true := by
      constructor
      · rintro ⟨b,hb,hab,he⟩
        exact (hc a ha b hb hab).trans he
      · intro e
        exact ⟨a,ha,by simp,e⟩
    simp [y,hp]

/-- Fix an extra element g outside the left cosets bH, b ∈ B. -/
theorem enlarge (h : Avoid H) (hx : Fixed H x) (A B : Finset G) :
    ∃ y : G → Bool, Fixed H y ∧ (∀ a ∈ A, y a = x a) ∧
      ∃ g, (∀ b ∈ B, b⁻¹*g ∉ H) ∧ binaryShift g y = y := by
  let D := (A ×ˢ A).image (fun p => p.1 * p.2⁻¹)
  obtain ⟨L,hL,hl⟩ := h (D ∪ B)
  have hc (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ A) (e : a*b⁻¹ ∈ L) : x a = x b :=
    hx _ _ (hl _ (Finset.mem_union_left B
      (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)) e)
  obtain ⟨y,hy,e⟩ := extend L A hc
  obtain ⟨g,hg,hn⟩ := outside hL
  refine ⟨y,fun a b hab => hy a b (hL.le hab),e,g,?_,fixed_iff.mp hy g hg⟩
  intro b hb hbg
  have hbL : b ∈ L := by simpa [mul_assoc] using L.mul_mem hg (L.inv_mem (hL.le hbg))
  exact hn (by simpa using H.mul_mem (hl _ (Finset.mem_union_right D hb) hbL) hbg)

end Paper9.Shift
