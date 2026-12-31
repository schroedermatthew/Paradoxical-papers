import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range

/-! Section 4.2. A finitely generated action with a uniform bound on
orbit sizes has only finitely many distinct permutations. Number each
orbit inside one finite set and record the generator maps and the initial
index. The same finite table evaluates every word. -/

open Finset
open scoped Classical
namespace Paper8

def BoundedKernelOrbits {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (X : Type) [MulAction G X] : Prop :=
  ∀ S : Finset G, (∀ s ∈ S, π s = 1) → ∃ B : ℕ, ∀ x : X,
    ∃ F : Finset X, F.card ≤ B ∧ ∀ g ∈ Subgroup.closure (S : Set G), g • x ∈ F

namespace OrbitFinite

variable {G X : Type} [Group G] [MulAction G X]

/-- Number a finite containing set. The extra index is available outside
that set, so the construction also makes sense for empty spaces. -/
private lemma number {F : Finset X} {B : ℕ} (h : F.card ≤ B) :
    ∃ e : X → Fin (B+1), Set.InjOn e (F : Set X) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card (Fin (B+1)) by
      rw [Fintype.card_coe,Fintype.card_fin]; omega)
  let e (x : X) : Fin (B+1) := if hx : x ∈ F then f ⟨x,hx⟩ else 0
  refine ⟨e,?_⟩
  intro x (hx : x ∈ F) y (hy : y ∈ F) eq
  simp only [e,hx,hy,dite_true] at eq
  exact congrArg Subtype.val (f.injective eq)

/-- There are finitely many distinct word evaluations. This assertion
does not assume that the action is faithful or that the group is finite. -/
theorem word_codes (S : Finset G) {B : ℕ} (F : X → Finset X)
    (bound : ∀ x, (F x).card ≤ B)
    (mem : ∀ x, ∀ g ∈ Subgroup.closure (S : Set G), g • x ∈ F x) :
    ∃ (I : Type) (_ : Finite I) (code : G → I),
      ∀ g ∈ Subgroup.closure (S : Set G), ∀ h ∈ Subgroup.closure (S : Set G),
        code g = code h → ∀ x : X, g • x = h • x := by
  choose e inj using fun x => number (bound x)
  let idx (x : X) (y : F x) := e x y.val
  have hi (x : X) : Function.Injective (idx x) :=
    fun y z he => Subtype.ext (inj x y.property z.property he)
  let step (x : X) (s : G) : Fin (B+1) → Fin (B+1) :=
    Function.extend (idx x) (fun y => e x (s • y.val)) id
  have apply_step (x : X) (s : G) (y : X) (hy : y ∈ F x) :
      step x s (e x y) = e x (s • y) :=
    (hi x).extend_apply (fun z => e x (s • z.val)) id ⟨y,hy⟩
  let key (x : X) := (e x x, fun s : S => (step x s.val, step x s.val⁻¹))
  have same (x y : X) (he : key x = key y)
      (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) : e x (g • x) = e y (g • y) := by
    induction hg using Subgroup.closure_induction_left with
    | one =>
      rw [one_smul,one_smul]
      exact congrArg Prod.fst he
    | mul_left s hs g hg ih =>
      have hstep : step x s = step y s :=
        congrArg Prod.fst (congrFun (congrArg Prod.snd he) ⟨s,hs⟩)
      rw [mul_smul,mul_smul,← apply_step x _ _ (mem x g hg),
        ← apply_step y _ _ (mem y g hg),ih,hstep]
    | inv_mul_cancel s hs g hg ih =>
      have hstep : step x s⁻¹ = step y s⁻¹ :=
        congrArg Prod.snd (congrFun (congrArg Prod.snd he) ⟨s,hs⟩)
      rw [mul_smul,mul_smul,← apply_step x _ _ (mem x g hg),
        ← apply_step y _ _ (mem y g hg),ih,hstep]
  choose rep hr using fun p : Set.range key => p.property
  let code (g : G) (p : Set.range key) := e (rep p) (g • rep p)
  refine ⟨Set.range key → Fin (B+1),inferInstance,code,?_⟩
  intro g hg h hh eq x
  let p : Set.range key := ⟨key x,x,rfl⟩
  apply inj x (mem x g hg) (mem x h hh)
  exact (same _ x (hr p) g hg).symm.trans ((congrFun eq p).trans (same _ x (hr p) h hh))

end OrbitFinite
end Paper8
