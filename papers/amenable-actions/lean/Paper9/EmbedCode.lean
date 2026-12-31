import Paper9.EmbedDiagonal
import Paper9.EmbedBlocks

/-! §8.1. The block records the last increment and finitely many
prefixes, indexed by possible moves back to any earlier stage. -/

open Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9
namespace Embed.Alignment

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  (p : Alignment G X) (d : Digits X)

def backSet (n : ℕ) : Finset G :=
  (((Finset.range (n+1)).finite_toSet.biUnion
    fun i _ => (p.finite i).image2 (fun g h => g * h⁻¹) (p.finite (n+1)))).toFinset

theorem back_mem {l n : ℕ} (h : l ≤ n) (x : X) :
    p.a l x * (p.a (n+1) x)⁻¹ ∈ p.backSet n := by
  rw [backSet, Set.Finite.mem_toFinset]
  exact Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr (by omega),
    _,Set.mem_range_self x,_,Set.mem_range_self x,rfl⟩

def block (n : ℕ) (x : X) : G × (↥(p.backSet n) → ℕ) :=
  (p.a (n+1) x * (p.a n x)⁻¹, fun h => d.code n (h.val • p.a (n+1) x • x))

theorem block_lc [ContinuousConstSMul G X] (n : ℕ) : LC (p.block d n) := by
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ g : ↥(p.backSet n),
      (p.block d n y).2 g = (p.block d n x).2 g :=
    eventually_all.mpr fun g =>
      (d.lc n).comp ((continuous_const_smul g.val).comp (move_cont (p.lc (n+1)))) x
  filter_upwards [h,p.lc n x,p.lc (n+1) x] with y hy a b
  refine Prod.ext ?_ (funext hy)
  simp only [block,a,b]

theorem recover (x y : X) (l : ℕ) (h : ∀ n ≥ l, p.block d n x = p.block d n y) :
    p.a l x • x = p.a l y • y := by
  have equal (n : ℕ) (hn : l ≤ n) :
      p.a l x * (p.a n x)⁻¹ = p.a l y * (p.a n y)⁻¹ := by
    induction hn with
    | refl => simp
    | @step n hn ih =>
      have e := congrArg Prod.fst (h n hn)
      change p.a (n+1) x * (p.a n x)⁻¹ = p.a (n+1) y * (p.a n y)⁻¹ at e
      have m := congrArg₂ (fun a b : G => a*b⁻¹) ih e
      simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using m
  apply d.sep
  intro j
  let n := max j l
  have hn : l ≤ n := le_max_right _ _
  let g : ↥(p.backSet n) := ⟨_,p.back_mem hn x⟩
  have e := congrFun (congrArg Prod.snd (h n hn)) g
  apply d.back (show j ≤ n from le_max_left _ _)
  change d.code n (g.val • p.a (n+1) x • x) = d.code n (g.val • p.a (n+1) y • y) at e
  have left : g.val • p.a (n+1) x • x = p.a l x • x := by
    simp [g,mul_smul]
  have right : g.val • p.a (n+1) y • y = p.a l y • y := by
    simp only [g,equal (n+1) (by omega),mul_smul,inv_smul_smul]
  rwa [left,right] at e

theorem agrees {x y : X} (h : Orbit G x y) :
    ∀ᶠ n in atTop, p.block d n x = p.block d n y := by
  obtain ⟨c,hc,he⟩ := p.align x y h
  obtain ⟨l,hl⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop l] with n hn
  simp only [block,hl n hn,hl (n+1) (by omega),mul_inv_rev,mul_assoc,
    mul_inv_cancel_left,mul_smul,hc]

include p d in
theorem embeds [Countable G] [ContinuousConstSMul G X] : EmbedsE0 (Orbit G (X := X)) := by
  apply encode _ (p.block d) (p.block_lc d)
  · intro x y h
    simpa only [p.start,one_smul] using p.recover d x y 0 (fun n _ => h n)
  · intro x y
    refine ⟨p.agrees d,?_⟩
    intro h
    obtain ⟨l,hl⟩ := eventually_atTop.mp h
    exact ⟨(p.a l y)⁻¹ * p.a l x,by rw [mul_smul,p.recover d x y l hl,inv_smul_smul]⟩

end Embed.Alignment

open Embed

theorem lemma21 {G X : Type} [Group G] [Countable G] [TopologicalSpace X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] (h : Agreement G X) :
    EmbedsE0 (Orbit G (X := X)) := by
  obtain ⟨p⟩ := approximation h
  exact (p.alignment (digits X)).embeds (digits X)

end Paper9
