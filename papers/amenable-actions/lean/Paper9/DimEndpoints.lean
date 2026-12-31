import Paper9.DimColor
import Paper9.DimDefs
import Paper9.DimSeries

/-! The bottom and top of the normal series, and the last finite
quotient. A common anchor controls every path in a tile. -/

open TopologicalSpace Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
open Embed

variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]

theorem good_bot [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [ContinuousConstSMul H X] (free : Free H X) : Good (⊥ : Subgroup H) X := by
  intro C
  obtain ⟨b,f,lc,sep⟩ := coloring free C
  let p (i : Fin b) : Tile (⊥ : Subgroup H) X := {
    U := {x | f x = i}
    cl := lc.isClopen_fiber i
    a := fun _ => 1
    lc := (IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    fin := Set.finite_range_const
    mem := fun _ => Subgroup.one_mem _
  }
  refine ⟨b,fun S hs => ⟨p,?_,fun x => ⟨f x,rfl⟩⟩⟩
  intro i g hg x hx hy
  obtain ⟨c,hc,s,he,rfl⟩ := mem_mul.mp hg
  have e : s = 1 := hs s he
  rw [e,mul_one] at hy ⊢
  have a : c = 1 := sep c hc x (Eq.trans hy (Eq.symm hx))
  rw [a,one_smul,mul_one]

theorem finite_boxes (N : Subgroup H) [N.Normal] [N.FiniteIndex] (C : Finset H) :
    ∃ k : ℕ, ∀ S : Finset H, (∀ s ∈ S, s ∈ (⊤ : Subgroup H)) →
      ∃ B : Finset H, 1 ∈ B ∧ (∀ b ∈ B, b ∈ (⊤ : Subgroup H)) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
        Packed N B (B⁻¹ * C * S * B) k := by
  let _ := Fintype.ofFinite (H ⧸ N)
  let e := Fintype.equivFin (H ⧸ N)
  refine ⟨_,fun _ _ => ⟨{1},mem_singleton_self _,fun _ _ => trivial,?_,
    fun x => e (x : H ⧸ N),?_⟩⟩
  · intro b hb
    rw [mem_singleton.mp hb,inv_one]
    exact mem_singleton_self _
  intro u _ v _ eq
  refine ⟨1,mem_singleton_self _,?_⟩
  have same : (u : H ⧸ N) = (v : H ⧸ N) := e.injective eq
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,same,mul_inv_cancel,QuotientGroup.mk_one]

theorem anchor {p : Tile (⊤ : Subgroup H) X} {A : Finset H}
    (ok : p.ok A) {x y : X} (q : Path A p.U x y) : p.a y • y = p.a x • x := by
  induction q with
  | start => rfl
  | step q g hg m ih => rw [← mul_smul,ok g hg _ q.right m,ih]

theorem dimension (h : Good (⊤ : Subgroup H) X) : ∃ b, Dimension H X b := by
  obtain ⟨b,hb⟩ := h {1}
  refine ⟨b,fun A _ => ?_⟩
  obtain ⟨p,ok,cov⟩ := hb A fun _ _ => trivial
  have good (i) : (p i).ok A := by
    intro g hg
    exact ok i g (mem_mul.mpr ⟨1,mem_singleton_self _,g,hg,one_mul _⟩)
  let R (i : Fin b) := (p i).fin.toFinset
  refine ⟨fun i => (p i).U,fun i => (p i).cl,cov,univ.sup (fun i => (R i).card),?_⟩
  intro i x
  let f (g : H) := g⁻¹ • ((p i).a x • x)
  refine ⟨(R i).image f,card_image_le.trans (le_sup (f := fun i => (R i).card) (mem_univ i)),?_⟩
  intro y path
  refine mem_image.mpr ⟨(p i).a y,(p i).fin.mem_toFinset.mpr (Set.mem_range_self _),?_⟩
  unfold f
  rw [← anchor (good i) path,inv_smul_smul]

end Paper9.Dim
