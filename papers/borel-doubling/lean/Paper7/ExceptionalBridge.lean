import Paper7.ExceptionalDensity
import Paper7.ComeagerDoubling

/-! # Paper 7 §13.3. Tagged maps and the inherited action -/

noncomputable section
open Set Function Classical
open Paper7.Comeager (action SingleMoves)

namespace Paper7.Exceptional

variable {G I Y : Type} [Group G] [MulAction G Y]

/-- Radius on an invariant subspace is exactly the radius for its
inherited action. -/
theorem subtype_iff [MeasurableSpace Y] (gen : I → G) (M : Set Y)
    (inv : ∀ g : G, ∀ x : Y, x ∈ M → g • x ∈ M) (r : ℕ) :
    letI := action M inv
    CompressesOn gen M r ↔ Compresses gen M r := by
  let := action M inv
  constructor
  · rintro ⟨f,mf,inj,hit,step⟩
    refine ⟨f,mf,inj,?_,?_⟩
    · intro x
      obtain ⟨g,hg⟩ := hit x
      exact ⟨g,by rintro ⟨y,hy⟩; exact hg ⟨y,congrArg Subtype.val hy⟩⟩
    · intro x
      obtain ⟨w,hw,e⟩ := step x
      exact ⟨w,hw,Subtype.ext e⟩
  · rintro ⟨f,mf,inj,hit,step⟩
    refine ⟨f,mf,inj,?_,?_⟩
    · intro x
      obtain ⟨g,hg⟩ := hit x
      exact ⟨g,by rintro ⟨y,hy⟩; exact hg ⟨y,Subtype.ext hy⟩⟩
    · intro x
      obtain ⟨w,hw,e⟩ := step x
      exact ⟨w,hw,congrArg Subtype.val e⟩

variable [TopologicalSpace Y] {C : Set Y} {gen : I → G}

/-- Pass from a two-tag clopen bijection to the corresponding two
single-generator maps. For generators with multiple labels take one
fixed representative, which preserves local constancy. -/
theorem core_of_single [Nonempty I]
    (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C)
    (gd : IsGδ C) (small : IsMeagre Cᶜ) (single : SingleMoves gen C inv) :
    ∃ d : Bool → C → I, Core gen C d := by
  let := action C inv
  obtain ⟨l,_,hl,⟨hi,hs⟩,moves⟩ := single
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by decide)
  let k (p : C × Fin 2) := invFun gen (l p).1
  let d (b : Bool) (x : C) := k (x,e b)
  have eq (b : Bool) (x : C) :
      gen (d b x) • x.val = (dispatch l (x,e b)).1.val := by
    have a : gen (d b x) = (l (x,e b)).1 := invFun_eq (moves _)
    rw [a]
    rfl
  refine ⟨d,inv,gd,small,?_,?_,?_⟩
  · intro b i
    have hk : IsLocallyConstant k := hl.comp (fun z => invFun gen z.1)
    exact ((hk.isClopen_fiber i).2).preimage
      (continuous_id.prodMk (continuous_const (y := e b)))
  · rintro ⟨b,x⟩ ⟨t,y⟩ h
    change gen (d b x) • x.val = gen (d t y) • y.val at h
    rw [eq,eq] at h
    have a : (x,e b) = (y,e t) := hi (Prod.ext (Subtype.ext h) (Subsingleton.elim _ _))
    exact Prod.ext (e.injective (Prod.mk.inj a).2) (Prod.mk.inj a).1
  · intro y hy
    obtain ⟨⟨x,i⟩,h⟩ := hs (⟨y,hy⟩,0)
    refine ⟨e.symm i,x,?_⟩
    rw [eq,e.apply_symm_apply,h]

omit [TopologicalSpace Y] in
theorem complement_inv (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) :
    ∀ g : G, ∀ x : Y, x ∈ Cᶜ → g • x ∈ Cᶜ := by
  intro g x hx hm
  exact hx (by simpa using inv g⁻¹ _ hm)

variable [ContinuousConstSMul G Y] [MeasurableSpace Y] [BorelSpace Y]
    [Fintype I] [Nonempty I]

theorem from_single (all : DenseImages G Y)
    (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C)
    (gd : IsGδ C) (small : IsMeagre Cᶜ) (single : SingleMoves gen C inv) :
    Dense Cᶜ ∧ ClosedUnion Cᶜ ∧
      (letI := action Cᶜ (complement_inv inv)
       ∀ r, 1 ≤ r → (Compresses gen Y r ↔ Compresses gen (Cᶜ : Set Y) r)) := by
  obtain ⟨d,h⟩ := core_of_single inv gd small single
  exact ⟨h.dense_complement all,h.closed_complement,
    fun r hr => (h.reduction r hr).trans (subtype_iff gen Cᶜ (complement_inv inv) r)⟩

end Paper7.Exceptional
