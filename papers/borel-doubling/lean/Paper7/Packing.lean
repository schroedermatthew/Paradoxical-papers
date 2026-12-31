import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Polish

/-! # Paper 7, §§1.1 and 4.1. Tagged maps and equivariant pullback -/

open Function Set
namespace Paper7

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] {i j : ℕ}

/-- A piece is specified by the input tag, group element and output tag. -/
abbrev Code (G X : Type*) (i j : ℕ) := X × Fin i → G × Fin j

def dispatch (l : Code G X i j) (p : X × Fin i) : X × Fin j :=
  ((l p).1 • p.1, (l p).2)

def Packs (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] (i j : ℕ) : Prop :=
  ∃ l : Code G X i j, (range l).Finite ∧ (∀ t, MeasurableSet {p | l p = t}) ∧
    Injective (dispatch l)

def ClopenEquiv (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] (i j : ℕ) : Prop :=
  ∃ l : Code G X i j, (range l).Finite ∧ IsLocallyConstant l ∧ Bijective (dispatch l)

theorem ClopenEquiv.packs [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (h : ClopenEquiv G X i j) : Packs G X i j := by
  obtain ⟨l,hf,hc,hb⟩ := h
  exact ⟨l,hf,fun t => (hc.isClopen_fiber t).1.measurableSet,hb.1⟩

/-- The first copy of a doubling misses the point supplied by the second
copy on each orbit. -/
theorem compression_of_doubling [MeasurableSpace X] (h : Packs G X 2 1) :
    ∃ w : X → G, (range w).Finite ∧ (∀ t, MeasurableSet {x | w x = t}) ∧
      Injective (fun x => w x • x) ∧ ∀ x : X, ∃ g : G, g • x ∉ range (fun y => w y • y) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  refine ⟨fun x => (l (x,0)).1, (hf.image Prod.fst).subset ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨l (x,0), mem_range_self _, rfl⟩
  · intro t
    have he : {x : X | (l (x,0)).1 = t} =
        (fun x : X => (x,(0 : Fin 2))) ⁻¹' {p | l p = (t,0)} := by
      ext x
      exact ⟨fun h => Prod.ext h (Subsingleton.elim _ _), fun h => congrArg Prod.fst h⟩
    rw [he]
    exact (hm _).preimage (measurable_id.prodMk measurable_const)
  · intro x y e
    exact congrArg Prod.fst (hi (a₁ := (x,0)) (a₂ := (y,0))
      (Prod.ext e (Subsingleton.elim _ _)))
  · intro x
    refine ⟨(l (x,1)).1, ?_⟩
    rintro ⟨y, hy⟩
    have he : (y,(0 : Fin 2)) = (x,1) := hi (Prod.ext hy (Subsingleton.elim _ _))
    exact zero_ne_one (congrArg Prod.snd he)

def tagMap (φ : X → Y) (p : X × Fin i) : Y × Fin i := (φ p.1, p.2)

variable (φ : X → Y) (eqv : ∀ (g : G) x, φ (g • x) = g • φ x)
include eqv

theorem dispatch_over (l : Code G Y i j) (p : X × Fin i) :
    tagMap φ (dispatch (l ∘ tagMap φ) p) = dispatch l (tagMap φ p) :=
  Prod.ext (eqv _ _) rfl

theorem injective_over (l : Code G Y i j) (hi : Injective (dispatch l)) :
    Injective (dispatch (l ∘ tagMap φ)) := by
  intro a b hab
  have h : tagMap φ a = tagMap φ b := hi (by
    rw [← dispatch_over φ eqv, ← dispatch_over φ eqv, hab])
  have e : (l (tagMap φ a)).1 • a.1 = (l (tagMap φ b)).1 • b.1 := congrArg Prod.fst hab
  rw [h] at e
  exact Prod.ext (MulAction.injective _ e) (congrArg (Prod.snd (α := Y)) h)

theorem range_over (l : Code G Y i j) :
    range (dispatch (l ∘ tagMap φ)) = tagMap φ ⁻¹' range (dispatch l) := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨tagMap φ a, (dispatch_over φ eqv l a).symm⟩
  · rintro ⟨a,ha⟩
    have e : (l a).1 • a.1 = φ p.1 := congrArg Prod.fst ha
    let b := ((l a).1⁻¹ • p.1, a.2)
    have eb : tagMap φ b = a := by
      refine Prod.ext ?_ rfl
      change φ ((l a).1⁻¹ • p.1) = a.1
      rw [eqv, ← e, inv_smul_smul]
    refine ⟨b, ?_⟩
    unfold dispatch
    rw [comp_apply, eb]
    exact Prod.ext (smul_inv_smul _ _) (congrArg (Prod.snd (α := Y)) ha)

theorem omissions_over (l : Code G Y i 1)
    (hc : ∀ y : Y, ∃ g : G, (g • y, (0 : Fin 1)) ∉ range (dispatch l)) :
    ∀ x : X, ∃ g : G, (g • x, (0 : Fin 1)) ∉ range (dispatch (l ∘ tagMap φ)) := by
  intro x
  obtain ⟨g,hg⟩ := hc (φ x)
  refine ⟨g, ?_⟩
  rw [range_over φ eqv, mem_preimage, tagMap, eqv]
  exact hg

theorem pullback [MeasurableSpace X] [MeasurableSpace Y] (hm : Measurable φ)
    (h : Packs G Y i j) : Packs G X i j := by
  obtain ⟨l,hf,hb,hi⟩ := h
  refine ⟨l ∘ tagMap φ, hf.subset (range_comp_subset_range _ _), ?_, injective_over φ eqv l hi⟩
  exact fun t => (hb t).preimage ((hm.comp measurable_fst).prodMk measurable_snd)

end Paper7
