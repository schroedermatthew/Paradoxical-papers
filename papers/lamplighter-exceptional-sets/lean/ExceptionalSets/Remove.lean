import ExceptionalSets.Waiting

/-! # §1. Removing the orbit saturation of the exceptional set -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]
local instance removeMeasurable : MeasurableSpace ℤ_[p] := borel _
local instance removeBorel : BorelSpace ℤ_[p] := ⟨rfl⟩

namespace Exhaustion
variable {T : Pair p} {X Y : Set ℤ_[p]} (H : Exhaustion T X)

/-- Restrict the domain, keeping each stage unchanged on the new domain. -/
def restrict (sub : Y ⊆ X) (b : MeasurableSet Y) (large : Y ∈ residual ℤ_[p])
    (inv : ∀ i (x : Y), T i x ∈ Y) : Exhaustion T Y where
  domain := b
  large := large
  inv := inv
  H n := Setoid.comap (Set.inclusion sub) (H.H n)
  finite n x := (H.finite n _).preimage (Set.inclusion_injective sub).injOn
  borelGraph n := by
    have f : Measurable (Set.inclusion sub) := measurable_subtypeVal.subtype_mk
    exact (H.borelGraph n).comp ((f.comp measurable_fst).prodMk (f.comp measurable_snd))
  inc e x y := H.inc e (Set.inclusion sub x) (Set.inclusion sub y)
  hit i x := H.hit i (Set.inclusion sub x)

theorem restrict_wait (sub : Y ⊆ X) (b : MeasurableSet Y) (large : Y ∈ residual ℤ_[p])
    (inv : ∀ i (x : Y), T i x ∈ Y) (x : Y) :
    (H.restrict sub b large inv).wait x = H.wait (Set.inclusion sub x) := by
  apply le_antisymm
  · apply ((H.restrict sub b large inv).wait_le _ _).mpr
    exact (H.wait_le _ _).mp le_rfl
  · apply (H.wait_le _ _).mpr
    exact ((H.restrict sub b large inv).wait_le _ _).mp le_rfl

theorem restrict_F (sub : Y ⊆ X) (b : MeasurableSet Y) (large : Y ∈ residual ℤ_[p])
    (inv : ∀ i (x : Y), T i x ∈ Y) :
    (H.restrict sub b large inv).stages.F = H.stages.F := by
  let A := H.restrict sub b large inv
  have same (n : ℕ) : ∀ᶠ y in residual ℤ_[p], y ∈ A.stages.W n ↔ y ∈ H.stages.W n := by
    filter_upwards [large] with y hy
    have e := A.extended_iff ⟨y,hy⟩ n
    rw [show A.wait _ = _ from H.restrict_wait sub b large inv ⟨y,hy⟩] at e
    exact e.trans (H.extended_iff (Set.inclusion sub ⟨y,hy⟩) n).symm
  ext x
  change x ∈ exceptional A.stages.W ↔ x ∈ exceptional H.stages.W
  constructor
  · rintro h ⟨U,op,hx,n,k⟩
    apply h
    refine ⟨U,op,hx,n,?_⟩
    filter_upwards [k,same n] with y hy e a
    exact e.mpr (hy a)
  · rintro h ⟨U,op,hx,n,k⟩
    apply h
    refine ⟨U,op,hx,n,?_⟩
    filter_upwards [k,same n] with y hy e a
    exact e.mp (hy a)

def word (T : Pair p) : List (Bool × Bool) → iso p
  | [] => Homeomorph.refl _
  | (i,b)::l => (if b then T i else (T i).symm).trans (word T l)

/-- Avoid every translate, including the empty word. -/
def safe (T : Pair p) (F : Set ℤ_[p]) :=
  {x | ∀ l, word T l x ∉ F}

theorem safe_borel {F : Set ℤ_[p]} (cl : IsClosed F) : MeasurableSet (safe T F) := by
  have e : safe T F = ⋂ l, (word T l) ⁻¹' Fᶜ := by ext; simp [safe]
  rw [e]
  exact MeasurableSet.iInter fun l => cl.isOpen_compl.measurableSet.preimage
    (word T l).continuous.measurable

theorem safe_large {F : Set ℤ_[p]} (tiny : IsNowhereDense F) : safe T F ∈ residual ℤ_[p] := by
  apply eventually_countable_forall.mpr
  intro l
  exact (tendsto_residual_of_isOpenMap (word T l).continuous (word T l).isOpenMap).eventually
    tiny.isMeagre

theorem safe_inv {F : Set ℤ_[p]} (i : Bool) {x : ℤ_[p]} (hx : x ∈ safe T F) :
    T i x ∈ safe T F ∧ (T i).symm x ∈ safe T F :=
  ⟨fun l => hx ((i,true)::l),fun l => hx ((i,false)::l)⟩

theorem delete_saturation :
    ∃ (Y : Set ℤ_[p]) (A : Exhaustion T Y), Y = X ∩ safe T H.stages.F ∧
      A.stages.F = H.stages.F ∧ Disjoint Y A.stages.F ∧
      ∀ n (x y : Y) (h : x.val ∈ X) (k : y.val ∈ X),
        (A.H n).r x y ↔ (H.H n).r ⟨x,h⟩ ⟨y,k⟩ := by
  obtain ⟨cl,tiny,_⟩ := H.stages.lemma2
  let Y := X ∩ safe T H.stages.F
  have b : MeasurableSet Y := H.domain.inter (safe_borel cl)
  have large : Y ∈ residual ℤ_[p] := inter_mem H.large (safe_large tiny)
  have inv (i) (x : Y) : T i x ∈ Y := ⟨H.inv i ⟨x.val,x.prop.1⟩,(safe_inv i x.prop.2).1⟩
  have sub : Y ⊆ X := inter_subset_left
  have eq := H.restrict_F sub b large inv
  refine ⟨Y,H.restrict sub b large inv,rfl,eq,?_,fun _ _ _ _ _ => Iff.rfl⟩
  rw [eq]
  exact Set.disjoint_left.mpr fun _ h => h.2 []

#print axioms delete_saturation
end Exhaustion
end ExceptionalSets
