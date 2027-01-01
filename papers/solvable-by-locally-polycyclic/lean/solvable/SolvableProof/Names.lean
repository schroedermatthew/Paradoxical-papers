-- Changed from the original in github.com/RayjunWang/Solvable, commit f77a9a1. See README.md.
import SolvableProof.Colors
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

variable {K' K : Subgroup J}

/-- A valid name for the subgroups `K' ≤ K` gives the same letter on a coset of `K'`, and it
distinguishes points in distinct cosets of `K` joined by any of the specified left
multiplications. -/
structure Valid (K' K : Subgroup J) (T : Finset J) (z : Name J p) : Prop where
  coset : ∀ ⦃v w : J⦄, v⁻¹*w ∈ K' → z v = z w
  detect : ∀ ⦃s : J⦄, s ∈ T → ∀ v : J, z v = z (s*v) → v⁻¹*(s*v) ∈ K

theorem Valid.fixes {T : Finset J} {z : Name J p}
    (h : Valid K' K T z) {v : J} (hv : v ∈ K') : v • z = z := by
  apply Name.ext
  intro i
  exact (h.coset (v := i) (w := i*v) (by simpa using hv)).symm

/-- The edges between the cosets of `K'`. They join only cosets that lie in distinct cosets
of `K`. -/
def cosetEdge (le : K' ≤ K) (T : Finset J) (i : Fin T.card) (x : J ⧸ K') : J ⧸ K' :=
  if Subgroup.quotientMapOfLE le ((layerEnum T i).val • x) = Subgroup.quotientMapOfLE le x then x
  else (layerEnum T i).val • x

theorem cosetEdge_eq (le : K' ≤ K) {T : Finset J} {i : Fin T.card} {v : J}
    (h : v⁻¹*((layerEnum T i).val*v) ∉ K) :
    cosetEdge le T i (v : J ⧸ K') = ((layerEnum T i).val*v : J) :=
  if_neg fun e => h (QuotientGroup.eq.mp e.symm)

theorem of_cosetEdge (le : K' ≤ K) {T : Finset J} {i : Fin T.card} {v : J}
    (h : cosetEdge le T i (v : J ⧸ K') ≠ v) : v⁻¹*((layerEnum T i).val*v) ∉ K :=
  fun m => h (if_pos (QuotientGroup.eq.mpr m).symm)

theorem coset_symm (le : K' ≤ K) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T) :
    Symmetric (cosetEdge le T) := by
  intro i x hx
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  let g := layerEnum T i
  let j := (layerEnum T).symm ⟨g.val⁻¹,hi _ g.property⟩
  have hj : (layerEnum T j).val = g.val⁻¹ := by simp [j]
  have h := of_cosetEdge le hx
  refine ⟨j,?_⟩
  rw [cosetEdge_eq le h,cosetEdge_eq le,hj]
  · exact congrArg _ (inv_mul_cancel_left _ _)
  · rw [hj]
    intro m
    have := K.inv_mem m
    exact h (by simpa [g,mul_assoc] using this)

theorem extend [Countable J] (le : K' ≤ K) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hp : T.card+1 ≤ p)
    (C : Finset J) (z : Name J p)
    (hc : ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K' → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, ∀ w ∈ C,
      (s*v)⁻¹*w ∈ K' → z v = z w → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K' K T z' ∧ ∀ v ∈ C, z' v = z v := by
  let D : Set (J ⧸ K') := {x | ∃ g ∈ C, (g : J ⧸ K') = x}
  let rep := fun x : J ⧸ K' =>
    if h : x ∈ D then (h : ∃ g ∈ C, (g : J ⧸ K') = x).choose else 1
  let f := fun x => z (rep x)
  have hg (v : J) (hv : v ∈ C) : f (v : J ⧸ K') = z v := by
    have h : (v : J ⧸ K') ∈ D := ⟨v,hv,rfl⟩
    have he := (show ∃ g ∈ C, (g : J ⧸ K') = v from h).choose_spec
    unfold f rep
    rw [dif_pos h]
    exact hc _ he.1 _ hv (QuotientGroup.eq.mp he.2)
  have hf : ProperOn (cosetEdge le T) D f := by
    intro i x hx hy hn e
    obtain ⟨v,hv,rfl⟩ := hx
    have hk := of_cosetEdge le hn
    rw [cosetEdge_eq le hk] at hy e
    obtain ⟨w,hw,hq⟩ := hy
    rw [← hq,hg v hv,hg w hw] at e
    exact hk (hd _ (layerEnum T i).property v hv w hw (QuotientGroup.eq.mp hq.symm) e)
  letI : Countable (J ⧸ K') := Function.Surjective.countable
    (f := fun v : J => (v : J ⧸ K')) QuotientGroup.mk_surjective
  obtain ⟨f',hf',he⟩ := extend_properOn _ (coset_symm le hi) hp D f hf
  let z' : Name J p := ⟨fun g => f' (g : J ⧸ K')⟩
  refine ⟨z',⟨?_,?_⟩,fun v h => (he _ ⟨v,h,rfl⟩).trans (hg _ h)⟩
  · intro v w h
    exact congrArg f' (QuotientGroup.eq.mpr h)
  · intro s hs v hv
    by_contra hn
    let i := (layerEnum T).symm ⟨s,hs⟩
    have hs' : (layerEnum T i).val = s := by simp [i]
    have hm : cosetEdge le T i (v : J ⧸ K') = (↑(s*v) : J ⧸ K') := by
      rw [cosetEdge_eq le (by rwa [hs']),hs']
    apply hf' i (v : J ⧸ K')
    · rw [hm]
      exact fun eq => hn (le (QuotientGroup.eq.mp eq.symm))
    · rw [hm]
      exact hv

/-- It suffices to check equality in the patch with one extra layer
of neighbors. -/
theorem extend_one [Countable J] (le : K' ≤ K) {T : Finset J}
    (hi : ∀ s ∈ T, s⁻¹ ∈ T) (hp : T.card+1 ≤ p)
    (C A : Finset J) (hCA : C ⊆ A) (hTA : T*C ⊆ A) (z : Name J p)
    (hc : ∀ v ∈ A, ∀ w ∈ A, v⁻¹*w ∈ K' → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, z v = z (s*v) → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K' K T z' ∧ ∀ v ∈ C, z' v = z v := by
  apply extend le hi hp C z (fun v hv w hw => hc v (hCA hv) w (hCA hw))
  intro s hs v hv w hw h e
  exact hd s hs v hv (e.trans (hc _ (hTA (Finset.mul_mem_mul hs hv)) _ (hCA hw) h).symm)

end SolvableHyperfinite.Charts
