import Paper5.ReductionStages
import Paper5.SharedRay
import Paper5.BoundarySubgroup
import Paper5.ColorCut

/-!
# The finite leaf property for the exterior forest in §13

Positive and negative letters index all incidences at a vertex.
In a finite part of a free Cayley graph pick a vertex of maximum
reduced-word length in one coset. At most one incidence can stay
in the finite part, since every other letter increases the length.
-/

noncomputable section
namespace Paper5.Exterior
open Classical Finset

abbrev Index (k : ℕ) := Fin (k+3)
abbrev Letter (k : ℕ) := Index k × Bool

variable {G : Type} [Group G] {k : ℕ}

def rev (p : Letter k) : Letter k := (p.1,!p.2)
@[simp] theorem rev_rev (p : Letter k) : rev (rev p) = p := by simp [rev]

structure Basis (G : Type) [Group G] (k : ℕ) where
  map : FreeGroup (Index k) →* G
  inj : Function.Injective map

def basis (φ : FreeGroup Bool →* G) (hφ : Function.Injective φ) (k : ℕ) : Basis G k where
  map := φ.comp (Scale.inclusion (k+1))
  inj := hφ.comp (Scale.inclusion_injective _)

namespace Basis
variable (d : Basis G k)

def step (p : Letter k) := d.map (FreeGroup.mk [p])
def pos (i : Index k) := d.step (i,true)
def S := univ.image d.step

@[simp] theorem step_true (i) : d.step (i,true) = d.pos i := rfl

@[simp] theorem step_rev (p : Letter k) : d.step (rev p) = (d.step p)⁻¹ := by
  rw [step,step,← map_inv,FreeGroup.inv_mk]
  rfl

@[simp] theorem step_false (i) : d.step (i,false) = (d.pos i)⁻¹ :=
  d.step_rev (i,true)

theorem injective : Function.Injective d.step := by
  intro p q h
  have e := congrArg FreeGroup.toWord (d.inj h)
  simpa [FreeGroup.toWord_mk] using e

theorem ne (p : Letter k) : d.step p ≠ 1 := by
  intro h
  have e := congrArg FreeGroup.toWord (d.inj (h.trans (map_one d.map).symm))
  simp [FreeGroup.toWord_mk] at e

theorem mem (p : Letter k) : d.step p ∈ d.S :=
  mem_image.mpr ⟨p,mem_univ _,rfl⟩

theorem symm (s) (h : s ∈ d.S) : s⁻¹ ∈ d.S := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  rw [← step_rev]
  exact d.mem _

theorem no_one : (1 : G) ∉ d.S := by
  intro h
  obtain ⟨p,_,he⟩ := mem_image.mp h
  exact d.ne p he

theorem card : d.S.card = 2*(k+3) := by
  unfold S
  rw [card_image_of_injective _ d.injective]
  simp [Letter,Index,mul_comm]

theorem leaf (U : Finset G) (hu : U.Nonempty) :
    ∃ x ∈ U, ∀ p q, x*d.step p ∈ U → x*d.step q ∈ U → p = q := by
  obtain ⟨z,hz⟩ := hu
  let W := {w | z*d.map w ∈ U}
  have fin : W.Finite := U.finite_toSet.preimage ((mul_right_injective z).comp d.inj).injOn
  have ne : (1 : FreeGroup (Index k)) ∈ W := by simpa [W]
  obtain ⟨w,hw,mx⟩ := exists_max_image fin.toFinset (fun w => w.toWord.length)
    ⟨_,fin.mem_toFinset.mpr ne⟩
  refine ⟨_,fin.mem_toFinset.mp hw,fun p q hp hq => ?_⟩
  have last (p : Letter k) (hp : z*d.map w*d.step p ∈ U) :
      w.toWord.getLast? = some (rev p) := by
    have h : w * FreeGroup.mk [p] ∈ W := by
      change z*d.map (w * FreeGroup.mk [p]) ∈ U
      rw [map_mul,← mul_assoc]
      exact hp
    have l := mx _ (fin.mem_toFinset.mpr h)
    obtain ⟨i,t⟩ := p
    rw [FreeGroup.toWord_mul_mk_eq] at l
    by_contra hn
    change w.toWord.getLast? ≠ some (i,!t) at hn
    rw [ite_eq_right hn,List.length_concat] at l
    omega
  have e := Option.some.inj ((last p hp).symm.trans (last q hq))
  simpa using congrArg rev e

end Basis
end Paper5.Exterior
