import Paper7.UnitRayTrace
import Paper2.RootedCover

/-! # Paper 7, §13.3. Physical vertices and disjoint rays

Lift the rule to any realization by color involutions, using the rooted
type at each vertex. The projection need not be injective: equal rooted
types at distinct positions do not identify the physical positions.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.UnitRay
variable {n : ℕ}

open Paper2.Marks (walk)
open Paper2.Rooted (map_walk Position)

/-- A color step on physical vertices projects to a rerooting. -/
structure Cover (n : ℕ) (V : Type) where
  view : V → X n
  go : Palette n → V → V
  inv : ∀ i, Involutive (go i)
  project : ∀ i v, view (go i v) = turn i (view v)

namespace Cover
variable {V W : Type} (C : Cover n V) (r : Family n)

def push (v : V) := (r.pick (C.view v)).elim v (fun i => C.go i v)

theorem ahead (v : V) (i) (h : r.pick (C.view v) = some i) :
    C.push r v = C.go i v := by simp [push,h]

theorem projects (v : V) : C.view (C.push r v) = next r.pick (C.view v) := by
  cases h : r.pick (C.view v) <;> simp [push,next,h,C.project]

theorem transport (B : Cover n W) (u : V → W)
    (hv : ∀ v, B.view (u v) = C.view v) (he : ∀ i v, u (C.go i v) = B.go i (u v))
    (v : V) : u (C.push r v) = B.push r (u v) := by
  cases h : r.pick (C.view v) <;> simp [push,hv,h,he]

theorem inj : Injective (C.push r) := by
  intro x y h
  have e : C.view x = C.view y := r.inj (by rw [← C.projects,← C.projects,h])
  unfold push at h
  rw [e] at h
  cases he : r.pick (C.view y) with
  | none => rw [he] at h; exact h
  | some i => rw [he] at h; exact (C.inv i).injective h

theorem lift_one (v : V) (x : X n) (h : next r.pick x = C.view v) :
    ∃ u, C.view u = x ∧ C.push r u = v := by
  cases e : r.pick x with
  | none =>
    rw [fixed e] at h
    exact ⟨v,h.symm,by simp [push,← h,e]⟩
  | some i =>
    rw [step e] at h
    have hv : C.view (C.go i v) = x := by rw [C.project,← h,invol]
    exact ⟨_,hv,(C.ahead r _ i (by rw [hv,e])).trans (C.inv i v)⟩

theorem lift_many (v : V) (x : X n) (k : ℕ) (h : (next r.pick)^[k] x = C.view v) :
    ∃ u, C.view u = x ∧ (C.push r)^[k] u = v := by
  induction k generalizing v with
  | zero => exact ⟨v,h.symm,rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply'] at h
    obtain ⟨w,hw,e⟩ := C.lift_one r _ _ h
    obtain ⟨u,hu,h'⟩ := ih w hw.symm
    exact ⟨u,hu,by rw [iterate_succ_apply',h',e]⟩

theorem initial (v : V) : Start r.pick (C.view v) ↔ v ∉ range (C.push r) := by
  rw [r.start_iff]
  constructor
  · rintro h ⟨w,rfl⟩
    exact h ⟨_,(C.projects r w).symm⟩
  · rintro h ⟨x,hx⟩
    obtain ⟨w,_,e⟩ := C.lift_one r _ _ hx
    exact h ⟨w,e⟩

/-- Every vertex can reach a start by a finite word. -/
theorem has_start (v : V) :
    ∃ w, Start r.pick (C.view (walk C.go w v)) := by
  obtain ⟨g,hg⟩ := r.complete (C.view v)
  obtain ⟨w,hw⟩ := as_word g
  exact ⟨w,by rw [map_walk C.project,← smul_word,hw]; exact hg⟩

abbrev Roots := {v : V // Start r.pick (C.view v)}

def ray (a : C.Roots r) (j : ℕ) := (C.push r)^[j] a.val

/-- Joint injectivity says the rays are individually simple and
pairwise vertex-disjoint, including starts with identical types. -/
theorem disjoint : Injective (fun a : C.Roots r × ℕ => C.ray r a.1 a.2) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  obtain ⟨he,hk⟩ := separate (C.inj r) ((C.initial r _).mp a.property)
    ((C.initial r _).mp b.property) (j := j) (k := k) h
  exact Prod.ext (Subtype.ext he) hk

theorem projected (a : C.Roots r) (j : ℕ) :
    C.view (C.ray r a j) = (next r.pick)^[j] (C.view a.val) := by
  unfold ray
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply' (next _),C.projects,ih]

theorem covered (v : V) :
    r.pick (C.view v) ≠ none ↔ ∃ a j, C.ray r a j = v := by
  constructor
  · intro hv
    obtain ⟨x,j,hx,e⟩ := r.trace _ hv
    obtain ⟨u,hu,h⟩ := C.lift_many r v x j e
    exact ⟨⟨u,by rw [hu]; exact hx⟩,j,h⟩
  · rintro ⟨a,j,rfl⟩
    rw [C.projected]
    exact r.along a.property.1 j

/-- Every step uses a present edge. Consecutive colors differ, since
using one twice would return to a previous physical vertex. -/
theorem nonbacktracking (a : C.Roots r) :
    ∃ c : ℕ → Palette n, ∀ j,
      r.pick (C.view (C.ray r a j)) = some (c j) ∧
      (star (C.view (C.ray r a j))).has (c j) ∧
      C.ray r a (j+1) = C.go (c j) (C.ray r a j) ∧ c (j+1) ≠ c j := by
  choose c hc using fun j => Option.ne_none_iff_exists'.mp
    ((C.covered r _).mpr ⟨a,j,rfl⟩)
  have e (j) : C.ray r a (j+1) = C.go (c j) (C.ray r a j) :=
    (iterate_succ_apply' (C.push r) j a.val).trans (C.ahead r _ _ (hc j))
  refine ⟨c,fun j => ⟨hc j,r.edge _ _ (hc j),e j,fun he => ?_⟩⟩
  have eq : C.ray r a (j+2) = C.ray r a j := by rw [e (j+1),he,e j,C.inv]
  have h : (a,j+2) = (a,j) := C.disjoint r eq
  exact (by omega : j+2 ≠ j) (congrArg Prod.snd h)

end Cover
end Paper7.TreeGame.UnitRay
