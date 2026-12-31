import Paper7.UnitRayLift

/-! # Paper 7, §13.3. The actual tree of a rooted type

Use the reduced-word positions from Paper 2. Keep just the component
reachable from the empty word with absent colors disabled. The auxiliary
bits in a representative do not enter the Borel decision at a vertex.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.UnitRay
variable {n : ℕ}

open Paper2.Marks (walk)
open Paper2.Rooted (map_walk Position)

namespace Family
variable (r : Family n)

private theorem has_level (x : X n) :
    ∃ k : ℕ, r.pick x = none ∨ x ∈ level (next r.pick) k := by
  by_cases hx : r.pick x = none
  · exact ⟨0,.inl hx⟩
  obtain ⟨a,k,ha,he⟩ := r.trace x hx
  exact ⟨k,.inr ⟨a,(r.start_iff a).mp ha,he⟩⟩

/-- Number of backwards steps to an initial point, zero off the rays. -/
def height (x : X n) := Nat.find (r.has_level x)

theorem measurable_height : Measurable r.height := by
  apply measurable_find
  intro k
  have h : MeasurableSet {x | r.pick x = none} := by
    have e : {x | r.pick x = none} = {x | r.pick x ≠ none}ᶜ := by ext x; simp
    rw [e]
    exact r.used.compl
  exact h.union (measurable_level r.measurable r.inj k)

theorem reads_height (a : X n) (ha : Start r.pick a) (k : ℕ) :
    r.height ((next r.pick)^[k] a) = k := by
  obtain ⟨b,hb,e⟩ := (Nat.find_spec (r.has_level _)).resolve_left (r.along ha.1 k)
  exact (separate r.inj hb ((r.start_iff a).mp ha) e).2

theorem backtrace (x : X n) (hx : r.pick x ≠ none) (k : ℕ) :
    r.height x = k ↔ x ∈ range (next r.pick)^[k] ∧ x ∉ range (next r.pick)^[k+1] := by
  rw [← level_iff r.inj]
  constructor
  · rintro rfl
    exact (Nat.find_spec (r.has_level x)).resolve_left hx
  · rintro ⟨a,ha,rfl⟩
    exact r.reads_height a ((r.start_iff a).mpr ha) k

theorem rise (x : X n) (hx : r.pick x ≠ none) :
    r.height (next r.pick x) = r.height x + 1 := by
  obtain ⟨a,k,ha,rfl⟩ := r.trace x hx
  rw [r.reads_height _ ha,← iterate_succ_apply' (next r.pick) k a,r.reads_height _ ha]

end Family

/-- Exactly the reachable physical positions, without identifying equal
rooted descriptions at different vertices. -/
abbrev Vertex (t : (D n).Tree) :=
  ↥(range (fun w => walk ((D n).liftMove t) w Position.root))

def root (t : (D n).Tree) : Vertex t := ⟨Position.root,[],rfl⟩

def physical (t : (D n).Tree) : Cover n (Vertex t) where
  view v := forget (walk (D n).turn v.val.val t)
  go i v := ⟨(D n).liftMove t i v.val,by
    obtain ⟨w,hw⟩ := v.property
    exact ⟨i::w,congrArg ((D n).liftMove t i) hw⟩⟩
  inv i v := Subtype.ext ((D n).lift_invol t i v.val)
  project i v := (congrArg forget ((D n).lift_project t i v.val)).trans (turn_forget _ _)

theorem view_at (t : (D n).Tree) (v : Vertex t) :
    (physical t).view v = walk turn v.val.val (forget t) :=
  map_walk (f := forget) (σ := (D n).turn) (τ := turn) turn_forget v.val.val t

/-- Reading a decision at any position is independent of the initial
description. At a rerooting the same decision is made at the new root. -/
theorem reroot (r : Family n) (t u : (D n).Tree) (v : Vertex t) (w : Vertex u)
    (e : walk turn v.val.val (forget t) = walk turn w.val.val (forget u)) :
    r.pick ((physical t).view v) = r.pick ((physical u).view w) := by
  rw [view_at,view_at,e]

/-- A single package of the physical conclusions, for every representative
of every rooted type. A ray is indexed by its actual initial vertex. -/
def Realizes (r : Family n) (t : (D n).Tree) :=
  let C := physical t
  Nonempty (C.Roots r) ∧
  Injective (fun a : C.Roots r × ℕ => C.ray r a.1 a.2) ∧
  (∀ v, r.pick (C.view v) ≠ none ↔ ∃ a j, C.ray r a j = v) ∧
  ∀ a, ∃ c : ℕ → Palette n, ∀ j,
    r.pick (C.view (C.ray r a j)) = some (c j) ∧
    (star (C.view (C.ray r a j))).has (c j) ∧
    C.ray r a (j+1) = C.go (c j) (C.ray r a j) ∧ c (j+1) ≠ c j

theorem realizes (r : Family n) (t : (D n).Tree) : Realizes r t := by
  let C := physical t
  obtain ⟨w,hw⟩ := C.has_start r (root t)
  exact ⟨⟨⟨_,hw⟩⟩,C.disjoint r,C.covered r,C.nonbacktracking r⟩

theorem physical_iff :
    (∃ f : X n → X n, Within n 1 f) ↔
    ∃ r : Family n, ∀ x : X n, ∃ t : (D n).Tree, forget t = x ∧ Realizes r t := by
  rw [← iff_radius_one]
  constructor
  · rintro ⟨r⟩
    refine ⟨r,fun x => ?_⟩
    obtain ⟨t,ht⟩ := onto x
    exact ⟨t,ht,realizes r t⟩
  · rintro ⟨r,_⟩
    exact ⟨r⟩

end Paper7.TreeGame.UnitRay
