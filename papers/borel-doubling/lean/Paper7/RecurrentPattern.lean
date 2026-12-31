import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Union
import Paper7.RecurrentBase

/-! # Paper 7 §5.2. Closing a finite pattern

A request uses words on the right, read in travel order. First specify
all earlier stars along their prefixes. At every such site append every
potential target patch, even when the landing test is vacuous. These
extra specifications are harmless because all values come from the
same witness. Earlier target patches already contain their dependencies.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

abbrev Request := Finset ((Word × ℕ) × Star)

def Request.fitsAt (q : Request) (j b : ℕ) :=
  ∀ a ∈ q, a.1.2 < j ∧ Before b a.1.1

def Request.holds (q : Request) (z : Raw) :=
  ∀ a ∈ q, z (FreeGroup.mk a.1.1,a.1.2) = a.2

def Request.roots (q : Request) : Finset Word :=
  insert [] (q.biUnion fun a => a.1.1.inits.toFinset)

def attach (w : Word) (a : Word × ℕ) : Word × ℕ := (w ++ a.1,a.2)

def fill (p : Plan) (j : ℕ) (q : Request) : Patch :=
  q.roots.biUnion fun w => (Finset.range j).biUnion fun i =>
    insert (w,i) ((p i).patch.image (attach w))

theorem mem_fill {p : Plan} {j : ℕ} {q : Request} {x : Word × ℕ} :
    x ∈ fill p j q ↔ ∃ w ∈ q.roots, ∃ i < j,
      x = (w,i) ∨ ∃ a ∈ (p i).patch, attach w a = x := by
  simp only [fill,Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_image]

theorem fill_star {p : Plan} {j : ℕ} {q : Request} {w : Word} {i : ℕ}
    (hw : w ∈ q.roots) (hi : i < j) : (w,i) ∈ fill p j q :=
  mem_fill.mpr ⟨w,hw,i,hi,.inl rfl⟩

theorem fill_patch {p : Plan} {j : ℕ} {q : Request} {w : Word} {i : ℕ}
    (hw : w ∈ q.roots) (hi : i < j) {a} (ha : a ∈ (p i).patch) :
    attach w a ∈ fill p j q :=
  mem_fill.mpr ⟨w,hw,i,hi,.inr ⟨a,ha,rfl⟩⟩

theorem Request.cover {q : Request} {j b} (ok : q.fitsAt j b) (p : Plan)
    {a} (ha : a ∈ q) : a.1 ∈ fill p j q := by
  apply fill_star (w := a.1.1) (i := a.1.2) _ (ok a ha).1
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨a,ha,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr (List.prefix_refl _))⟩)

theorem Request.before {q : Request} {j b} (ok : q.fitsAt j b) {w} (hw : w ∈ q.roots) :
    Before b w := by
  rcases Finset.mem_insert.mp hw with rfl|h
  · simp [Before]
  obtain ⟨a,ha,hu⟩ := Finset.mem_biUnion.mp h
  obtain ⟨v,hv⟩ := (List.mem_inits _ _).mp (List.mem_toFinset.mp hu)
  intro c hc
  apply (ok a ha).2 c
  rw [← hv]
  exact List.mem_append_left _ hc

theorem Request.initial {q : Request} {w u : Word} (hw : w ∈ q.roots)
    (pre : u <+: w) : u ∈ q.roots := by
  rcases Finset.mem_insert.mp hw with rfl|h
  · obtain rfl := List.prefix_nil.mp pre
    exact Finset.mem_insert_self _ _
  obtain ⟨a,ha,hu⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨a,ha,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr
      (pre.trans ((List.mem_inits _ _).mp (List.mem_toFinset.mp hu))))⟩)

theorem fill_older {p : Plan} {j b} {q : Request} (prev : Previous j b p)
    (ok : q.fitsAt j b) : ∀ x ∈ fill p j q, x.2 < j ∧ Before b x.1 := by
  intro x hx
  obtain ⟨w,hw,i,hi,h⟩ := mem_fill.mp hx
  have before := Request.before ok hw
  rcases h with rfl|⟨a,ha,rfl⟩
  · exact ⟨hi,before⟩
  obtain ⟨lt,bnd⟩ := (prev i hi).2 a ha
  refine ⟨lt.trans hi,fun s hs => ?_⟩
  rcases List.mem_append.mp hs with h|h
  · exact before _ h
  · exact (bnd _ h).trans_le ((Nat.le_add_right _ _).trans (prev i hi).1)

/-- Each word naming a specified vertex is connected to the root with
both ends of every step present at the level of the step. -/
inductive Reach (p : Plan) (F : Patch) : Word → Prop
  | root : Reach p F []
  | step {w : Word} {s : Slot} {i : ℕ} : Reach p F w → s ∈ (p i).slots →
      (w,i) ∈ F → (w ++ [s],i) ∈ F → Reach p F (w ++ [s])

def Covered (p : Plan) (b j : ℕ) :=
  ∀ a : Slot, a.1 < b → ∃ i < j, a ∈ (p i).slots

structure Complete (p : Plan) (F : Patch) : Prop where
  path : ∀ a ∈ F, Reach p F a.1
  down : ∀ a ∈ F, ∀ i ≤ a.2, (a.1,i) ∈ F
  includeTargets : ∀ a ∈ F, ∀ u ∈ (p a.2).patch, attach a.1 u ∈ F

theorem Reach.attach {p : Plan} {A B : Patch} {v w : Word}
    (start : Reach p B v) (h : Reach p A w)
    (sub : ∀ a ∈ A, Recurrent.attach v a ∈ B) : Reach p B (v++w) := by
  induction h with
  | root => simpa using start
  | @step u s i _ slot atU atS ih =>
    rw [← List.append_assoc]
    apply Reach.step ih slot (sub _ atU)
    simpa only [Recurrent.attach,List.append_assoc] using sub _ atS

theorem fill_complete {p : Plan} {j b} {q : Request} (cov : Covered p b j)
    (ok : q.fitsAt j b) (old : ∀ i < j, Complete p (p i).patch) :
    Complete p (fill p j q) := by
  have reach (w) (hw : w ∈ q.roots) : Reach p (fill p j q) w := by
    induction w using List.reverseRecOn with
    | nil => exact .root
    | append_singleton v a ih =>
      have hv := Request.initial hw (show v <+: v ++ [a] from ⟨_,rfl⟩)
      obtain ⟨i,hi,h⟩ := cov a (Request.before ok hw a (by simp))
      exact .step (ih hv) h (fill_star hv hi) (fill_star hw hi)
  constructor
  · intro a ha
    obtain ⟨w,hw,i,hi,h⟩ := mem_fill.mp ha
    rcases h with rfl|⟨u,hu,rfl⟩
    · exact reach w hw
    · exact Reach.attach (reach w hw) ((old i hi).path u hu) (fun _ => fill_patch hw hi)
  · intro a ha k hk
    obtain ⟨w,hw,i,hi,h⟩ := mem_fill.mp ha
    rcases h with rfl|⟨u,hu,rfl⟩
    · exact fill_star hw (hk.trans_lt hi)
    · exact fill_patch hw hi ((old i hi).down u hu k hk)
  · intro a ha u hu
    obtain ⟨w,hw,i,hi,h⟩ := mem_fill.mp ha
    rcases h with rfl|⟨v,hv,rfl⟩
    · exact fill_patch hw hi hu
    · simpa only [attach,List.append_assoc] using
        fill_patch hw hi ((old i hi).includeTargets v hv u hu)

end Paper7.Recurrent
