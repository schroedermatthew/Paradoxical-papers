import Paper2.Exceptional

/-! Appendix A.1. Vertices of a rooted tree correspond to reduced legal
words. A collision of their rooted descriptions supplies a closed walk
without immediate reversal, even if its projection has parallel edges. -/

namespace Paper2.Rooted
open Marks

variable {P C : Type*} (τ : C → P → P)

/-- Words act from right to left. A genuine step changes rooted type.
In the tree space this is equivalent to presence, since sides alternate. -/
def Live (x : P) : List C → Prop
  | [] => True
  | i :: w => Live x w ∧ τ i (walk τ w x) ≠ walk τ w x

def Path (x : P) (w : List C) := Live τ x w ∧ w.IsChain (· ≠ ·)

def Collision (x : P) : Prop :=
  ∃ u v, Path τ x u ∧ Path τ x v ∧ u ≠ v ∧ walk τ u x = walk τ v x

/-- Distinct vertices have the same rooted type at some choice of root.
Quantifying over the component makes rerooting invariance explicit. -/
def Nonrigid (x : P) : Prop := ∃ w, Collision τ (walk τ w x)

variable {τ} {x : P} {u v : List C}

theorem reverse_walk (hi : ∀ i, Function.Involutive (τ i)) (w : List C) (x : P) :
    walk τ w.reverse (walk τ w x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, walk_append]
    change walk τ w.reverse (τ i (τ i (walk τ w x))) = x
    rw [hi i,ih]

theorem live_append (x : P) (u v : List C) :
    Live τ x (u ++ v) ↔ Live τ (walk τ v x) u ∧ Live τ x v := by
  induction u with
  | nil => simp [Live]
  | cons i w ih =>
    simp only [List.cons_append,Live,ih,walk_append]
    tauto

theorem Live.reverse (hi : ∀ i, Function.Involutive (τ i)) (h : Live τ x u) :
    Live τ (walk τ u x) u.reverse := by
  induction u with
  | nil => trivial
  | cons i w ih =>
    rw [Live] at h
    rw [List.reverse_cons,live_append]
    change Live τ (τ i (τ i (walk τ w x))) w.reverse ∧ Live τ (τ i (walk τ w x)) [i]
    rw [hi i]
    exact ⟨ih h.1,trivial,fun he => h.2 (he.symm.trans (hi i _))⟩

theorem Live.drop (h : Live τ x u) (j : ℕ) : Live τ x (u.drop j) :=
  (live_append x (u.take j) (u.drop j)).mp (by rwa [List.take_append_drop]) |>.2

/-- Delete the common final steps. Traversing the remaining two paths
in opposite directions now gives a nonempty reduced return. -/
theorem Collision.loop (hi : ∀ i, Function.Involutive (τ i)) (h : Collision τ x) :
    ∃ w, w ≠ [] ∧ Path τ x w ∧ walk τ w x = x := by
  obtain ⟨u,v,hu,hv,ne,he⟩ := h
  induction u generalizing v with
  | nil => exact ⟨v,ne.symm,hv,he.symm⟩
  | cons i u ih =>
    cases v with
    | nil => exact ⟨_,ne,hu,he⟩
    | cons j v =>
      by_cases heq : i = j
      · subst j
        exact ih v ⟨hu.1.1,hu.2.tail⟩ ⟨hv.1.1,hv.2.tail⟩
          (fun h => ne (congrArg (List.cons i) h)) ((hi i).injective he)
      · refine ⟨(j::v).reverse ++ (i::u),by simp,⟨?_,?_⟩,?_⟩
        · rw [live_append,he]
          exact ⟨hv.1.reverse hi,hu.1⟩
        · have rev : (j::v).reverse.IsChain (· ≠ ·) :=
            List.isChain_reverse.mpr (hv.2.imp (fun _ _ h => Ne.symm h))
          exact rev.append hu.2 (by simp [Ne.symm heq])
        · rw [walk_append,he,reverse_walk hi]

/-- Traverse the loop by dropping successive letters. -/
theorem Collision.reduced (hi : ∀ i, Function.Involutive (τ i)) (h : Collision τ x) :
    HasReducedReturn τ x := by
  obtain ⟨w,hn,⟨hl,hc⟩,he⟩ := h.loop hi
  have hp : 0 < w.length := List.length_pos_iff.mpr hn
  let c (j : ℕ) := w.getD j w[0]
  let v (j : ℕ) := walk τ (w.drop j) x
  refine ⟨w.length,v,c,hp,by simpa [v] using he,by simp [v,walk],?_,?_⟩
  · intro j hj
    have hl' := hl.drop j
    rw [List.drop_eq_getElem_cons hj,Live] at hl'
    have eq : v j = τ (c j) (v (j+1)) := by
      unfold v c
      rw [List.drop_eq_getElem_cons hj,List.getD_eq_getElem _ _ hj]
      rfl
    rw [eq,hi]
    unfold c
    rw [List.getD_eq_getElem _ _ hj]
    exact ⟨rfl,hl'.2.symm⟩
  · intro j hj
    unfold c
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    exact (List.isChain_iff_getElem.mp hc j hj).symm

theorem Nonrigid.step (hi : ∀ i, Function.Involutive (τ i)) (h : Nonrigid τ x) (i : C) :
    Nonrigid τ (τ i x) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w ++ [i],?_⟩
  rw [walk_append]
  change Collision τ (walk τ w (τ i (τ i x)))
  rwa [hi i]

theorem nonrigid_step_iff (hi : ∀ i, Function.Involutive (τ i)) (x : P) (i : C) :
    Nonrigid τ (τ i x) ↔ Nonrigid τ x :=
  ⟨fun h => by simpa only [hi i x] using h.step hi i,fun h => h.step hi i⟩

theorem no_loop (h : ¬ Nonrigid τ x) (v : List C) {w : List C} (hn : w ≠ [])
    (hp : Path τ (walk τ v x) w) : walk τ w (walk τ v x) ≠ walk τ v x :=
  fun he => h ⟨v,w,[],hp,⟨trivial,by simp⟩,hn,he⟩

section Lift

variable {Q : Type*} {σ : C → Q → Q} {f : Q → P}

theorem map_walk (hf : ∀ i y, f (σ i y) = τ i (f y)) (w : List C) (y : Q) :
    f (walk σ w y) = walk τ w (f y) := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (hf _ _).trans (congrArg (τ i) ih)

theorem map_live (inj : Function.Injective f) (hf : ∀ i y, f (σ i y) = τ i (f y))
    (w : List C) (y : Q) : Live σ y w ↔ Live τ (f y) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [Live,ih,← map_walk hf,← hf,inj.ne_iff]

theorem lift_reduced (hi : ∀ i, Function.Involutive (σ i))
    (inj : Function.Injective f) (hf : ∀ i y, f (σ i y) = τ i (f y))
    {y : Q} (h : Nonrigid τ (f y)) :
    ∃ w, HasReducedReturn σ (walk σ w y) := by
  obtain ⟨w,u,v,hu,hv,ne,he⟩ := h
  refine ⟨w,Collision.reduced hi ⟨u,v,⟨?_,hu.2⟩,⟨?_,hv.2⟩,ne,?_⟩⟩
  · rw [map_live inj hf,map_walk hf]
    exact hu.1
  · rw [map_live inj hf,map_walk hf]
    exact hv.1
  · apply inj
    simpa only [map_walk hf] using he

end Lift

section Borel

variable [TopologicalSpace P]

theorem continuous_walk (hc : ∀ i, Continuous (τ i)) (w : List C) :
    Continuous (walk τ w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (hc i).comp ih

variable [T2Space P] [MeasurableSpace P] [BorelSpace P]

theorem measurable_path (hc : ∀ i, Continuous (τ i)) (w : List C) :
    MeasurableSet {x | Path τ x w} := by
  have hl (u) : MeasurableSet {x | Live τ x u} := by
    induction u with
    | nil => simp [Live]
    | cons i u ih =>
      exact ih.inter (isClosed_eq ((hc i).comp (continuous_walk hc u))
        (continuous_walk hc u)).measurableSet.compl
  have hm : MeasurableSet { _x : P | w.IsChain (· ≠ ·) } := by
    by_cases h : w.IsChain (· ≠ ·) <;> simp [h]
  exact (hl w).inter hm

theorem measurable_nonrigid [Countable C] (hc : ∀ i, Continuous (τ i)) :
    MeasurableSet {x | Nonrigid τ x} := by
  have hm : MeasurableSet {x | Collision τ x} := by
    simp only [Collision,Set.ofPred_exists,Set.ofPred_and]
    refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
      (measurable_path hc u).inter ((measurable_path hc v).inter (MeasurableSet.inter ?_
        (isClosed_eq (continuous_walk hc u) (continuous_walk hc v)).measurableSet))
    by_cases h : u = v <;> simp [h]
  have eq : {x | Nonrigid τ x} = ⋃ w, walk τ w ⁻¹' {x | Collision τ x} := by
    ext x
    simp [Nonrigid]
  rw [eq]
  exact MeasurableSet.iUnion fun w => (continuous_walk hc w).measurable hm

end Borel

end Paper2.Rooted
