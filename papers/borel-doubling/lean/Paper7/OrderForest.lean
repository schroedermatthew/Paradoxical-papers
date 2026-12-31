import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Paper7.OrderCells
import Paper7.PairBorel

/-! # Paper 7, §§8.4 and 9.2. Running a finite rule on the ranked forest

Words are read from the top toward a descendant. The route of each point
toward its ancestors is unique even when the original action has stabilizers.
Every bounded remainder rule gives a Borel disjoint partition by emissions.
-/

noncomputable section
open Classical Function Filter
namespace Paper7.Ordering

open Pairing Cells

variable {X I : Type*}

/-- Follow a word of child labels down from a top. -/
def read (g : I → X ≃ X) : X → List I → X
  | x, [] => x
  | x, i :: w => read g ((g i).symm x) w

theorem read_append (g : I → X ≃ X) (x : X) (u v : List I) :
    read g x (u ++ v) = read g (read g x u) v := by
  induction u generalizing x <;> simp [read, *]

theorem read_steps {R : X → X → Prop} (g : I → X ≃ X)
    (hg : ∀ i x, Steps R 1 x (g i x)) {n : ℕ} {u v : List I}
    (h : Steps Child n u v) (x : X) : Steps R n (read g x u) (read g x v) := by
  induction h with
  | stay => exact .stay _
  | @edge a b h =>
    obtain ⟨i,rfl⟩ := h
    rw [read_append,read,read]
    simpa using (hg i ((g i).symm (read g x a))).rev
  | rev _ ih => exact ih.rev
  | join _ _ h a b => exact a.join b h

/-- A bottom-up rule sends a subset of the current words to the parent. -/
structure Rule (I : Type*) where
  send : Pool I → Pool I
  sub : ∀ S, send S ⊆ S
  inv : Pool I → Prop
  step : ∀ (C : Finset I) (A : I → Pool I), (∀ i ∈ C, inv (A i)) →
    inv (send (collect C A))
  fuel : ℕ
  bound : ∀ S, inv S → ∀ w ∈ S, w.length < fuel

def alternates (I : Type*) (k : ℕ) (hk : 2 ≤ k) : Rule I where
  send := give k
  sub := give_subset hk
  inv := Good k
  step _ _ := give_good hk
  fuel := 4*k
  bound _ h _ := length_limit h

variable [MeasurableSpace X]

theorem read_measurable (g : I → X ≃ X) (hg : ∀ i, Measurable (g i).symm)
    (w : List I) : Measurable (fun x => read g x w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (hg i)

/-- A countable code followed by a measurable map depending on that code. -/
theorem measurable_switch {A Y : Type*} [Countable A] [MeasurableSpace Y]
    {a : X → A} (ha : BorelChoice a) (f : A → X → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (a x) x) := by
  intro s hs
  have eq : (fun x => f (a x) x) ⁻¹' s = ⋃ i, {x | a x = i} ∩ (f i ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩, by rintro ⟨_,rfl,h⟩; exact h⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => (ha i).inter (hf i hs)

/-- A partition indexed by its emitting tops. Cells may be empty. -/
structure Emission (g : I → X ≃ X) where
  cell : X → Pool I
  top : X → X
  word : X → List I
  cells : BorelChoice cell
  tops : Measurable top
  words : BorelChoice word
  here : ∀ x, word x ∈ cell (top x)
  returns : ∀ x, read g (top x) (word x) = x
  unique : ∀ x w, w ∈ cell x → top (read g x w) = x ∧ word (read g x w) = w

/-- Input data from the construction of §8.1. -/
structure Forest (I X : Type*) [MeasurableSpace X] where
  g : I → X ≃ X
  a : X → I
  rank : X → ℕ
  rise : ∀ x, rank x < rank (parent g a x)
  move : ∀ i, Measurable (g i)
  back : ∀ i, Measurable (g i).symm
  label : BorelChoice a

namespace Forest

variable [Fintype I] (F : Forest I X) (D : Rule I)

abbrev up := parent F.g F.a

theorem up_measurable : Measurable F.up := measurable_switch F.label (fun i => F.g i) F.move

def children (x : X) : Finset I :=
  Finset.univ.filter fun i => F.a ((F.g i).symm x) = i

theorem mem_child {x : X} {i : I} : i ∈ F.children x ↔ F.a ((F.g i).symm x) = i := by
  simp [children]

theorem parent_child {x : X} {i : I} (hi : i ∈ F.children x) :
    parent F.g F.a ((F.g i).symm x) = x := by
  simp [parent,F.mem_child.mp hi]

def stage : ℕ → X → Pool I
  | 0, _ => ∅
  | n+1, x => collect (F.children x)
      (fun i => D.send (stage n ((F.g i).symm x)))

def raw (x : X) := F.stage D (F.rank x + 1) x

def emitted (x : X) := F.raw D x \ D.send (F.raw D x)

/-- Finite computations stabilize once all possible predecessors fit. -/
theorem stage_stable (n : ℕ) (x : X) (hn : F.rank x < n) :
    F.stage D n x = F.raw D x := by
  suffices h : ∀ m, F.rank x < m → F.stage D n x = F.stage D m x from h _ (by omega)
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rintro (_|m) hm
    · omega
    simp only [stage]
    ext w
    cases w with
    | nil => simp
    | cons i w =>
      simp only [cons_collect]
      apply and_congr_right
      intro hi
      have lt := F.rise ((F.g i).symm x)
      rw [F.parent_child hi] at lt
      rw [ih _ (by omega) m (by omega)]

theorem raw_eq (x : X) :
    F.raw D x = collect (F.children x)
      (fun i => D.send (F.raw D ((F.g i).symm x))) := by
  change F.stage D (F.rank x+1) x = _
  rw [stage]
  ext w
  cases w with
  | nil => simp
  | cons i w =>
    simp only [cons_collect]
    apply and_congr_right
    intro hi
    have lt := F.rise ((F.g i).symm x)
    rw [F.parent_child hi] at lt
    rw [F.stage_stable D _ _ lt]

theorem invariant (x : X) : D.inv (D.send (F.raw D x)) := by
  induction x using WellFounded.induction (measure F.rank).wf with
  | h x ih =>
    rw [F.raw_eq D x]
    refine D.step _ _ fun i hi => ih _ ?_
    have lt := F.rise ((F.g i).symm x)
    rw [F.parent_child hi] at lt
    exact lt

theorem stage_measurable (n : ℕ) : BorelChoice (F.stage D n) := by
  induction n with
  | zero =>
    intro y
    by_cases h : (∅ : Pool I) = y <;> simp [stage,h]
  | succ n ih =>
    let t := fun x i => (F.a ((F.g i).symm x), F.stage D n ((F.g i).symm x))
    have ht : BorelChoice t := borel_table _ fun i => (F.label.prod ih).pre (F.back i)
    exact ht.comp (fun p =>
      collect (Finset.univ.filter fun i => (p i).1 = i) (fun i => D.send (p i).2))

theorem raw_measurable : BorelChoice (F.raw D) :=
  borel_limit (F.stage_measurable D) fun x =>
    (eventually_gt_atTop (F.rank x)).mono fun n hn => F.stage_stable D n x hn

theorem emitted_measurable : BorelChoice (F.emitted D) :=
  (F.raw_measurable D).comp fun S => S \ D.send S

/-- Route down from the nth ancestor to the starting vertex. -/
def route (y : X) : ℕ → List I
  | 0 => []
  | n+1 => F.a (F.up^[n] y) :: route y n

omit [Fintype I] in
theorem route_length (y : X) (n : ℕ) : (F.route y n).length = n := by
  induction n <;> simp [route, *]

omit [Fintype I] in
theorem route_read (y : X) (n : ℕ) : read F.g (F.up^[n] y) (F.route y n) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',route,read]
    simpa only [up,parent,Equiv.symm_apply_apply] using ih

theorem route_measurable (n : ℕ) : BorelChoice (fun y => F.route y n) := by
  induction n with
  | zero =>
    intro w
    by_cases h : ([] : List I) = w <;> simp [route,h]
  | succ n ih =>
    exact ((F.label.pre (F.up_measurable.iterate n)).prod ih).comp fun p => p.1 :: p.2

def Hit (y : X) (n : ℕ) := F.route y n ∈ F.emitted D (F.up^[n] y)

/-- Every point is emitted before exhausting the uniform bound on a
remaining word. This proof works even for empty cells. -/
theorem hit_exists (y : X) : ∃ n, F.Hit D y n := by
  by_contra! none
  have send (n : ℕ) : F.route y n ∈ D.send (F.raw D (F.up^[n] y)) := by
    induction n with
    | zero =>
      have h : F.route y 0 ∈ F.raw D (F.up^[0] y) := by rw [F.raw_eq]; exact root_collect
      exact by_contra fun hn => none 0 (Finset.mem_sdiff.mpr ⟨h,hn⟩)
    | succ n ih =>
      have h : F.route y (n+1) ∈ F.raw D (F.up^[n+1] y) := by
        rw [F.raw_eq,route,cons_collect,iterate_succ_apply',F.mem_child]
        simpa only [up,parent,Equiv.symm_apply_apply,true_and] using ih
      exact by_contra fun hn => none (n+1) (Finset.mem_sdiff.mpr ⟨h,hn⟩)
  have bad := D.bound _ (F.invariant D _) _ (send D.fuel)
  rw [route_length] at bad
  omega

/-- Reversing a surviving word recovers exactly the route chosen by its
starting point. None of its earlier ancestors emitted the point. -/
theorem path (w : List I) (x : X) (hw : w ∈ F.raw D x) :
    let y := read F.g x w
    F.up^[w.length] y = x ∧ F.route y w.length = w ∧
      ∀ j < w.length, ¬ F.Hit D y j := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | cons i w ih =>
    rw [F.raw_eq,cons_collect] at hw
    obtain ⟨hi,hpass⟩ := hw
    obtain ⟨hup,hroute,hearly⟩ := ih _ (D.sub _ hpass)
    simp only [read,List.length_cons]
    refine ⟨?_,?_,?_⟩
    · rw [iterate_succ_apply',hup,up,F.parent_child hi]
    · rw [route,hup,hroute,F.mem_child.mp hi]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hearly _ h
      · unfold Hit
        rw [hroute,hup]
        exact fun h => (Finset.mem_sdiff.mp h).2 hpass

def time (y : X) : ℕ := Nat.find (F.hit_exists D y)

theorem time_iff (y : X) (n : ℕ) : F.time D y = n ↔ F.Hit D y n := by
  constructor
  · rintro rfl
    exact Nat.find_spec _
  · intro hn
    have h := F.path D _ _ (Finset.mem_sdiff.mp hn).1
    simp only [F.route_read,F.route_length] at h
    apply le_antisymm (Nat.find_min' (F.hit_exists D y) hn)
    exact le_of_not_gt fun hlt => h.2.2 _ hlt (Nat.find_spec _)

theorem time_measurable : BorelChoice (F.time D) := by
  intro n
  let E := fun y => (F.route y n, F.emitted D (F.up^[n] y))
  have hE : BorelChoice E := (F.route_measurable n).prod
    ((F.emitted_measurable D).pre (F.up_measurable.iterate n))
  have eq : {y | F.time D y = n} = {y | decide ((E y).1 ∈ (E y).2) = true} := by
    ext y
    simp only [Set.mem_ofPred_eq,F.time_iff,decide_eq_true_eq]
    rfl
  rw [eq]
  exact hE.comp (fun p => decide (p.1 ∈ p.2)) true

/-- Global disjointness and exhaustiveness, with Borel recovery of the
emitting ancestor and the word naming the input inside its emitted set. -/
def emission : Emission F.g where
  cell := F.emitted D
  top y := F.up^[F.time D y] y
  word y := F.route y (F.time D y)
  cells := F.emitted_measurable D
  tops := measurable_switch (F.time_measurable D) _ (fun n => F.up_measurable.iterate n)
  words := by
    intro w
    have eq : {y | F.route y (F.time D y) = w} =
        ⋃ n, {y | F.time D y = n} ∩ {y | F.route y n = w} := by
      ext y
      simp
    rw [eq]
    exact MeasurableSet.iUnion fun n => (F.time_measurable D n).inter (F.route_measurable n w)
  here y := (F.time_iff D y _).mp rfl
  returns y := F.route_read y _
  unique x w hw := by
    obtain ⟨hu,hr,_⟩ := F.path D w x (Finset.mem_sdiff.mp hw).1
    have ht : F.time D (read F.g x w) = w.length := by
      rw [F.time_iff,Hit,hr,hu]
      exact hw
    rw [ht]
    exact ⟨hu,hr⟩

theorem emitted_order {k : ℕ} (hk : 2 ≤ k) (x : X) :
    ∃ l : List (List I), l.toFinset = F.emitted (alternates I k hk) x ∧ Ordered Child l := by
  let E := alternates I k hk
  change ∃ l : List (List I), l.toFinset = done k (F.raw E x) ∧ Ordered Child l
  rw [F.raw_eq E x]
  exact done_ordered hk (fun i _ => F.invariant E ((F.g i).symm x))

end Forest
end Paper7.Ordering

