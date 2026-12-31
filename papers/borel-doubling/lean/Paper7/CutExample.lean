import Paper7.CutExampleWord
import Paper7.CutoffColors

/-! # Paper 7, §13.1. A negative exceptional color

The self-map is one generator, with a single tag. We evaluate the exact
game of its Borel packing at every integer cutoff and every color. The
calculation is independent of both plays and of the representative chosen
by the general routing construction.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Function Set
open Paper7.Arrays.Example (Γ step_mul_self)
namespace Paper7.TreeGame.CutExample
variable {n : ℕ}

/-- At a head, the backwards traveler is kept and the forward traveler
from the tail is discarded. The tail has one more level of allowance. -/
theorem crossings (i : Palette n) (x : X n) (hi : i ∈ (star x).inc) :
    turn i x ≠ x ∧ i ∈ (star (turn i x)).out ∧
    starts [i] (fun _ => 1) (-1) x = 1 ∧
    starts [i] (fun _ => 1) 0 (turn i x) = 0 := by
  have ho := (linked' x i).mp hi
  have hn : i ∉ (star (turn i x)).inc := fun h => (star _).unique h ho
  exact ⟨active.mpr (.inl hi),ho,by simp [starts,height,delta,hi],
    by simp [starts,height,delta,ho,hn]⟩

def answer (i : Palette n) (t : ℤ) (c : Palette n) : ℤ :=
  if i = c ∧ t = -1 then -1 else 0

theorem singleton (i c : Palette n) (t : ℤ) (x : X n) :
    flow [i] (fun _ => 1) t c x = answer i t c := by
  simp only [flow,edge,starts,height,comp_apply,Pi.add_apply,Pi.zero_apply,answer]
  by_cases h : i = c
  · simp only [h,ite_true,true_and]
    split_ifs <;> omega
  · simp [h]

def code (i : Palette n) : Code (Γ n) (X n) 1 1 := fun _ => (generator i,0)

theorem code_finite (i : Palette n) : (range (code i)).Finite :=
  (finite_singleton (generator i,(0 : Fin 1))).subset (by rintro _ ⟨p,rfl⟩; rfl)

theorem code_borel (i : Palette n) : ∀ t, MeasurableSet {p | code i p = t} := by
  intro t
  by_cases h : (generator i,(0 : Fin 1)) = t <;> simp [code,h]

theorem actual (i : Palette n) (p : X n × Fin 1) :
    dispatch (code i) p = (turn i p.1,p.2) :=
  Prod.ext (generator_turn i _) (Subsingleton.elim _ _)

theorem involutive (i : Palette n) : Involutive (dispatch (code i)) := by
  intro p
  rw [actual,actual]
  exact Prod.ext (invol i p.1) rfl

scoped instance finiteLabels (i : Palette n) : Fintype (range (code i)) :=
  (code_finite i).fintype

def packing (i : Palette n) := Label.routes (code i) (code_borel i)

private theorem label (i : Palette n) (a : Label.Index (code i)) :
    a.2.val = (generator i,0) := by
  obtain ⟨p,hp⟩ := a.2.property
  exact hp.symm

private theorem word_eq (i : Palette n) (a : Label.Index (code i)) :
    (packing i).word a = path (generator i) :=
  congrArg (fun p : Γ n × Fin 1 => path p.1) (label i a)

private theorem src_one (i : Palette n) (a : Label.Index (code i)) :
    (packing i).src a = fun _ => 1 :=
  funext fun x => ite_eq_left (show Label.enabled (code i) a x from (label i a).symm)

variable [NeZero n]

private theorem collapse (i : Palette n) (g : Label.Index (code i) → ℤ)
    (v : ℤ) (h : ∀ a, g a = v) : ∑ a, g a = v := by
  let a : Label.Index (code i) := (0,⟨_,mem_range_self (f := code i) (Classical.arbitrary (X n),0)⟩)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_,h]
  intro b _ hn
  exact (hn (Prod.ext (Subsingleton.elim _ _) (Subtype.ext ((label i b).trans (label i a).symm)))).elim

theorem score (i : Palette n) (t : ℤ) (c : Palette n) (a b : Stream) :
    (packing i).game t c a b = answer i t c := by
  unfold Routes.game Routes.net
  apply collapse
  intro u
  rw [word_eq,src_one]
  have hi : c ∈ (star (head c a b)).inc := of_decide_eq_true (atEnd_color c true b a).2
  have hw : ((path (generator i)).map generator).prod = ([i].map generator).prod := by
    rw [path,(as_word (generator i)⁻¹).choose_spec,List.map_singleton,List.prod_singleton]
    exact inv_eq_of_mul_eq_one_left (step_mul_self n i.succ)
  rw [flow_eq _ _ hw _ _ hi,singleton]

theorem exact_value (i : Palette n) (t : ℤ) (c : Palette n) (z : ℤ) :
    Lower ((packing i).game t) c z ∧ Upper ((packing i).game t) c z ↔ z = answer i t c := by
  constructor
  · rintro ⟨lo,hi⟩
    obtain ⟨a,b,h⟩ := attained lo hi
    exact h.symm.trans (score i t c a b)
  · rintro rfl
    exact ⟨⟨fun _ _ => 0,fun _ => (score _ _ _ _ _).symm.le⟩,
      ⟨fun _ _ => 0,fun _ => (score _ _ _ _ _).le⟩⟩

theorem sigma_one :
    let i : Palette n := 1
    Involutive (turn i) ∧ Continuous (turn i) ∧ Bijective (dispatch (code i)) ∧
    (∀ a b, (packing i).game (-1) i a b = -1) ∧
    Lower ((packing i).game (-1)) i (-1) ∧ Upper ((packing i).game (-1)) i (-1) := by
  intro i
  have he : (-1 : ℤ) = answer i (-1) i := by simp [answer]
  exact ⟨invol i,continuous_turn i,(involutive i).bijective,
    fun a b => (score i (-1) i a b).trans he.symm,(exact_value _ _ _ _).mpr he⟩

theorem classification (hn : 2 ≤ n) (i : Palette n) :
    (∀ t, median (answer i t) = 0) ∧
    ∀ t, Signs (answer i t) (answer i (t-1)) (budget (packing i).R t) := by
  have ha : ∀ x, (packing i).arrivals x ≤ 1 := by
    simpa only [packing,Nat.cast_one] using Label.arrivals (code i) (code_borel i) (involutive i).injective
  have hd : ∀ x, (packing i).departures x = 1 := by
    simpa only [packing,Nat.cast_one] using Label.departures (code i) (code_borel i)
  obtain ⟨b,hb,h⟩ := (packing i).cutoff_colors hn ha hd
  have he : b = answer i := funext fun t => funext fun c => (exact_value _ _ _ _).mp (hb t c)
  rwa [he] at h

end Paper7.TreeGame.CutExample
