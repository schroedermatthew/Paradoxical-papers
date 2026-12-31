import Paper7.BoundaryPlay
import Paper7.BarrierValues

/-! # Paper 7, §§8.3 and 11.2–11.3. Covering any given ball

Attach the exterior strategies one star at a time from the leaves inward.
A vertex with nonnegative divergence and all but one outward scores
nonpositive has a nonnegative score on its remaining edge. At the final
center there is no remaining edge. This proves density of the zero set. -/

noncomputable section
open Paper2.EdgeGame Paper7.Threshold Paper7.Barrier Set Function Filter Topology Classical

namespace Paper7.TreeGame

variable {n : ℕ}
abbrev EdgeField (n : ℕ) := Palette n → X n → ℤ

def div (p : EdgeField n) (x : X n) :=
  (∑ i ∈ (star x).out, p i (turn i x)) - ∑ i ∈ (star x).inc, p i x

def value (p : EdgeField n) (i : Palette n) (b : Bool) (x : X n) :=
  if b then -p i x else p i (turn i x)

theorem value_flip (p : EdgeField n) (i : Palette n) (b : Bool) (x : X n) :
    value p i (!b) (turn i x) = -value p i b x := by
  cases b <;> simp [value,invol i x]

def Star.activeSet (s : Star n) := s.inc ∪ s.out

theorem sum_value (p : EdgeField n) (x : X n) :
    (∑ i ∈ (star x).activeSet, value p i ((star x).role i) x) = div p x := by
  rw [Star.activeSet,Finset.sum_union (star x).sep]
  have a : (∑ i ∈ (star x).inc, value p i ((star x).role i) x) =
      ∑ i ∈ (star x).inc, -p i x := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [value,Star.role,hi]
  have b : (∑ i ∈ (star x).out, value p i ((star x).role i) x) =
      ∑ i ∈ (star x).out, p i (turn i x) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ∉ (star x).inc := fun e => (star x).unique e hi
    simp [value,Star.role,hn]
  rw [a,b,div,Finset.sum_neg_distrib]
  ring

theorem role_other {z : X n} {i : Palette n} (h : (star z).has i) :
    (star (turn i z)).has i ∧ (star (turn i z)).role i = !(star z).role i := by
  have e : (star (turn i z)).has i := active.mp (by
    rw [invol i z]; exact (active.mpr h).symm)
  refine ⟨e,?_⟩
  rcases h with hi|ho
  · have hn : i ∉ (star z).out := (star z).unique hi
    simp [Star.role,← linked,hi,hn]
  · have hn : i ∉ (star z).inc := fun he => (star z).unique he ho
    simp [Star.role,← linked,ho,hn]

def Flat (p : EdgeField n) : ℕ → Palette n → X n → Prop
  | 0, _, _ => True
  | d+1, c, x => div p x = 0 ∧
      ∀ i, i ≠ c → (star x).has i → Flat p d i (turn i x)

theorem Flat.drop {p : EdgeField n} {d : ℕ} {c : Palette n} {x : X n}
    (h : Flat p (d+1) c x) : Flat p d c x := by
  induction d generalizing c x with
  | zero => trivial
  | succ d ih =>
    obtain ⟨e,h⟩ := h
    exact ⟨e,fun i hi ha => ih (h i hi ha)⟩

def Ball (p : EdgeField n) (d : ℕ) (x : X n) :=
  div p x = 0 ∧ ∀ i, (star x).has i → Flat p d i (turn i x)

theorem Ball.step {p : EdgeField n} {d : ℕ} {x : X n}
    (h : Ball p (d+1) x) (c : Palette n) : Ball p d (turn c x) := by
  by_cases e : (star x).has c
  · obtain ⟨a,b⟩ := h.2 c e
    refine ⟨a,fun i hi => ?_⟩
    by_cases hc : i = c
    · rw [hc,invol c _]
      exact Flat.drop (d := d) ⟨h.1,fun j _ hj => (h.2 j hj).drop⟩
    exact b i hc hi
  rw [absent e]
  exact ⟨h.1,fun i hi => (h.2 i hi).drop⟩

theorem Ball.walk {p : EdgeField n} {d : ℕ} {x : X n}
    (h : Ball p d x) (w : List (Palette n)) (le : w.length ≤ d) :
    div p ((w.map generator).prod • x) = 0 := by
  induction w using List.reverseRecOn generalizing x d with
  | nil => simpa using h.1
  | append_singleton w i ih =>
    simp only [List.length_append,List.length_singleton] at le
    cases d with
    | zero => omega
    | succ d =>
      simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
        mul_smul,generator_turn]
      exact ih (h.step i) (by omega)

theorem scores_zero {s : Finset (Palette n)} {f : Palette n → ℤ}
    (hn : ∀ i ∈ s, f i ≤ 0) (h : 0 ≤ ∑ i ∈ s, f i) (i : Palette n) (hi : i ∈ s) :
    f i = 0 := by
  rw [← Finset.add_sum_erase _ _ hi] at h
  have hs : (∑ j ∈ s.erase i, f j) ≤ 0 :=
    Finset.sum_nonpos fun j hj => hn j (Finset.mem_erase.mp hj).2
  have := hn i hi
  omega

variable [NeZero n]

def Neutral (p : EdgeField n) : Prop :=
  let q : Score (Palette n) ℕ := fun c a b => p c (head c a b)
  ∀ c, Lower q c 0 ∧ Upper q c 0

def Good (p : EdgeField n) (d : ℕ) (z : X n) (c : Palette n) (f : Stream → Stream) :=
  Causal f ∧ ∀ v,
    let b := (star z).role c
    let x := atEnd c b (f v) v
    0 ≤ value p c b x ∧ Half d c x z ∧ (value p c b x = 0 → Flat p d c x)

theorem begin_half {p : EdgeField n} (h : Neutral p) (z : X n) (c : Palette n) :
    ∃ f, Good p 0 z c f := by
  cases e : (star z).role c
  · obtain ⟨σ,hσ⟩ := (h c).1
    refine ⟨againstSecond σ,causal_first σ,fun v => ⟨?_,trivial,fun _ => trivial⟩⟩
    simp only [e,value,atEnd,Bool.false_eq_true,ite_false,invol c _]
    exact hσ v
  · obtain ⟨τ,hτ⟩ := (h c).2
    refine ⟨againstFirst τ,causal_second τ,fun v => ⟨?_,trivial,fun _ => trivial⟩⟩
    simp only [e,value,atEnd,ite_true,neg_nonneg]
    exact hτ v

theorem child_scores {p : EdgeField n} {d : ℕ} {x z : X n} {u : Play (Palette n → ℕ)}
    (f : Palette n → Stream → Stream)
    (hf : ∀ i, (star z).has i → Good p d (turn i z) i (f i))
    (meet : ∀ i, (star z).has i →
      atEnd i ((star z).role i) (center (star z).view u i) (branch u i) = x)
    (i : Palette n) (ha : (star z).has i)
    (hu : branch u i = f i (center (star z).view u i)) :
    value p i ((star z).role i) x ≤ 0 ∧ Half d i (turn i x) (turn i z) ∧
    (value p i ((star z).role i) x = 0 → Flat p d i (turn i x)) := by
  have a := (hf i ha).2 (center (star z).view u i)
  dsimp only at a
  rw [(role_other ha).2,← hu,atEnd_flip,meet i ha,value_flip,neg_nonneg,neg_eq_zero] at a
  exact a

theorem children {p : EdgeField n} {d : ℕ}
    (ih : ∀ z : X n, ∀ c, (star z).has c → ∃ f, Good p d z c f) (z : X n) :
    ∃ f : Palette n → Stream → Stream, (∀ i, Causal (f i)) ∧
      ∀ i, (star z).has i → Good p d (turn i z) i (f i) := by
  have h (i : Palette n) : ∃ f, Causal f ∧ ((star z).has i → Good p d (turn i z) i f) := by
    by_cases hi : (star z).has i
    · obtain ⟨f,hf⟩ := ih (turn i z) i (role_other hi).1
      exact ⟨f,hf.1,fun _ => hf⟩
    · exact ⟨id,fun _ _ _ e => e _ le_rfl,fun ha => (hi ha).elim⟩
  choose f hf hg using h
  exact ⟨f,hf,hg⟩

/-- Keep d layers of the desired half while enforcing a nonnegative
outward score on its boundary. No condition on the opposing stream. -/
theorem prescribe {p : EdgeField n} (h : Neutral p) (hd : ∀ x, 0 ≤ div p x)
    (d : ℕ) (z : X n) (c : Palette n) (hc : (star z).has c) : ∃ f, Good p d z c f := by
  induction d generalizing z c with
  | zero => exact begin_half h z c
  | succ d ih =>
    obtain ⟨f,hcf,hf⟩ := children ih z
    obtain ⟨g,hg,hg'⟩ := plug (star z).view c f hcf
    refine ⟨g,hg,fun v => ?_⟩
    obtain ⟨u,hu,he,ho⟩ := hg' v
    obtain ⟨x,hx,ha⟩ := (star z).match_all u
    dsimp only
    rw [he,← hu,ha c hc]
    have rest i hne hi := child_scores f hf ha i hi (ho i hne)
    have sum := hd x
    rw [← sum_value,hx] at sum
    have hm : c ∈ (star z).activeSet := Finset.mem_union.mpr hc
    rw [← Finset.add_sum_erase _ _ hm] at sum
    have sub : (∑ i ∈ (star z).activeSet.erase c, value p i ((star z).role i) x) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
      exact (rest i hne (Finset.mem_union.mp his)).1
    refine ⟨by omega,⟨hx,fun i hne hi => (rest i hne (hx ▸ hi)).2.1⟩,fun heq => ?_⟩
    constructor
    · rw [← sum_value,hx,← Finset.add_sum_erase _ _ hm]
      omega
    · intro i hne hi
      rw [hx] at hi
      apply (rest i hne hi).2.2
      apply scores_zero (s := (star z).activeSet.erase c)
        (f := fun j => value p j ((star z).role j) x) _ (by omega)
        i (Finset.mem_erase.mpr ⟨hne,Finset.mem_union.mpr hi⟩)
      intro j hj
      obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      exact (rest j ne (Finset.mem_union.mp hj)).1

theorem realize_ball {p : EdgeField n} (h : Neutral p) (hd : ∀ x, 0 ≤ div p x)
    (z : X n) (d : ℕ) : ∃ x, Ball p d x ∧
      ∀ w : List (Palette n), w.length < d → x.val w = z.val w := by
  obtain ⟨f,hcf,hf⟩ := children (prescribe h hd d) z
  obtain ⟨u,hu⟩ := combine (star z).view f hcf
  obtain ⟨x,hx,ha⟩ := (star z).match_all u
  have all i hi := child_scores f hf ha i hi (hu i)
  have hn (i) (hi : i ∈ (star z).activeSet) := (all i (Finset.mem_union.mp hi)).1
  have hs := hd x
  rw [← sum_value,hx] at hs
  refine ⟨x,⟨le_antisymm ?_ (hd x),?_⟩,?_⟩
  · rw [← sum_value,hx]
    exact Finset.sum_nonpos hn
  · intro i hi
    rw [hx] at hi
    exact (all i hi).2.2 (scores_zero hn hs i (Finset.mem_union.mpr hi))
  · obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (star z).out.card by rw [Star.sizeOut]; omega)
    have a : Half (d+1) c x z := ⟨hx,fun i _ hi => (all i (hx ▸ hi)).2.1⟩
    have near : Near d c x z := ⟨a.drop,(all c (.inr hc)).2.1⟩
    exact near.observation

/-- §§11.3 and 13.1. The entire ball of any fixed radius is covered. -/
theorem dense_ball {p : EdgeField n} (h : Neutral p) (hd : ∀ x, 0 ≤ div p x) (r : ℕ) :
    Dense {x | Ball p r x} := by
  intro z
  choose f hf he using fun d => realize_ball h hd z (d+r)
  have ht : Tendsto f atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop w.length] with d h
    exact (he d w (by omega)).symm
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro d
  suffices ∀ k x, Ball p (k+r) x → Ball p r x from this d _ (hf d)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add]
    exact fun y a => ih y ⟨a.1,fun i hi => (a.2 i hi).drop⟩

theorem dense_zero {p : EdgeField n} (h : Neutral p) (hd : ∀ x, 0 ≤ div p x) :
    Dense {x | div p x = 0} := by
  apply (dense_ball h hd 0).mono
  intro x hx
  exact hx.1

end Paper7.TreeGame
