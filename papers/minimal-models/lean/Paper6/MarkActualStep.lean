import Paper6.MarkActual

/-! # The finite marking step with its entire history (§6) -/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  [TopologicalSpace B] [TopologicalSpace W] {S : Finset Γ}
  {D : Proper S} {R : Readings Γ B W}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m : ℕ}

namespace MarkSetup
variable {P : MarkSetup D R} {w z : ℕ → W} {t : ℕ → Test Γ B}

/-- Given the history and a completion of the pattern data, obtain a point
over every base point. The fresh choice of marks works simultaneously on B. -/
theorem History.points [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
    [ContinuousConstSMul Γ B] (H : P.History J E w t n)
    (hf : Paper1.IsFreeAction Γ B) (complete : P.Completes)
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    (b : B) : ∃ y ∈ P.stage J E w n, R.base y = b := by
  obtain ⟨M,valid,_,_,empty⟩ := marks17 hf H.data.geo H.data.lists H.data.clopen
  obtain ⟨adm,hn,hs,hc⟩ := valid b
  obtain ⟨y,hb,hm,pat⟩ := complete J E w t n H b (M b) adm hn hs hc (empty b)
  refine ⟨y,?_,hb⟩
  change (∀ i < n, ∀ g ∈ R.mark y i, g ∈ sites Γ E (R.base y) i ∧
    g⁻¹ • y ∈ P.pattern J E w i) ∧ Nested J (R.mark y) n ∧ Separated D J (R.mark y) n ∧
      Covers D J (R.mark y) (sites Γ E (R.base y)) n
  rw [hb,hm]
  refine ⟨?_,hn,hs,hc⟩
  intro i hi g hg
  refine ⟨adm i hi hg,?_,pat i hi g hg⟩
  change R.base (g⁻¹ • y) ∈ E i
  rw [eb,hb]
  exact adm i hi hg

/-- Install the next witness, keeping the earlier choices exactly as they
were, including the actual tests chosen by the earlier stages. -/
theorem History.extend [ContinuousConstSMul Γ B] (H : P.History J E w t n)
    (ne : (P.stage J E w n).Nonempty) :
    ∃ (K : ℕ → Shape Γ) (F : ℕ → Set B) (z : ℕ → W),
      (∀ j < n, K j = J j) ∧ (∀ j < n, F j = E j) ∧ (∀ j < n, z j = w j) ∧
        P.History K F z t (n+1) := by
  obtain ⟨K,F,x,hx,e,f,data,wit,bound,target,base,sub,good,inc⟩ :=
    mark_step (R := R) H.data P.G P.hd P.he P.hη P.hh P.C P.cc P.cm P.agree ne
      (fun _ hy => ⟨fun i hi _ hg => (hy.1 i hi _ hg).1,hy.2⟩)
      P.target (P.lower n) (t n)
  let z := Function.update w n x
  have a : ∀ j < n, z j = w j := fun _ hj => Function.update_of_ne hj.ne _ _
  have b : z n = x := Function.update_self _ _ _
  have u := P.stage_eq e f a
  refine ⟨K,F,z,e,f,a,data,?_⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact (H.entry i h).congr e f a h
  constructor
  · rw [u,b]; exact hx
  · rw [u,b]; exact wit
  · exact bound
  · rw [u,b]; exact target
  · rw [b]; exact base
  · rw [u,b]; exact sub
  · rw [b]; exact good
  · exact inc

theorem history_zero (P : MarkSetup D R) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (w : ℕ → W) (t : ℕ → Test Γ B) : P.History J E w t 0 :=
  ⟨mark_zero _ _ _ _,fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- Optional simultaneous requirements, such as the maps of §9.
They concern only the installed prefix. After seeing the new pattern
one may increase the last radius before certifying the next prefix. -/
structure Extra (P : MarkSetup D R) (t : ℕ → Test Γ B)
    (Q : (ℕ → Shape Γ) → (ℕ → Set B) → (ℕ → W) → ℕ → Prop) : Prop where
  zero : ∀ J E w, Q J E w 0
  transfer : ∀ {J E w K F z n}, (∀ j < n, K j = J j) → (∀ j < n, F j = E j) →
    (∀ j < n, z j = w j) → Q J E w n → Q K F z n
  step : ∀ J E w n, P.History J E w t (n+1) → Q J E w n →
    ∃ K, (∀ j < n, K j = J j) ∧ P.History K E w t (n+1) ∧ Q K E w (n+1)

private structure Prefix (P : MarkSetup D R) (t : ℕ → Test Γ B)
    (Q : (ℕ → Shape Γ) → (ℕ → Set B) → (ℕ → W) → ℕ → Prop) (n : ℕ) where
  shape : ℕ → Shape Γ
  test : ℕ → Set B
  source : ℕ → W
  hist : P.History shape test source t n
  extra : Q shape test source n

private theorem stabilize {X : Type} (v : ℕ → ℕ → X)
    (keep : ∀ n j, j < n → v (n+1) j = v n j) (n j : ℕ) (hj : j < n) :
    v (j+1) j = v n j := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact ih.trans (keep n j h).symm

variable [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  [ContinuousConstSMul Γ B] [Nonempty B] [Nonempty W]

/-- §6.3. Starting at the empty prefix, choose one compatible family of
shapes, clopen sets, witnesses and patterns. There is no requirement of
compatibility between choices of marks at different stages. -/
theorem histories_extra (P : MarkSetup D R) (t : ℕ → Test Γ B)
    (hf : Paper1.IsFreeAction Γ B) (complete : P.Completes)
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    {Q : (ℕ → Shape Γ) → (ℕ → Set B) → (ℕ → W) → ℕ → Prop} (q : P.Extra t Q) :
    ∃ J E w, (∀ n, P.History J E w t n) ∧ ∀ n, Q J E w n := by
  let J₀ : ℕ → Shape Γ := fun _ => ⟨∅,∅,0,0,0,0,0,0,0⟩
  let E₀ : ℕ → Set B := fun _ => ∅
  let w₀ : ℕ → W := fun _ => Classical.arbitrary W
  let start : Prefix P t Q 0 := ⟨J₀,E₀,w₀,P.history_zero _ _ _ _,q.zero _ _ _⟩
  have extend (n : ℕ) (p : Prefix P t Q n) :
      ∃ r : Prefix P t Q (n+1), (∀ j < n, r.shape j = p.shape j) ∧
        (∀ j < n, r.test j = p.test j) ∧ (∀ j < n, r.source j = p.source j) := by
    obtain ⟨y,hy,_⟩ := p.hist.points hf complete eb (Classical.arbitrary B)
    obtain ⟨K,F,z,e,f,a,h⟩ := p.hist.extend ⟨y,hy⟩
    obtain ⟨L,u,h',hq⟩ := q.step K F z n h (q.transfer e f a p.extra)
    exact ⟨⟨L,F,z,h',hq⟩,fun j hj => (u j hj).trans (e j hj),f,a⟩
  let s : (n : ℕ) → Prefix P t Q n :=
    Nat.rec start (fun n p => (extend n p).choose)
  have keep (n : ℕ) :
      (∀ j < n, (s (n+1)).shape j = (s n).shape j) ∧
      (∀ j < n, (s (n+1)).test j = (s n).test j) ∧
      (∀ j < n, (s (n+1)).source j = (s n).source j) :=
    (extend n (s n)).choose_spec
  let J := fun j => (s (j+1)).shape j
  let E := fun j => (s (j+1)).test j
  let w := fun j => (s (j+1)).source j
  have e (n j : ℕ) (h : j < n) : J j = (s n).shape j :=
    stabilize (fun i => (s i).shape) (fun i => (keep i).1) n j h
  have f (n j : ℕ) (h : j < n) : E j = (s n).test j :=
    stabilize (fun i => (s i).test) (fun i => (keep i).2.1) n j h
  have a (n j : ℕ) (h : j < n) : w j = (s n).source j :=
    stabilize (fun i => (s i).source) (fun i => (keep i).2.2) n j h
  exact ⟨J,E,w,fun n => (s n).hist.transfer le_rfl (e n) (f n) (a n),
    fun n => q.transfer (e n) (f n) (a n) (s n).extra⟩

/-- The marking recursion without additional constraints on the radii. -/
theorem histories (P : MarkSetup D R) (t : ℕ → Test Γ B)
    (hf : Paper1.IsFreeAction Γ B) (complete : P.Completes)
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y) :
    ∃ J E w, ∀ n, P.History J E w t n := by
  have q : P.Extra t (fun _ _ _ _ => True) := by
    constructor
    · exact fun _ _ _ => trivial
    · intros; trivial
    · exact fun J _ _ _ h _ => ⟨J,fun _ _ => rfl,h,trivial⟩
  obtain ⟨J,E,w,H,_⟩ := P.histories_extra t hf complete eb q
  exact ⟨J,E,w,H⟩

end MarkSetup
end Paper6
