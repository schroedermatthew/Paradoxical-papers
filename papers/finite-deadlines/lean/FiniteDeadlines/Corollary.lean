import FiniteDeadlines.Lists
import FiniteDeadlines.Waiting

/-! # §4.4. Corollary 7, including construction of the one waiting function -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]


variable [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X]

theorem Tower.clip_eq {F : ℕ → Setoid X} (h : Tower G F) : h.clipped.1.limit = h.limit := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨i,rfl|⟨j,_,_,e⟩⟩
    · exact h.limit.refl _
    exact ⟨j,e⟩
  · rintro ⟨j,e⟩
    exact ⟨max j (cell (F j) x).ncard, Or.inr
      ⟨j,le_max_left _ _,Nat.le_succ_of_le (le_max_right _ _),e⟩⟩

def Bound (G : Type*) [Group G] [MulAction G X] (f : ℕ → X → ℕ) :=
  ∃ b : ℕ → X → ℕ, (∀ n, Measurable (b n)) ∧ Agrees G b ∧
    ∀ x, ∀ᶠ n in atTop, f n x ≤ b n x

/-- An enumeration fixes the order of the search. Stages start at zero,
so zero is the default, corresponding to the first printed stage. -/
theorem corollary7 (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ)
    {F : ℕ → ℕ → Setoid X} (h : ∀ j, Tower G (F j))
    (low : ∀ x, ∃ j, 0 < liminf (fun n => (μ n).M (h j).limit x) atTop)
    (e : ℕ → ℕ × ℚ) (onto : Function.Surjective e) :
    let L (i : ℕ) := (h (e i).1).limit
    let β (i : ℕ) := ((e i).2 : ℝ)
    let ok (x : X) (i : ℕ) := 0 < β i ∧ β i < liminf (fun n => (μ n).M (L i) x) atTop
    ∃ (a : X → ℕ) (f : ℕ → X → ℕ), Measurable a ∧
      (∀ ⦃x y⦄, orbitRel G X x y → a x = a y) ∧
      (∀ x, ok x (a x) ∧ ∀ i < a x, ¬ ok x i) ∧
      (∀ n, Measurable (f n)) ∧ (∀ n x,
        (β (a x) ≤ (μ n).M (L (a x)) x → ∀ i, f n x ≤ i ↔
          β (a x) ≤ (μ n).M ((h (e (a x)).1).clip i) x) ∧
        ((μ n).M (L (a x)) x < β (a x) → f n x = 0)) ∧
      (Hyperfinite G X ↔ Bound G f) := by
  intro L β ok
  have ex (x) : ∃ i, ok x i := by
    obtain ⟨j,hj⟩ := low x
    obtain ⟨q,pq,hq⟩ := exists_rat_btwn hj
    obtain ⟨i,hi⟩ := onto (j,q)
    exact ⟨i,by unfold ok L β; rw [hi]; exact ⟨pq,hq⟩⟩
  have borel (i) : MeasurableSet {x | ok x i} := by
    have graph : Measurable fun z : X × X => L i z.1 z.2 :=
      Measurable.exists (h (e i).1).test
    have ml := Measurable.liminf (fun n => ((μ n).measurable_scores _ graph).1)
    simp only [ok,lt_iff_not_ge]
    exact (measurable_const.and ((ml.le' measurable_const).not)).setOf
  let a x := Nat.find (ex x)
  have ma : Measurable a := measurable_find ex borel
  have fixed ⦃x y⦄ (o : orbitRel G X x y) : a x = a y := by
    have iff (i) : ok x i ↔ ok y i := by
      change 0 < β i ∧ β i < entry false μ (fun _ => L i) x ↔
        0 < β i ∧ β i < entry false μ (fun _ => L i) y
      rw [entry_invariant r _ o]
    exact le_antisymm (Nat.find_min' (ex x) ((iff _).mpr (Nat.find_spec (ex y))))
      (Nat.find_min' (ex y) ((iff _).mp (Nat.find_spec (ex x))))
  let P j := (h (e j).1).clip
  have adm (j i) : Admissible G (P j i) := by
    obtain ⟨c,size⟩ := (h (e j).1).clipped
    exact ⟨c.test i,fun _ _ eq => c.inside eq,i+1,fun x =>
      Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨c.finite i x,size i x⟩⟩
  choose w mw spec using fun j n => waiting_time (h (e j).1).clipped.1 (μ n) (β j)
  let f (n : ℕ) (x : X) := w (a x) n x
  have mf (n) : Measurable (f n) := vary ma (f := fun i => w i n) (fun i => mw i n)
  simp_rw [Tower.clip_eq] at spec
  refine ⟨a,f,ma,fixed,fun x => ⟨Nat.find_spec (ex x),fun _ lt => Nat.find_min (ex x) lt⟩,
    mf,fun n x => spec (a x) n x,?_,?_⟩
  · intro hf
    obtain ⟨b,mb,ge,ag⟩ := corollary7_forward hf f mf
    exact ⟨b,mb,ag,fun x => Eventually.of_forall fun n => ge n x⟩
  · rintro ⟨b,mb,ag,dom⟩
    obtain ⟨t,mt,_,at',gt⟩ := increasing_deadlines mb ag
    apply chosen_sequence B r P adm (fun _ => t) (fun _ => mt) (fun _ => at') a ma fixed
    intro x
    obtain ⟨pos,high⟩ := (show ok x (a x) from Nat.find_spec (ex x))
    have up : ∀ᶠ n in atTop, (μ n).M (P (a x) (t n x)) x ≤ 1 :=
      Eventually.of_forall fun n => (score_range false _ _ _).2.2
    apply pos.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ up) _)
    have tail := entry_tail (q := false) (μ := μ) (P := fun _ => L (a x)) (x := x) high
    filter_upwards [dom x,tail] with n le hn
    exact ((spec (a x) n x).1 hn.le _).mp (le.trans (gt n x))

end FiniteDeadlines
