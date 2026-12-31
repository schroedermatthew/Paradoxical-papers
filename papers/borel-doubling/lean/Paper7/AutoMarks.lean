import Paper7.AutoGreedy

/-!
# Paper 7, §9.1. Marks and the three-coloring

A mark is a strict rise followed by a strict fall. Use color 2 at a mark
and, before it, alternate 1 and 0. Every forward path meets a mark because
a strict rise with no subsequent mark would force perpetual strict rises.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {I X Y : Type}

def follow (g : I → X ≃ X) (a : X → I) (b : X → Y) (x : X) : Y := b (parent g a x)

theorem follow_limit (g : I → X ≃ X) {a : X → I} {b : X → Y}
    {u : ℕ → X → I} {v : ℕ → X → Y}
    (ha : ∀ x, ∀ᶠ n in atTop, u n x = a x) (hb : ∀ x, ∀ᶠ n in atTop, v n x = b x)
    (x : X) : ∀ᶠ n in atTop, follow g (u n) (v n) x = follow g a b x := by
  filter_upwards [ha x, hb (parent g a x)] with n hn he
  unfold follow parent
  rw [hn]
  exact he

theorem follow_borel [Fintype I] [MeasurableSpace X] [Countable Y]
    (g : I → X ≃ X) (hg : ∀ i, Measurable (g i)) {a : X → I} {b : X → Y}
    (ha : BorelChoice a) (hb : BorelChoice b) : BorelChoice (follow g a b) :=
  (ha.prod (borel_table (fun x i => b (g i x)) (fun i => hb.pre (hg i)))).comp
    fun p => p.2 p.1

theorem follow_local [Fintype I] [TopologicalSpace X] (g : I → X ≃ X)
    (hg : ∀ i, Continuous (g i)) {a : X → I} {b : X → Y}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b) : IsLocallyConstant (follow g a b) :=
  (ha.prodMk (local_table (fun x i => b (g i x)) (fun i => hb.comp_continuous (hg i)))).comp
    fun p => p.2 p.1

def triple (g : I → X ≃ X) (a : X → I) (b : X → ℕ) (x : X) : ℕ × ℕ × ℕ :=
  (b x, follow g a b x, follow g a (follow g a b) x)

def marked (p : ℕ × ℕ × ℕ) : Prop := p.1 < p.2.1 ∧ p.2.2 < p.2.1

def shade (p : (ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  if marked p.1 then 2 else if p.2 = 0 then 1 else 0

def tint (g : I → X ≃ X) (a : X → I) (b : X → ℕ) : ℕ → X → ℕ
  | 0, _ => 0
  | k+1, x => shade (triple g a b x,follow g a (tint g a b k) x)

theorem triple_limit (g : I → X ≃ X) {a : X → I} {b : X → ℕ}
    {u : ℕ → X → I} {v : ℕ → X → ℕ}
    (ha : ∀ x, ∀ᶠ n in atTop, u n x = a x) (hb : ∀ x, ∀ᶠ n in atTop, v n x = b x)
    (x : X) : ∀ᶠ n in atTop, triple g (u n) (v n) x = triple g a b x := by
  have h := follow_limit g ha hb
  filter_upwards [hb x,h x,follow_limit g ha h x] with n h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem tint_borel [Fintype I] [MeasurableSpace X] (g : I → X ≃ X)
    (hg : ∀ i, Measurable (g i)) {a : X → I} {b : X → ℕ} (ha : BorelChoice a)
    (hb : BorelChoice b) (k : ℕ) : BorelChoice (tint g a b k) := by
  have h := follow_borel g hg ha hb
  have ht : BorelChoice (triple g a b) := hb.prod (h.prod (follow_borel g hg ha h))
  induction k with
  | zero =>
    intro y
    by_cases hy : 0 = y <;> simp [tint, hy]
  | succ k ih => exact (ht.prod (follow_borel g hg ha ih)).comp shade

theorem tint_local [Fintype I] [TopologicalSpace X] (g : I → X ≃ X)
    (hg : ∀ i, Continuous (g i)) {a : X → I} {b : X → ℕ} (ha : IsLocallyConstant a)
    (hb : IsLocallyConstant b) (k : ℕ) : IsLocallyConstant (tint g a b k) := by
  have h := follow_local g hg ha hb
  have ht : IsLocallyConstant (triple g a b) := hb.prodMk (h.prodMk (follow_local g hg ha h))
  induction k with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Eventually.of_forall fun _ => rfl
  | succ k ih => exact (ht.prodMk (follow_local g hg ha ih)).comp shade

variable [Fintype I] [LinearOrder I]

namespace Ranked

variable (D : Ranked I X)

/-- Infinitely long monotone runs are impossible. -/
theorem mark_exists (x : X) : ∃ n : ℕ, marked (triple D.g D.a D.greedy (D.f^[n] x)) := by
  let b := fun n : ℕ => D.greedy (D.f^[n] x)
  have hb (n) : b n ≤ Fintype.card I := D.greedy_le _
  have hne (n) : b n ≠ b (n+1) := by
    unfold b
    rw [Function.iterate_succ_apply']
    exact D.greedy_ne _
  by_contra none
  have rise (n) (h : b n < b (n+1)) : b (n+1) < b (n+2) := by
    rcases lt_or_gt_of_ne (hne (n+1)) with hh | hh
    · exact hh
    exfalso
    apply none
    refine ⟨n,?_⟩
    unfold b at h hh
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hh
    exact ⟨h,hh⟩
  have down (n) : b (n+1) < b n := by
    rcases lt_or_gt_of_ne (hne n) with h | h
    · have growing (k : ℕ) : k ≤ b (n+k) ∧ b (n+k) < b (n+k+1) := by
        induction k with
        | zero => exact ⟨Nat.zero_le _,h⟩
        | succ k ih => exact ⟨lt_of_le_of_lt ih.1 ih.2,rise _ ih.2⟩
      have h' := (growing (Fintype.card I + 1)).1
      exact (Nat.not_succ_le_self _ (h'.trans (hb _))).elim
    · exact h
  have decreasing (n) : b n + n ≤ b 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := down n
      omega
  have := decreasing (b 0 + 1)
  omega

/-- Distance to the first mark on the upward path. -/
def gap (x : X) : ℕ := Nat.find (D.mark_exists x)

theorem gap_mark (x : X) : marked (triple D.g D.a D.greedy (D.f^[D.gap x] x)) :=
  Nat.find_spec (D.mark_exists x)

theorem gap_lt (x : X) (h : ¬ marked (triple D.g D.a D.greedy x)) :
    D.gap (D.f x) < D.gap x := by
  have h' := D.gap_mark x
  cases e : D.gap x with
  | zero => rw [e] at h'; exact (h h').elim
  | succ k =>
    rw [e, Function.iterate_succ_apply] at h'
    exact Nat.lt_succ_of_le (Nat.find_min' (D.mark_exists (D.f x)) h')

theorem gap_eq (x : X) (h : ¬ marked (triple D.g D.a D.greedy x)) :
    D.gap x = D.gap (D.f x) + 1 := by
  have he := D.gap_lt x h
  have h' := D.gap_mark (D.f x)
  rw [← Function.iterate_succ_apply] at h'
  have hle : D.gap x ≤ D.gap (D.f x) + 1 := Nat.find_min' (D.mark_exists x) h'
  omega

def color (x : X) := tint D.g D.a D.greedy (D.gap x+1) x

theorem tint_agrees (u : ℕ → X → I) (v : ℕ → X → ℕ)
    (ha : ∀ x, ∀ᶠ n in atTop, u n x = D.a x)
    (hb : ∀ x, ∀ᶠ n in atTop, v n x = D.greedy x) (x : X) :
    ∀ᶠ n in atTop, ∀ k, D.gap x < k → tint D.g (u n) (v n) k x = D.color x := by
  induction x using WellFounded.induction (measure D.gap).wf with
  | h x ih =>
    by_cases h : marked (triple D.g D.a D.greedy x)
    · filter_upwards [triple_limit D.g ha hb x] with n hn
      rintro (_|k) hk
      · omega
      simp only [color, tint, shade, hn, ite_eq_left h]
    · have he := D.gap_lt x h
      filter_upwards [ha x,triple_limit D.g ha hb x,ih _ he] with n hn ht hi
      rintro (_|k) hk
      · omega
      rw [color,tint,tint,ht]
      have h1 : follow D.g (u n) (tint D.g (u n) (v n) k) x = D.color (D.f x) := by
        unfold follow parent
        rw [hn]
        exact hi k (by omega)
      rw [h1]
      rw [D.gap_eq x h]
      rfl

theorem color_formula (x : X) : D.color x =
    if marked (triple D.g D.a D.greedy x) then 2 else if D.color (D.f x) = 0 then 1 else 0 := by
  rw [color,tint,shade]
  by_cases h : marked (triple D.g D.a D.greedy x)
  · simp [h]
  · rw [D.gap_eq x h]
    rfl

theorem color_le (x : X) : D.color x ≤ 2 := by
  rw [D.color_formula]
  split_ifs <;> decide

theorem color_ne (x : X) : D.color x ≠ D.color (D.f x) := by
  rw [D.color_formula x]
  split
  · rename_i h
    have he : ¬ marked (triple D.g D.a D.greedy (D.f x)) := fun h' => lt_asymm h.2 h'.1
    rw [D.color_formula (D.f x), ite_eq_right he]
    split <;> decide
  · split <;> omega

def tree : Tree I X where
  g := D.g
  a := D.a
  r := D.r
  hr := D.hr
  c := D.color
  hc := D.color_le
  ne := D.color_ne

def trial (u : ℕ → X → I) (n : ℕ) := tint D.g (u n) (paint D.g (u n) n) n

theorem trial_limit (u : ℕ → X → I) (ha : ∀ x, ∀ᶠ n in atTop, u n x = D.a x)
    (x : X) : ∀ᶠ n in atTop, D.trial u n x = D.color x := by
  filter_upwards [D.tint_agrees u _ ha (D.paint_limit u ha) x,
    eventually_gt_atTop (D.gap x)] with n h h'
  exact h n h'

theorem color_borel [MeasurableSpace X] (hg : ∀ i, Measurable (D.g i))
    (hg' : ∀ i, Measurable (D.g i).symm) (ha : BorelChoice D.a) : BorelChoice D.color := by
  refine borel_limit ?_ (D.trial_limit (fun _ => D.a) (fun _ => Eventually.of_forall fun _ => rfl))
  intro n
  exact tint_borel D.g hg ha (paint_borel D.g D.a hg' ha n) n

theorem trial_local [TopologicalSpace X] (hg : ∀ i, Continuous (D.g i))
    (hg' : ∀ i, Continuous (D.g i).symm) {u : ℕ → X → I}
    (ha : ∀ n, IsLocallyConstant (u n)) (n : ℕ) : IsLocallyConstant (D.trial u n) :=
  tint_local D.g hg (ha n) (paint_local D.g (u n) hg' (ha n) n) n

end Ranked
end Paper7.Auto

