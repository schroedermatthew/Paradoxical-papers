import Paper7.TreeSpace

/-! # Paper 7, §3.2. The cutoff flow of one piece

Read the finite word in travel order. At each step the mass is transported
by the corresponding involution. At a fixed vertex this reads the unique
possible start backwards along the prefix. Thus two visits to the same
rooted type are counted separately. The score at an edge is read at its
head. The equality below holds also for stationary steps and backtracking. -/

noncomputable section
open Paper7.Threshold
namespace Paper7.TreeGame
variable {n : ℕ}

abbrev Current (n : ℕ) := ℤ → Palette n → X n → ℤ

def balance (p : Current n) (t : ℤ) (x : X n) :=
  (∑ i ∈ (star x).inc, p t i x) - ∑ i ∈ (star x).out, p (t-1) i (turn i x)

def delta (c : Palette n) (x : X n) : ℤ :=
  if c ∈ (star x).inc then -1 else if c ∈ (star x).out then 1 else 0

/-- For the first step of a route, q counts the retained starts of the
remaining route. Its value on the tail uses one more level of allowance. -/
def edge (c : Palette n) (q : ℤ → X n → ℤ) : Current n :=
  fun t i x => if c = i then q t x - q (t+1) (turn c x) else 0

theorem edge_balance (c : Palette n) (q : ℤ → X n → ℤ) (t : ℤ) (x : X n) :
    balance (edge c q) t x = q t x - q (t-delta c x) (turn c x) := by
  simp only [balance,edge,Finset.sum_ite_eq,sub_add_cancel,invol c x]
  by_cases hi : c ∈ (star x).inc
  · have ho : c ∉ (star x).out := (star x).unique hi
    simp [delta,hi,ho]
  by_cases ho : c ∈ (star x).out
  · simp [delta,hi,ho]
  have e : turn c x = x := absent (by exact fun h => h.elim hi ho)
  simp [delta,hi,ho,e]

def height : List (Palette n) → X n → ℤ
  | [], _ => 0
  | c::w, x => delta c x + height w (turn c x)

def starts (w : List (Palette n)) (f : X n → ℤ) (t : ℤ) (x : X n) :=
  if height w x ≤ t then f x else 0

def ends : List (Palette n) → (X n → ℤ) → X n → ℤ
  | [], f => f
  | c::w, f => ends w (f ∘ turn c)

def flow : List (Palette n) → (X n → ℤ) → Current n
  | [], _ => 0
  | c::w, f => edge c (starts w (f ∘ turn c)) + flow w (f ∘ turn c)

theorem balance_add (p q : Current n) (t : ℤ) (x : X n) :
    balance (p+q) t x = balance p t x + balance q t x := by
  simp only [balance,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem flow_balance (w : List (Palette n)) (f : X n → ℤ) (t : ℤ) (x : X n) :
    balance (flow w f) t x = (if 0 ≤ t then ends w f x else 0) - starts w f t x := by
  induction w generalizing f with
  | nil =>
    change balance 0 t x = starts [] f t x - starts [] f t x
    simp [balance]
  | cons c w ih =>
    rw [flow,balance_add,edge_balance,ih,ends]
    have he : starts w (f ∘ turn c) (t-delta c x) (turn c x) = starts (c::w) f t x := by
      simp only [starts,height,Function.comp_apply,invol c x]
      split_ifs <;> omega
    rw [he]
    ring

theorem height_le (w : List (Palette n)) (x : X n) :
    -(w.length : ℤ) ≤ height w x ∧ height w x ≤ w.length := by
  induction w generalizing x with
  | nil => simp [height]
  | cons c w ih =>
    specialize ih (turn c x)
    simp only [height,List.length_cons,Nat.cast_add,Nat.cast_one,delta]
    split_ifs <;> omega

theorem starts_all {w : List (Palette n)} {t : ℤ} (h : w.length ≤ t) (f : X n → ℤ) (x : X n) :
    starts w f t x = f x := ite_eq_left ((height_le w x).2.trans h)

theorem starts_none {w : List (Palette n)} {t : ℤ} (h : t < -(w.length : ℤ))
    (f : X n → ℤ) (x : X n) : starts w f t x = 0 :=
  ite_eq_right (not_le.mpr (h.trans_le (height_le w x).1))

theorem flow_low (w : List (Palette n)) (f : X n → ℤ) (t : ℤ)
    (ht : t < -(w.length : ℤ)) : flow w f t = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    funext i x
    simp only [flow,Pi.add_apply,edge,ih _ (by omega),Pi.zero_apply,
      starts_none (w := w) (t := t) (by omega),starts_none (w := w) (t := t+1) (by omega)]
    simp

theorem flow_high (w : List (Palette n)) (f : X n → ℤ) (t r : ℤ)
    (ht : w.length ≤ t) (hr : w.length ≤ r) : flow w f t = flow w f r := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht hr
    funext i x
    simp only [flow,Pi.add_apply,edge,ih _ (by omega) (by omega),
      starts_all (w := w) (t := t) (by omega),starts_all (w := w) (t := t+1) (by omega),
      starts_all (w := w) (t := r) (by omega),starts_all (w := w) (t := r+1) (by omega)]

theorem flow_bound (w : List (Palette n)) (f : X n → ℤ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℤ) (i : Palette n) (x : X n) :
    -(w.length : ℤ) ≤ flow w f t i x ∧ flow w f t i x ≤ w.length := by
  induction w generalizing f with
  | nil => simp [flow]
  | cons c w ih =>
    specialize ih (f ∘ turn c) (fun _ => hf _)
    have bound (s : ℤ) (z : X n) :
        0 ≤ starts w (f ∘ turn c) s z ∧ starts w (f ∘ turn c) s z ≤ 1 := by
      unfold starts
      split
      · exact hf _
      · omega
    have := bound t x
    have := bound (t+1) (turn c x)
    simp only [flow,Pi.add_apply,edge,List.length_cons,Nat.cast_add,Nat.cast_one]
    split <;> omega

theorem measurable_height (w : List (Palette n)) : Measurable (height w) := by
  induction w with
  | nil => exact measurable_const
  | cons c w ih =>
    have h : IsLocallyConstant (delta c) := local_star.comp (fun s =>
      if c ∈ s.inc then (-1 : ℤ) else if c ∈ s.out then 1 else 0)
    exact h.continuous.measurable.add (ih.comp (continuous_turn c).measurable)

theorem measurable_flow (w : List (Palette n)) {f : X n → ℤ} (hf : Measurable f)
    (t : ℤ) (i : Palette n) : Measurable (flow w f t i) := by
  induction w generalizing f with
  | nil => exact measurable_const
  | cons c w ih =>
    have hm := (continuous_turn c).measurable
    have hs (r : ℤ) : Measurable (starts w (f ∘ turn c) r) :=
      (hf.comp hm).ite (measurableSet_le (measurable_height w) measurable_const) measurable_const
    rw [flow]
    apply Measurable.add _ (ih (hf.comp hm))
    unfold edge
    by_cases e : c = i
    · simp only [ite_eq_left e]
      exact (hs _).sub ((hs _).comp hm)
    · simp only [ite_eq_right e]
      exact measurable_const

end Paper7.TreeGame
