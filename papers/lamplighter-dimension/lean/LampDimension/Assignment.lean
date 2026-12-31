import LampDimension.ColorRound

/-! # §2. Lemma 1, a Borel assignment avoiding every event

The number of factors in the bound is the number of distinct colors
met by the support, bounded by the given number of blocks. -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace X]
variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  (ν : Measure L) [IsProbabilityMeasure ν] {U V B : X → Finset X}
  {A : X → (X → L) → Prop}

theorem Palette.colors_le (p : Palette U B) (owns : ∀ x, x ∈ B x) (x : X) :
    ((U x).image p.hue).card ≤ ((U x).image B).card := by
  let h (s : Finset X) := if e : s.Nonempty then p.hue e.choose else 0
  have same (y : X) (m : y ∈ B y) : h (B y) = p.hue y := by
    have e : (B y).Nonempty := ⟨y,m⟩
    rw [show h (B y) = p.hue e.choose from dite_eq_left e]
    exact p.same _ _ e.choose_spec
  have eq : (U x).image p.hue = ((U x).image B).image h := by
    rw [Finset.image_image]
    exact Finset.image_congr fun y _ => (same y (owns y)).symm
  rw [eq]
  exact Finset.card_image_le

omit [MeasurableSpace X] [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
theorem growth (p : X → ℕ) (x : X) (q : ℝ) (a : ℕ → ℝ)
    (step : ∀ n, a (n+1) ≤ (if ∃ y ∈ U x, p y = n then q else 1) * a n)
    (hq : 1 ≤ q) (ge : 0 ≤ a 0) (K : ℕ) (bound : ((U x).image p).card ≤ K)
    (n : ℕ) : a n ≤ a 0 * q^K := by
  let S := (U x).image p
  let T (i : ℕ) := S.filter fun j => j < i
  have up (i) : a i ≤ a 0 * q^(T i).card := by
    induction i with
    | zero => simp [T]
    | succ i ih =>
      apply le_trans (step i)
      split
      · rename_i e
        have hit : i ∈ S := Finset.mem_image.mpr e
        have eq : T (i+1) = insert i (T i) := by
          ext j
          simp only [T,Finset.mem_filter,Finset.mem_insert]
          by_cases h : j = i
          · simp [h,hit]
          simp only [h,false_or]
          rw [show j < i+1 ↔ j < i by omega]
        have no : i ∉ T i := by simp [T]
        rw [eq,Finset.card_insert_of_notMem no,pow_succ,← mul_assoc,mul_comm q]
        exact mul_le_mul_of_nonneg_right ih (zero_le_one.trans hq)
      rename_i e
      have no : i ∉ S := fun h => e (Finset.mem_image.mp h)
      have eq : T (i+1) = T i := by
        ext j
        simp only [T,Finset.mem_filter]
        by_cases h : j = i
        · simp [h,no]
        rw [show j < i+1 ↔ j < i by omega]
      rw [eq,one_mul]
      exact ih
  exact (up n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq ((Finset.card_filter_le _ _).trans bound)) ge)

variable [StandardBorelSpace X]

/-- Lemma 1. Supports U, inverse lists V, finite blocks B and the Borel
truth tables are the only combinatorial inputs. No freeness, ambient
probability on X, or positive lower bound on a label mass is assumed. -/
theorem lemma1 (U V B : X → Finset X) (A : X → (X → L) → Prop)
    (hU : Listed U) (hV : Listed V) (hB : Listed B)
    (rev : ∀ x y, y ∈ U x ↔ x ∈ V y) (owns : ∀ x, x ∈ B x)
    (same : ∀ x y, y ∈ B x → B y = B x)
    (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))
    (ma : ∀ f, Measurable f → Measurable fun x => A x f)
    {N K : ℕ} (pn : 0 < N) (_pk : 0 < K)
    (degree : ∀ x, ((U x).biUnion V).card ≤ N)
    (count : ∀ x, ((U x).image B).card ≤ K)
    (small : ∀ x, prob ν U A x * (4*(N:ℝ))^K < 1) :
    ∃ f : X → L, Measurable f ∧ ∀ x, ¬ A x f := by
  obtain ⟨p⟩ := palette hU hV hB rev owns same
  let M := {f : X → L // Measurable f}
  have step (n) (v : M) : ∃ w : M, (∀ z, p.hue z ≠ n → w.val z = v.val z) ∧
      ∀ x, rate ν A p.hue (n+1) w.val x ≤
        (if ∃ y ∈ U x, p.hue y = n then 4*(N:ℝ) else 1) * rate ν A p.hue n v.val x := by
    obtain ⟨w,m,h⟩ := one_stage ν hU hV hB rev owns same loc ma pn degree p n v.prop
    exact ⟨⟨w,m⟩,h⟩
  choose next edge using step
  let v : ℕ → M := Nat.rec ⟨fun _ => Classical.arbitrary L,measurable_const⟩ next
  let f (x) := (v (p.hue x+1)).val x
  have mf : Measurable f := by
    have ex (x : X) : ∃ i, i = p.hue x := ⟨_,rfl⟩
    have m := Measurable.find (f := fun i => (v (i+1)).val) (p := fun i x => i = p.hue x)
      (fun i => (v (i+1)).prop) (fun _ => (measurable_const.eq p.mh).setOf) ex
    have eq (x) : Nat.find (ex x) = p.hue x := Nat.find_spec (ex x)
    simpa only [eq] using m
  have fixed (x : X) (n : ℕ) (hn : p.hue x < n) : (v n).val x = f x := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : p.hue x = n
      · unfold f
        rw [e]
      exact ((edge n (v n)).1 x e).trans (ih (by omega))
  refine ⟨f,mf,?_⟩
  intro x hit
  let n := (U x).sup p.hue + 1
  have done (y) (hy : y ∈ U x) : p.hue y < n :=
    Nat.lt_succ_of_le (Finset.le_sup hy)
  have eq : A x (v n).val := (loc x _ _ (fun y hy => fixed y n (done y hy))).mpr hit
  let a (i) := rate ν A p.hue i (v i).val x
  have bound := growth (U := U) p.hue x (4*(N:ℝ)) a (fun i => (edge i (v i)).2 x)
    (by have p' : (1:ℝ) ≤ N := by exact_mod_cast pn
        linarith) (rate_nn ν p.hue _ _ _) K ((p.colors_le owns x).trans (count x)) n
  have fst : a 0 = prob ν U A x := rate_initial ν p.hue loc _ _
  have last : a n = 1 := (rate_last ν p.hue loc n _ _ done).trans (ite_eq_left eq)
  rw [fst,last] at bound
  exact (small x).not_ge bound

end LampDimension.Local
