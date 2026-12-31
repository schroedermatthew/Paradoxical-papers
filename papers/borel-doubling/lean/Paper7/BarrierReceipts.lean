import Paper7.BarrierSection
import Paper7.BarrierWeights

/-! # Paper 7 §13. Borel test functions and counting section points -/

open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)

namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

theorem borel_game_bound (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    (d : X n → ℕ) (hmd : Measurable d) (fwd : ℕ → ℕ)
    (bound : ∀ x i, i ∈ (star x).out → d (turn i x) ≤ fwd (d x)) :
    ∃ (p : EdgeField n) (K : ℕ), (∀ i, Measurable (p i)) ∧
      (∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B) ∧
      (∀ x, div p x = if x ∈ range f then 0 else 1) ∧
      ∀ r c, Inside r (Goal (score p) (nearDist d) r c K) := by
  obtain ⟨p,hp,hntr,hb,hd⟩ := terminal_field hn f hf hi S move
  have pos (x) : 0 ≤ div p x := by rw [hd]; split <;> omega
  obtain ⟨K,hK⟩ := controlled_bound hn p hp hntr pos
    ⟨hb.choose,fun _ _ => (hb.choose_spec.2 _ _).2⟩ d hmd fwd bound
  exact ⟨p,K,hp,hb,hd,hK⟩

end Paper7.TreeGame

namespace Paper7.Growth

variable {C Y : Type} [Fintype C] (step : C → Y → Y)

noncomputable def reach (s : Finset Y) : ℕ → Finset Y
  | 0 => s
  | k+1 => (reach s k) ∪ Finset.univ.biUnion (fun c => (reach s k).image (step c))

theorem reach_card (s : Finset Y) (k : ℕ) :
    (reach step s k).card ≤ (Fintype.card C+1)^k * s.card := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach]
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add_left Finset.card_biUnion_le _).trans
    have h : ∑ c, ((reach step s k).image (step c)).card ≤
        Fintype.card C * (reach step s k).card := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun (c : C) _ =>
        (show ((reach step s k).image (step c)).card ≤ (reach step s k).card from
          Finset.card_image_le))
    calc
      _ ≤ (reach step s k).card + Fintype.card C * (reach step s k).card :=
        Nat.add_le_add_left h _
      _ = (Fintype.card C+1) * (reach step s k).card := by ring
      _ ≤ (Fintype.card C+1) * ((Fintype.card C+1)^k * s.card) := by gcongr
      _ = _ := by ring

theorem reachable {s : Finset Y} {k : ℕ} {x : Y} (hx : x ∈ s) (w : List C)
    (hw : w.length ≤ k) : w.foldr step x ∈ reach step s k := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [this,reach] using hx
  | succ k ih =>
    rw [reach]
    cases w with
    | nil => exact Finset.mem_union_left _ (ih [] (by simp))
    | cons c w =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨_,ih w (by simpa using hw),rfl⟩⟩)

omit [Fintype C] in
theorem unwalk (inv : ∀ c, Involutive (step c)) (w : List C) (x : Y) :
    w.reverse.foldr step (w.foldr step x) = x := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [inv c _,ih]

/-- Distinct terminals need not lead to distinct points of A. The factor
here is (4n+2)^(K+1) for the manuscript's alphabet and k = K+1. -/
theorem receipts (inv : ∀ c, Involutive (step c)) {A : Set Y}
    (h : Barrier.Complete step A) (x : Y) (r m k q L : ℕ) (hr : m+k ≤ r)
    (t : (Fin L → Fin q) → Y) (inj : Injective t)
    (path : ∀ i, ∃ w : List C, w.length ≤ m ∧ w.foldr step x = t i)
    (near : ∀ i, h.dist (t i) ≤ k) :
    q^L ≤ (Fintype.card C+1)^k * ((reach step {x} r).filter (· ∈ A)).card := by
  let s := (reach step {x} r).filter (· ∈ A)
  have mem (i) : t i ∈ reach step s k := by
    obtain ⟨u,hu,hit⟩ := h.shortest (t i)
    obtain ⟨w,hw,e⟩ := path i
    have hu' := hu.trans_le (near i)
    have good : u.foldr step (t i) ∈ s := by
      apply Finset.mem_filter.mpr
      refine ⟨?_,hit⟩
      have hh := reachable step (Finset.mem_singleton_self x) (u++w)
        (show (u++w).length ≤ r by rw [List.length_append]; omega)
      simpa [List.foldr_append,e] using hh
    simpa only [unwalk step inv] using reachable step good u.reverse
      (show u.reverse.length ≤ k by simpa using hu')
  have le := Finset.card_le_card_of_injOn (s := Finset.univ) (t := reach step s k) t
    (fun i _ => mem i) inj.injOn
  simpa [s] using le.trans (reach_card step s k)

end Paper7.Growth
