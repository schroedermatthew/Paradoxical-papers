import Paper7.TreeTerminal
import Paper7.Compression

/-! # Paper 7, §8.3. No clopen division of the smaller amplifications -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ}

theorem dense_image_of_moves (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x) : DenseRange f := by
  obtain ⟨w,h,wf,_,he⟩ := Lists.first_move (fun g => (continuous_const_smul g).measurable) hf
    (S := S) step
  have hw : (fun x => w x • x) = f := funext he
  rw [← hw] at hi ⊢
  exact dense_image hn w h wf hi

theorem continuous_flow (w : List (Palette n)) {f : X n → ℤ} (hf : Continuous f)
    (t : ℤ) (ht : w.length ≤ t) (i : Palette n) : Continuous (flow w f t i) := by
  induction w generalizing f with
  | nil => exact continuous_const
  | cons c w ih =>
    rw [List.length_cons] at ht
    rw [flow]
    change Continuous (fun x => edge _ _ t i x + flow w (f ∘ turn c) t i x)
    refine Continuous.add ?_ (ih (hf.comp (continuous_turn _)) (by omega))
    unfold edge
    by_cases h : c = i
    · simp only [h,ite_true,starts_all (t := t) (w := w) (by omega),
        starts_all (t := t+1) (w := w) (by omega),comp_apply,invol i _]
      exact (hf.comp (continuous_turn _)).sub hf
    · simp only [ite_eq_right h]
      exact continuous_const

namespace Routes
variable {A : Type} [Fintype A] (P : Routes n A)

theorem net_local (h : ∀ a, Continuous (P.src a)) (c : Palette n) :
    IsLocallyConstant (P.net P.R c) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact continuous_finsetSum _ fun a _ =>
    continuous_flow _ (h a) _ (by exact_mod_cast P.le_R a) c

theorem no_division [NeZero n] {m k : ℕ} (hm : m < n) (hk : m < k)
    (s : ∀ a, Continuous (P.src a)) (a : X n → ℕ)
    (arr : ∀ x, P.arrivals x = m) (dep : ∀ x, P.departures x = (k:ℤ)*a x)
    (nonempty : ∃ x, 0 < a x) : False := by
  have e (x) : div (P.net P.R) x = (k:ℤ)*a x - m := by rw [P.div_net,dep,arr]
  have count x := (arr x).le
  have u (x) : P.arrivals x - P.departures x ≤ (m:ℤ) := by
    rw [arr,dep]
    exact sub_le_self _ (by positivity)
  let B := P.cutGames hm count u
  have opt := B.optimal (by omega) hk (fun c x y => by
    have hc : c ∈ (star (head c x y)).inc := of_decide_eq_true (atEnd_color c true y x).2
    exact clopen_congruence (m := m) (k := k) _ (P.net_local s) a e c _ hc)
  let q : EdgeField n := fun c x => P.net P.R c x + m
  have nh : Neutral q := by
    intro c
    obtain ⟨⟨σ,hs⟩,⟨τ,ht⟩⟩ := opt c
    constructor
    · refine ⟨σ,fun x => ?_⟩
      exact neg_le_iff_add_nonneg.mp (hs x)
    · refine ⟨τ,fun x => ?_⟩
      exact le_neg_iff_add_nonpos_right.mp (ht x)
  have de (x) : div q x = P.departures x := by
    have h := P.div_net x
    rw [arr] at h
    unfold div at h ⊢
    simp only [q,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Star.sizeIn,
      Star.sizeOut,Nat.cast_add,Nat.cast_one]
    linarith
  have z := dense_zero nh (fun x => by rw [de,dep]; positivity)
  have cont : Continuous P.departures := continuous_finsetSum _ fun i _ => s i
  obtain ⟨x,hx⟩ := nonempty
  have zero : P.departures x = 0 := closure_minimal
    (show {y | div q y = 0} ⊆ {y | P.departures y = 0} from
      fun y hy => (de y).symm.trans hy) (isClosed_eq cont continuous_const) (z x)
  rw [dep] at zero
  exact (show (0:ℤ) < k * (a x:ℤ) by
    have : 0 < k := by omega
    positivity).ne' zero

end Routes
end Paper7.TreeGame
