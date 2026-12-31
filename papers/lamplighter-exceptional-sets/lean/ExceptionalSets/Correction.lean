import ExceptionalSets.Digit
import ExceptionalSets.Commutator

/-! §4.1. Combine the previous correction with the next digit. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {d : ℤ_[p]}

theorem step_digit {r a : ℕ} (rs : r ≤ s) (st : Stable r D)
    (hd : d ≠ 0) (val : d.valuation = s) (h : Piece s f β)
    (w : Move T P s D f m)
    (u : ∀ j : Fin (p^a), Move T P (s+a) D (fun x => x+(j.val:ℤ_[p])*d) k) :
    ∃ F, Piece (s+a) F β ∧ Move T P (s+a) D F (m+p^a*k) := by
  obtain ⟨b,hb,good⟩ := choose_digit (a := a) hd val h
  refine ⟨_,good,?_⟩
  obtain ⟨g,hg⟩ := h.onto.hasRightInverse
  have back : Function.LeftInverse g f := fun x => h.metric.injective (hg _)
  have ig : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← h.metric.dist_eq (g x) (g y),hg x,hg y]
  have met : Isometry (fun x => x+((b (g x)).val:ℤ_[p])*d) := by
    have t := good.metric.comp ig
    simpa only [Function.comp_def,hg _] using t
  have sel := Move.select (p := p) (pow_pos hp.out.pos a) (b ∘ g)
    (fun _ _ eq => hb _ _ ((metric_ball ig).mpr eq)) _ u met
  have t := (w.refineAt (Nat.le_add_right s a)).join sel st (fun x => coarser rs (h.1 x))
  simpa only [Function.comp_def,back _] using t

theorem digits_move {a J : ℕ} {γ : ℤ_[p]} (st : Stable s D)
    (hd : d ≠ 0) (vd : d.valuation = s) (nz : γ ≠ 0) (v : γ.valuation = a)
    (h : Piece s f β) (w : Move T P s D f m)
    (all : ∀ j ≤ J, Move T P s D (fun x => x+d*γ^j) k)
    (j : ℕ) (le : j ≤ J) :
    ∃ F, Piece (s+j*a) F β ∧ Move T P (s+j*a) D F (m+j*(p^a*(p^a*k))) := by
  induction j with
  | zero => simp only [zero_mul,add_zero]; exact ⟨_,h,w⟩
  | succ j ih =>
    obtain ⟨F,hf,wf⟩ := ih (by omega)
    have tj := all j (by omega)
    have ne := mul_ne_zero hd (pow_ne_zero j nz)
    have val : (d*γ^j).valuation = s+j*a := by
      rw [PadicInt.valuation_mul hd (pow_ne_zero j nz),PadicInt.valuation_pow,v,vd]
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc,← add_assoc]
    refine step_digit (by omega) st ne val hf wf ?_
    intro b
    apply Move.refineAt (s := s) _ (by omega)
    by_cases z : b.val = 0
    · simpa [z,Function.id_def] using tj.nil.weaken
        (Nat.le_mul_of_pos_left k (pow_pos hp.out.pos a))
    have tr := tj.repeatPos st (shift_near (dvd_prec ne (by omega))) b.val (by omega)
    rw [shift_repeat] at tr
    exact tr.weaken (Nat.mul_le_mul_right k b.prop.le)

end ExceptionalSets
