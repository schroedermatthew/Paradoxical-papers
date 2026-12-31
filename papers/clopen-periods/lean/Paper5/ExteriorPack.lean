import Paper5.ExteriorTouch
import Paper5.ExteriorBlank

/-! # The binary marked stages and their accepted exterior fillings -/

noncomputable section
namespace Paper5.Exterior
open Classical Reduction Reduction.Shapes Cayley

variable {G : Type} [Group G] {k : ℕ} (d : Basis G k)
    (D : Proper d.S) (J : ℕ → Shape G) (F : ℕ → Space d.S k 1) (n : ℕ)

def packing : Stage d.S k 1 where
  carrier := (stage D J F n : Set (Space d.S k 1)) ∩ (binary d : Set (Space d.S k 1))
  smul_mem' a _ h := ⟨(stage D J F n).smul_mem' a h.1,(binary d).smul_mem' a h.2⟩

theorem packing_closed : IsClosed (packing d D J F n : Set (Space d.S k 1)) :=
  (stage_closed D J F n).inter (binary_closed d)

variable {d D J F n}

def margin (k : ℕ) : ℝ := 2*((k:ℝ)+3)-13/4

structure Packed (d : Basis G k) (D : Proper d.S) (J : ℕ → Shape G)
    (F : ℕ → Space d.S k 1) (n : ℕ) : Prop where
  ready : Ready D J 1 (margin k) n
  history : History D J F n
  small : loss J n < 1/4
  bits : ∀ i < n, F i ∈ binary d

theorem Packed.good (h : Packed d D J F n)
    {A : Set (Mark G)} (ha : Placed D J A n 0) :
    Good d.S 1 (2*((k:ℝ)+3)-7/2) (region J A) := by
  have hr : 0 < margin k := by unfold margin; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hl : margin k < 1 * (2*((k:ℝ)+3)-2) := by unfold margin; linarith
  have hg := region_good h.ready h.history ha (by norm_num) hr hl d.expansion
  intro U hu
  apply le_trans _ (hg U hu)
  exact mul_le_mul_of_nonneg_right (by unfold margin; linarith [h.small]) (Nat.cast_nonneg _)

theorem Packed.accepted (hk : 2 ≤ k) (h : Packed d D J F n)
    (P : ColorSpace G → Set (Mark G)) (pl : ∀ z, Placed D J (P z) n 0)
    (cp : ∀ p, IsClopen {z | p ∈ P z})
    (eqv : ∀ (a : G) z x i, (x,i) ∈ P (a • z) ↔ (a⁻¹*x,i) ∈ P z) :
    ∃ U : Family d (ColorSpace G), U.accepted (packing d D J F n) := by
  have hp := fun z => (pl z).scattered
  obtain ⟨g,cg,vg,copy,out⟩ := prescribe h.ready hp cp F d.symm
    (fun _ _ _ => 0) continuous_const (by simp [Valid])
  have bit (z) (v : G) (i : Index k) : g z v (d.pos i) = 0 ∨ g z v (d.pos i) = 1 := by
    have hs : d.pos i ∈ d.S := d.mem (i,true)
    have b (p : Mark G) (a : p ∈ P z)
        (t : v ∈ hole J p.1 p.2 ∨ v*d.pos i ∈ hole J p.1 p.2) :
        g z v (d.pos i) = 0 ∨ g z v (d.pos i) = 1 := by
      rw [touches d.symm vg copy a hs t]
      exact h.bits p.2 ((hp z).bounds _ a) _ i
    by_cases hv : v ∈ region J (P z)
    · obtain ⟨p,a,e⟩ := hv
      exact b _ a (.inl e)
    by_cases hv' : v*d.pos i ∈ region J (P z)
    · obtain ⟨p,a,e⟩ := hv'
      exact b _ a (.inr e)
    exact Or.inl (out z _ hv _ hs hv')
  let u : ColorSpace G → Input d := fun z => {
    P := region J (P z)
    h := fun v s => if s ∈ d.S then g z v s else 0
    hk := hk
    good := h.good (pl z)
    valid := by
      intro v s hs
      simp only [ite_eq_left hs,ite_eq_left (d.symm s hs)]
      exact vg z _ _ hs
    binary := by
      intro v i
      rw [ite_eq_left (show d.pos i ∈ d.S from d.mem (i,true))]
      exact bit z _ _
    fixed := by
      rintro x ⟨p,a,hx⟩
      obtain ⟨v,hv,rfl⟩ := (mem_hole J _ _ _).mp hx
      refine Eq.trans (Finset.sum_congr rfl ?_) ((F p.2).property.2.2 v)
      intro s hs
      exact (ite_eq_left hs).trans (copy z p a _ hv _ hs)
    zero := by
      intro x hx s hs e
      rw [ite_eq_left hs,out z x hx s hs e] }
  let U : Family d (ColorSpace G) := {
    data := u
    cl := clopen_region hp cp
    cont := by
      refine continuous_pi fun x => continuous_pi fun s => ?_
      by_cases hs : s ∈ d.S
      · simp only [u,ite_eq_left hs]
        exact (continuous_apply s).comp ((continuous_apply x).comp cg)
      · simp only [u,ite_eq_right hs]
        exact continuous_const
    holes := translate_region eqv
    flow := by
      intro a z x
      funext s
      by_cases hs : s ∈ d.S
      · simp only [u,ite_eq_left hs]
        exact translate_prescription d.symm vg copy out eqv a z x s hs
      · simp only [u,ite_eq_right hs] }
  refine ⟨U,?_⟩
  intro z y bits fits
  refine ⟨(pl z).mem_stage h.ready h.history ?_,bits⟩
  intro p a v hv
  funext s
  apply Subtype.ext
  by_cases hs : s ∈ d.S
  · have inP : p.1*v ∈ (U.data z).P := ⟨p,a,(mem_hole J _ _ _).mpr ⟨v,hv,rfl⟩⟩
    rw [fits _ _ hs (Or.inl inP)]
    exact (ite_eq_left hs).trans (copy _ p a _ hv s hs)
  · rw [y.property.1 _ _ hs,(F p.2).property.1 _ _ hs]

end Paper5.Exterior
