import LampDimension.PriorityLaw
import LampDimension.PriorityTally

/-! # §4.2. The finite-support probability required by the Borel choice lemma -/

noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace LampDimension.Prio


variable {X D : Type} {N K M H Q : ℕ} {ε : ℝ}

def trial {Y : Type} (I O : Finset Y) (e : Y → D) (w : D → Fin Q) :=
  ¬ ∃ y ∈ I, wins O e y w

/-- A one-trial count, scaled to uniform probability. -/
theorem rare [Fintype D] [NeZero Q] {Y : Type} {I O : Finset Y} {e : Y → D}
    (sub : I ⊆ O) (inj : Set.InjOn e ↑O) (op : 0 < O.card)
    (top : ε ≤ 1/2) (near : (1-ε/4)*(O.card:ℝ) ≤ I.card)
    (big : 4*(O.card:ℝ)^2 ≤ ε*Q) :
    ∑ w : D → Fin Q, (if trial I O e w then (Fintype.card (D → Fin Q):ℝ)⁻¹ else 0) ≤
      ε/2 := by
  have cp : 0 < (Fintype.card (D → Fin Q):ℝ) := by exact_mod_cast Fintype.card_pos
  have a := (div_le_iff₀ cp).mpr (miss_tally sub inj op top near big)
  rw [tally,sum_div] at a
  refine le_trans ?_ a
  refine sum_le_sum fun w _ => ?_
  by_cases h : trial I O e w
  · rw [ite_eq_left h]
    change _ ≤ Local.bit (trial I O e w) / _
    rw [Local.bit,ite_eq_left h,one_div]
  · rw [ite_eq_right h]
    change _ ≤ Local.bit (trial I O e w) / _
    rw [Local.bit,ite_eq_right h,zero_div]

variable {I O : Finset (X × Fin H)} {S : Finset X}

def site (first : ↥S) (z : X × Fin H) : ↥S × Fin H :=
  (if h : z.1 ∈ S then ⟨z.1,h⟩ else first,z.2)

theorem site_inj (first : ↥S) (support : ∀ z ∈ O, z.1 ∈ S) :
    Set.InjOn (site (H := H) first) ↑O := by
  intro x hx y hy h
  change site first x = site first y at h
  simp only [site,support x hx,support y hy,dite_true,Prod.mk.injEq,Subtype.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- Reading one copy from a completed array gives precisely the finite
comparison event. The filler outside the support is never consulted. -/
theorem reads [NeZero Q] (sub : I ⊆ O) (support : ∀ z ∈ O, z.1 ∈ S)
    (first : ↥S) (ε : ℝ) (w : Fin M → ↥S × Fin H → Fin Q) :
    bad ε I O (Local.fill S (pack ↥S M H Q w)) ↔
      ε*M < Copies.count (fun f => ¬ ∃ y ∈ I, wins O (site first) y f) w := by
  let f := Local.fill S (pack ↥S M H Q w)
  have eq (i : Fin M) (z : X × Fin H) (hz : z ∈ O) :
      f z.1 i z.2 = w i (site first z) := by
    simp only [f,Local.fill,site,support z hz,dite_true]
    rfl
  have h (i : Fin M) : Good I O (fun x => f x i) ↔
      ∃ y ∈ I, wins O (site first) y (w i) := by
    constructor
    · rintro ⟨y,hy,k⟩
      refine ⟨y,hy,fun z hz ne => ?_⟩
      rw [← eq i y (sub hy),← eq i z hz]
      exact k z hz ne
    · rintro ⟨y,hy,k⟩
      refine ⟨y,hy,fun z hz ne => ?_⟩
      dsimp only
      rw [eq i y (sub hy),eq i z hz]
      exact k z hz ne
  change bad ε I O f ↔ _
  let P := fun i => ¬ Good I O (fun x => f x i)
  change ε*M < ((univ.filter P).card:ℝ) ↔ _
  rw [← sum_boole P]
  unfold Copies.count
  apply iff_of_eq
  apply congrArg (fun u : ℝ => ε*M < u)
  refine sum_congr rfl fun i _ => ?_
  have e := not_congr (h i)
  by_cases b : ¬ Good I O (fun x => f x i)
  · rw [ite_eq_left b,ite_eq_left (e.mp b)]
  · rw [ite_eq_right b,ite_eq_right (mt e.mpr b)]

theorem pack_prob [NeZero Q] (M : ℕ)
    (sub : I ⊆ O) (support : ∀ z ∈ O, z.1 ∈ S) (first : ↥S) (ε : ℝ) :
    (Measure.pi (fun _ : ↥S => prioLaw M H Q)).real
      {w | bad ε I O (Local.fill S w)} =
      ∑ w : Fin M → ↥S × Fin H → Fin Q,
        if ε*M < Copies.count (fun f => ¬ ∃ y ∈ I, wins O (site first) y f) w then
          ∏ _ : Fin M, (Fintype.card (↥S × Fin H → Fin Q):ℝ)⁻¹ else 0 := by
  refine (rearrange (pack ↥S M H Q) (fun w => bad ε I O (Local.fill S w))).trans ?_
  refine sum_congr rfl fun w _ => ?_
  exact if_congr (reads sub support first ε w) rfl rfl

theorem uniform_copies {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (fail : Ω → Prop) (M : ℕ)
    (small : ∑ w : Ω, (if fail w then (Fintype.card Ω:ℝ)⁻¹ else 0) ≤ ε/2) :
    (∑ w : Fin M → Ω,
        if ε*M < Copies.count fail w then ∏ _ : Fin M, (Fintype.card Ω:ℝ)⁻¹ else 0) ≤
      Real.exp (-(ε*M)/6) := by
  let p := fun _ : Ω => (Fintype.card Ω:ℝ)⁻¹
  have nn (w) : 0 ≤ p w := by unfold p; positivity
  have cp : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have total : ∑ w, p w = 1 := by
    simp only [p,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ cp.ne']
  exact Copies.concentration p fail nn total small M

theorem finite_copies [Fintype D] [NeZero Q] {Y : Type} {A B : Finset Y} {e : Y → D}
    (M : ℕ) (sub : A ⊆ B) (inj : Set.InjOn e ↑B) (op : 0 < B.card)
    (top : ε ≤ 1/2) (near : (1-ε/4)*(B.card:ℝ) ≤ A.card)
    (big : 4*(B.card:ℝ)^2 ≤ ε*Q) :
    (∑ w : Fin M → D → Fin Q,
        if ε*M < Copies.count (fun f => ¬ ∃ y ∈ A, wins B e y f) w then
          ∏ _ : Fin M, (Fintype.card (D → Fin Q):ℝ)⁻¹ else 0) ≤
      Real.exp (-(ε*M)/6) :=
  uniform_copies (trial A B e) M (rare sub inj op top near big)

theorem indexed_copies [Fintype D] [d : DecidableEq D] [NeZero Q] {Y : Type} {A B : Finset Y} {e : Y → D}
    (M : ℕ) (sub : A ⊆ B) (inj : Set.InjOn e ↑B) (op : 0 < B.card)
    (top : ε ≤ 1/2) (near : (1-ε/4)*(B.card:ℝ) ≤ A.card)
    (big : 4*(B.card:ℝ)^2 ≤ ε*Q) :
    (∑ w : Fin M → D → Fin Q,
        if ε*M < Copies.count (fun f => ¬ ∃ y ∈ A, wins B e y f) w then
          ∏ _ : Fin M, (Fintype.card (D → Fin Q):ℝ)⁻¹ else 0) ≤
      Real.exp (-(ε*M)/6) := by
  have hd : d = Classical.typeDecidableEq D := Subsingleton.elim _ _
  subst d
  exact finite_copies M sub inj op top near big

theorem concentration [NeZero Q] (M : ℕ)
    (sub : I ⊆ O) (support : ∀ z ∈ O, z.1 ∈ S) (op : 0 < O.card)
    (top : ε ≤ 1/2) (near : (1-ε/4)*(O.card:ℝ) ≤ I.card)
    (big : 4*(O.card:ℝ)^2 ≤ ε*Q) :
    (Measure.pi (fun _ : ↥S => prioLaw M H Q)).real
      {w | bad ε I O (Local.fill S w)} ≤ Real.exp (-(ε*M)/6) := by
  obtain ⟨x,hx⟩ := card_pos.mp op
  let first : ↥S := ⟨x.1,support x hx⟩
  refine (pack_prob (Q := Q) M sub support first ε).le.trans ?_
  exact indexed_copies M sub (site_inj first support) op top near big

theorem strict [NeZero Q] (sub : I ⊆ O) (support : ∀ z ∈ O, z.1 ∈ S)
    (op : 0 < O.card) (pos : 0 < ε) (top : ε ≤ 1/2)
    (near : (1-ε/4)*(O.card:ℝ) ≤ I.card) (big : 4*(O.card:ℝ)^2 ≤ ε*Q)
    (pn : 0 < N) (eq : M = Copies.copies N K ε) :
    (Measure.pi (fun _ : ↥S => prioLaw M H Q)).real
      {w | bad ε I O (Local.fill S w)} * (4*(N:ℝ))^K < 1 := by
  subst M
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (concentration _ sub support op top near big) (by positivity)) (Copies.strict pos pn K)

#print axioms strict
end LampDimension.Prio
