import Paper7.BarrierBinary

/-!
# Paper 7, §12.5. All profiles and binary records at one specified root

Keep the initial empty type explicit throughout the construction. This
permits use of the same root for the profile walks and every finite word.
-/

open Function MeasureTheory

namespace Paper7.Barrier

variable {C Y Z : Type} {step : C → Y → Y} {d : Y → ℕ} {K : ℕ}

def ProfilesAt (step : C → Y → Y) (d : Y → ℕ) (B : ℕ) (x : Y) : Prop :=
  ∀ a, Profile a → ∃ y : ℕ → Y, y 0 = x ∧
    (∀ j, ∃ i, step i (y j) = y (j+1)) ∧ ∀ j, a j + 1 ≤ d (y j) ∧ d (y j) ≤ a j + B

def RecordsAt (step : C → Y → Y) (d : Y → ℕ) (P : Y → Y) (B : ℕ) (x : Y) : Prop :=
  ∀ m : ℕ, ∃ y : (Fin m → Bool) → Y, Injective y ∧
    (∀ b, ∃ w : List C, w.length = 2*(B+1)*m ∧ w.foldr step x = y b) ∧
    ∀ b (i : Fin m), B < d (P^[B+1 + 2*(B+1)*(m-1-i.val)] (y b)) ↔ b i = true

def JointAt (step : C → Y → Y) (d : Y → ℕ) (P : Y → Y) (B : ℕ) (x : Y) : Prop :=
  ProfilesAt step d B x ∧ RecordsAt step d P B x

variable {Ω : Type} [MeasurableSpace Ω] [Fintype C] {μ : Measure Ω}
  {L : InteriorLaw C μ}

namespace Interior

variable (T : Interior L step d K)

/-- Read the finite binary words at the supplied safe empty type. -/
theorem records_at (hd : GraphDistance step d) (P : Y → Y) (hP : T.Reads P)
    {x : Ω} (hx : L.Safe x) (h : T.word x = []) :
    RecordsAt step d P (K+2) (T.pt x) := by
  intro m
  let bits := fun (b : Fin m → Bool) (j : ℕ) => if hj : j < m then b ⟨j,hj⟩ else false
  let a := fun b => pulse (K+3) (bits b)
  let f := fun b => T.pt (T.follow x (a b) (2*(K+3)*m))
  have record (b) (i : Fin m) :
      K+2 < d (P^[K+3 + 2*(K+3)*(m-1-i.val)] (f b)) ↔ b i = true := by
    let j := K+3 + 2*(K+3)*i.val
    let r := K+3 + 2*(K+3)*(m-1-i.val)
    have len : j+r = 2*(K+3)*m := by
      have e : i.val + (m-1-i.val) + 1 = m := by omega
      have mul := congrArg (fun z => 2*(K+3)*z) e
      rw [Nat.mul_add,Nat.mul_add] at mul
      unfold j r
      omega
    obtain ⟨y,hy,he,hw⟩ := T.retrace hP hx (a b) r j
    rw [len] at he
    change K+2 < d (P^[r] (T.pt (T.follow x (a b) (2*(K+3)*m)))) ↔ _
    rw [← he]
    have ha : Profile (a b) := pulse_profile (by omega) _
    have lo := T.lower hd y hy
    have hi := T.upper hd y hy
    rw [hw,(T.follow_label h ha j).1] at lo hi
    unfold parityLift at lo hi
    have low : a b j + 1 ≤ d (T.pt y) := by omega
    have high : d (T.pt y) ≤ a b j + (K+2) := by omega
    have test := pulse_test (K := K+2) (bits b) i.val _ low high
    simpa [bits,i.isLt] using test
  refine ⟨f,?_,fun b => word_to (T.follows x (a b)) _,record⟩
  intro b b' eq
  funext i
  have he := record b i
  rw [eq,record b' i] at he
  exact Bool.eq_iff_iff.mpr he.symm


/-- One empty safe type supplies both conclusions with the same threshold. -/
theorem joint_at (hd : GraphDistance step d) (P : Y → Y) (hP : T.Reads P)
    {x : Ω} (hx : L.Safe x) (h : T.word x = []) :
    JointAt step d P (K+2) (T.pt x) :=
  ⟨fun a ha => ⟨fun j => T.pt (T.follow x a j),rfl,T.follows x a,T.bounds hd hx h ha⟩,
    T.records_at hd P hP hx h⟩

theorem joint [IsProbabilityMeasure μ] (hd : GraphDistance step d) (P : Y → Y)
    (hP : T.Reads P) : ∃ x : Y, JointAt step d P (K+2) x := by
  obtain ⟨x,hx,h⟩ := T.empty_type
  exact ⟨T.pt x,T.joint_at hd P hP hx h⟩

end Interior

end Paper7.Barrier
