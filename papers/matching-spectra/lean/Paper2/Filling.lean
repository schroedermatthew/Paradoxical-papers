import Mathlib.Topology.ClopenBox
import Paper2.Obstruction

/-! §6.2, Step 4. A fresh bit corrects the charge of one clopen while
leaving finitely many previous tests undisturbed. -/
noncomputable section
open Classical Filter TopologicalSpace
namespace Paper2.Filling
variable {V J : Type*} [TopologicalSpace V]

def Invariant (R : Set (Set V × Set V)) (μ : Set V → ℚ) :=
  ClopenCharge μ ∧ ∀ r ∈ R, μ r.1 = μ r.2

def Fills (μ : J → Set V → ℚ) : Prop :=
  ∀ U, IsClopen U → U.Nonempty → ∀ w : J → ℚ,
    ∃ D, IsClopen D ∧ D.Nonempty ∧ D ⊂ U ∧ ∀ i, μ i D = w i

structure Fresh (V : Type*) [TopologicalSpace V] (R : Set (Set V × Set V)) where
  bit : ℕ → Set V
  clopen : ∀ n, IsClopen (bit n)
  force : ℕ → Bool → V → V
  continuous : ∀ n b, Continuous (force n b)
  one : ∀ n x, force n true x ∈ bit n
  zero : ∀ n x, force n false x ∉ bit n
  commutes : ∀ n b r, r ∈ R → (force n b ⁻¹' r.1, force n b ⁻¹' r.2) ∈ R
  finite : ∀ U, IsClopen U → ∃ l : ℕ, ∀ j ≥ l, ∀ b, force j b ⁻¹' U = U

variable {R : Set (Set V × Set V)} (B : Fresh V R) {ρ : Set V → ℚ}

def Fresh.eta (ρ : Set V → ℚ) (n : ℕ) (U : Set V) :=
  ρ (B.force n true ⁻¹' U) - ρ (B.force n false ⁻¹' U)

theorem Fresh.invariant (hρ : Invariant R ρ) (n : ℕ) : Invariant R (B.eta ρ n) := by
  constructor
  · intro U A hu ha
    have h (b : Bool) := hρ.1 _ _ (hu.preimage (B.continuous n b)) (ha.preimage (B.continuous n b))
    unfold eta
    rw [Set.preimage_inter,Set.preimage_inter,Set.preimage_sdiff,Set.preimage_sdiff]
    linarith [h true,h false]
  · intro r hr
    exact congrArg₂ (· - ·) (hρ.2 _ (B.commutes n true r hr)) (hρ.2 _ (B.commutes n false r hr))

theorem Fresh.zero_of_fixed (ρ : Set V → ℚ) (n : ℕ) {U : Set V}
    (h : ∀ b, B.force n b ⁻¹' U = U) : B.eta ρ n U = 0 := by
  simp [eta,h]

theorem Fresh.cut (hρ : Invariant R ρ) (n : ℕ) {U : Set V} (hU : IsClopen U)
    (hne : U.Nonempty) (h : ∀ b, B.force n b ⁻¹' U = U) :
    IsClopen (U ∩ B.bit n) ∧ (U ∩ B.bit n).Nonempty ∧ U ∩ B.bit n ⊂ U ∧
      B.eta ρ n (U ∩ B.bit n) = ρ U := by
  obtain ⟨x,hx⟩ := hne
  have hm (b : Bool) : B.force n b x ∈ U := by
    change x ∈ B.force n b ⁻¹' U
    rwa [h]
  refine ⟨hU.inter (B.clopen n),⟨_,hm true,B.one n x⟩,
    ⟨Set.inter_subset_left,fun hs => B.zero n x (hs (hm false)).2⟩,?_⟩
  have h1 : B.force n true ⁻¹' B.bit n = Set.univ :=
    Set.eq_univ_of_forall (fun y => B.one n y)
  have h0 : B.force n false ⁻¹' B.bit n = ∅ :=
    Set.eq_empty_of_forall_notMem (fun y => B.zero n y)
  have he : ρ ∅ = 0 := by simpa using hρ.1 ∅ ∅ isClopen_empty isClopen_empty
  simp [eta,Set.preimage_inter,h,h1,h0,he]

theorem indices (a : ℕ → ℕ) (b : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, (∀ n, n ≤ j n) ∧ (∀ n, a n ≤ j n) ∧
      ∀ n m, n < m → b (j n) ≤ j m := by
  let j : ℕ → ℕ := Nat.rec (a 0) (fun n i => max (a (n+1)) (max (i+1) (b i)))
  have e (n : ℕ) : j (n+1) = max (a (n+1)) (max (j n+1) (b (j n))) := rfl
  have hm : StrictMono j := strictMono_nat_of_lt_succ (fun n => by rw [e]; omega)
  refine ⟨j,fun n => hm.id_le n,?_,?_⟩
  · rintro (_ | n)
    · exact le_rfl
    · rw [e]; omega
  · intro n m h
    exact le_trans (by rw [e]; omega : b (j n) ≤ j (n+1)) (hm.monotone h)


/-- Simultaneous interpolation in all coordinates by a stabilizing sequence. -/
theorem Fresh.interpolate_local
    (support : ∀ U, IsClopen U → U.Nonempty → ∃ r, Invariant R r ∧ r U ≠ 0)
    {μ : J → Set V → ℚ} (hμ : ∀ i, Invariant R (μ i))
    (hcl : ∀ r ∈ R, IsClopen r.1 ∧ IsClopen r.2)
    (u : ℕ → Set V) (w : ℕ → J → ℚ)
    (hu : ∀ n, IsClopen (u n)) (hne : ∀ n, (u n).Nonempty) :
    ∃ ν : J → Set V → ℚ, (∀ i, Invariant R (ν i)) ∧
      (∀ A, IsClopen A → (∀ n b, B.force n b ⁻¹' A = A) → ∀ i, ν i A = μ i A) ∧
      ∀ n, ∃ D, IsClopen D ∧ D.Nonempty ∧ D ⊂ u n ∧ ∀ i, ν i D = w n i := by
  choose p hp hp' using fun n => support (u n) (hu n) (hne n)
  choose a ha using fun n => B.finite (u n) (hu n)
  choose b hb using fun n => B.finite (B.bit n) (B.clopen n)
  obtain ⟨j,hj,hja,hjb⟩ := indices a (fun t => max (b t) (t+1))
  let C := fun n => u n ∩ B.bit (j n)
  have hc (n : ℕ) := B.cut (hp n) (j n) (hu n) (hne n) (ha n _ (hja n))
  let f : ℕ → J → Set V → ℚ := Nat.rec μ (fun n v i U =>
    v i U + (w n i - v i (C n)) / p n (u n) * B.eta (p n) (j n) U)
  have step (n : ℕ) (i : J) (U : Set V) :
      f (n+1) i U = f n i U + (w n i - f n i (C n)) / p n (u n) * B.eta (p n) (j n) U := rfl
  have inv (n : ℕ) (i : J) : Invariant R (f n i) := by
    induction n with
    | zero => exact hμ i
    | succ n ih =>
      have he := B.invariant (hp n) (j n)
      constructor
      · intro U A hU hA
        rw [step,step,step,add_add_add_comm,ih.1 _ _ hU hA,← mul_add,he.1 _ _ hU hA]
      · intro r hr
        rw [step,step,ih.2 _ hr, he.2 _ hr]
  have stable (U : Set V) (N : ℕ) (h : ∀ n ≥ N, B.eta (p n) (j n) U = 0) :
      ∀ m ≥ N, ∀ i, f m i U = f N i U := by
    intro m hm i
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [step,h m hm,mul_zero,add_zero,ih]
  have ex (U : Set V) : ∃ N, IsClopen U → ∀ n ≥ N, ∀ i, f n i U = f N i U := by
    by_cases h : IsClopen U
    · obtain ⟨N,hN⟩ := B.finite U h
      exact ⟨N,fun _ => stable U N fun n hn => B.zero_of_fixed (p n) _ (hN _ (hn.trans (hj n)))⟩
    · exact ⟨0,fun a => (h a).elim⟩
  choose N hN using ex
  let ν := fun i U => f (N U) i U
  have lim (U : Set V) (h : IsClopen U) : ∀ᶠ n in atTop, ∀ i, f n i U = ν i U :=
    eventually_atTop.mpr ⟨N U,hN U h⟩
  refine ⟨ν,?_,?_,?_⟩
  · intro i
    constructor
    · intro U A hU hA
      obtain ⟨n,h₁,h₂,h₃⟩ :=
        ((lim U hU).and ((lim _ (hU.inter hA)).and (lim _ (hU.diff hA)))).exists
      rw [← h₁ i,← h₂ i,← h₃ i]
      exact (inv n i).1 _ _ hU hA
    · intro r hr
      obtain ⟨n,h₁,h₂⟩ := ((lim _ (hcl r hr).1).and (lim _ (hcl r hr).2)).exists
      rw [← h₁ i,← h₂ i]
      exact (inv n i).2 r hr
  · intro A _ hA i
    exact stable A 0 (fun n _ => B.zero_of_fixed (p n) _ (hA _)) _ (Nat.zero_le (N A)) i
  · intro n
    obtain ⟨hC,hne',hsub,he⟩ := hc n
    refine ⟨C n,hC,hne',hsub,fun i => ?_⟩
    have stay : ∀ m ≥ n+1, B.eta (p m) (j m) (C n) = 0 := by
      intro m hm
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hjb n m hm)
      apply B.zero_of_fixed
      intro l
      rw [show C n = u n ∩ B.bit (j n) by rfl, Set.preimage_inter,
        ha n _ ((hja n).trans (Nat.le_of_succ_le h₂)) l,hb _ _ h₁ l]
    obtain ⟨m,h₁,h₂⟩ := ((lim (C n) hC).and (eventually_ge_atTop (n+1))).exists
    rw [← h₁ i,stable _ _ stay _ h₂ i,step,show B.eta (p n) (j n) (C n) = p n (u n) from he,
      div_mul_cancel₀ _ (hp' n)]
    ring

theorem Fresh.fill_local [Nonempty V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [TotallyDisconnectedSpace V] [Finite J]
    (support : ∀ U, IsClopen U → U.Nonempty → ∃ r, Invariant R r ∧ r U ≠ 0)
    {μ : J → Set V → ℚ} (hμ : ∀ i, Invariant R (μ i))
    (hcl : ∀ r ∈ R, IsClopen r.1 ∧ IsClopen r.2) :
    ∃ ν : J → Set V → ℚ, (∀ i, Invariant R (ν i)) ∧
      (∀ A, IsClopen A → (∀ n b, B.force n b ⁻¹' A = A) → ∀ i, ν i A = μ i A) ∧ Fills ν := by
  have : Countable (Clopens V) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let U := {C : Clopens V // (C : Set V).Nonempty}
  have : Nonempty U := ⟨⟨⊤,Set.univ_nonempty⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (U × (J → ℚ))
  obtain ⟨ν,hν,hfix,h⟩ := B.interpolate_local support hμ hcl
    (fun n => ((e n).1.val : Set V)) (fun n => (e n).2)
    (fun n => (e n).1.val.isClopen) (fun n => (e n).1.property)
  refine ⟨ν,hν,hfix,?_⟩
  intro A hA hn w
  obtain ⟨n,heq⟩ := he (⟨⟨A,hA⟩,hn⟩,w)
  specialize h n
  rw [heq] at h
  exact h

/-- A single positive reference charge suffices for all tests in §6.2. -/
theorem Fresh.interpolate (hρ : Invariant R ρ)
    (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ρ U)
    {μ : J → Set V → ℚ} (hμ : ∀ i, Invariant R (μ i))
    (hcl : ∀ r ∈ R, IsClopen r.1 ∧ IsClopen r.2)
    (u : ℕ → Set V) (w : ℕ → J → ℚ)
    (hu : ∀ n, IsClopen (u n)) (hne : ∀ n, (u n).Nonempty) :
    ∃ ν : J → Set V → ℚ, (∀ i, Invariant R (ν i)) ∧
      (∀ A, IsClopen A → (∀ n b, B.force n b ⁻¹' A = A) → ∀ i, ν i A = μ i A) ∧
      ∀ n, ∃ D, IsClopen D ∧ D.Nonempty ∧ D ⊂ u n ∧ ∀ i, ν i D = w n i :=
  B.interpolate_local (fun U hU hne => ⟨ρ,hρ,(hpos U hU hne).ne'⟩) hμ hcl u w hu hne

theorem Fresh.fill [Nonempty V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [TotallyDisconnectedSpace V] [Finite J]
    (hρ : Invariant R ρ) (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ρ U)
    {μ : J → Set V → ℚ} (hμ : ∀ i, Invariant R (μ i))
    (hcl : ∀ r ∈ R, IsClopen r.1 ∧ IsClopen r.2) :
    ∃ ν : J → Set V → ℚ, (∀ i, Invariant R (ν i)) ∧
      (∀ A, IsClopen A → (∀ n b, B.force n b ⁻¹' A = A) → ∀ i, ν i A = μ i A) ∧ Fills ν :=
  B.fill_local (fun U hU hne => ⟨ρ,hρ,(hpos U hU hne).ne'⟩) hμ hcl

end Paper2.Filling
