import Mathlib.Analysis.Convex.Basic
import Paper2.Obstruction

/-! §6.2, Step 4. A single positive rational reference charge.
Fix one clopen value at a time. A strict convex combination keeps a
positive witness for any given test among the remaining charges. -/

noncomputable section
open Classical Filter TopologicalSpace
namespace Paper2

variable {V I : Type} [TopologicalSpace V]

namespace RationalSupport

/-- Possible charges after imposing a finite list of prescribed values. -/
private structure Family (turn : I → V → V) where
  charges : Set (Set V → ℚ)
  convex : Convex ℚ charges
  valid : ∀ μ ∈ charges, ClopenCharge μ ∧
    (∀ i A, IsClopen A → μ A = μ (turn i '' A)) ∧ ∀ A, IsClopen A → 0 ≤ μ A
  support : ∀ A : Set V, IsClopen A → ∃ μ ∈ charges, A.Nonempty → 0 < μ A

variable {turn : I → V → V}

/-- If the value is not forced, choose it strictly between two attainable
values. Starting with any charge we can then reach it by strict mixing. -/
private theorem select_value (F : Family turn) (U : Set V) :
    ∃ c : ℚ, ∀ μ ∈ F.charges, ∃ ν ∈ F.charges, c ∈ openSegment ℚ (μ U) (ν U) := by
  by_cases h : ∃ x ∈ F.charges, ∃ y ∈ F.charges, x U < y U
  · obtain ⟨x,hx,y,hy,hxy⟩ := h
    obtain ⟨c,hxc,hcy⟩ := exists_between hxy
    refine ⟨c,fun μ hμ => ?_⟩
    rcases lt_trichotomy (μ U) c with h | h | h
    · exact ⟨y,hy,by rw [openSegment_eq_Ioo (h.trans hcy)]; exact ⟨h,hcy⟩⟩
    · exact ⟨μ,hμ,by rw [openSegment_same,h]; exact Set.mem_singleton _⟩
    · exact ⟨x,hx,by rw [openSegment_symm,openSegment_eq_Ioo (hxc.trans h)]; exact ⟨hxc,h⟩⟩
  · obtain ⟨x,hx,_⟩ := F.support ∅ isClopen_empty
    refine ⟨x U,fun μ hμ => ⟨μ,hμ,?_⟩⟩
    rw [openSegment_same,Set.mem_singleton_iff]
    exact le_antisymm (not_lt.mp fun e => h ⟨μ,hμ,x,hx,e⟩)
      (not_lt.mp fun e => h ⟨x,hx,μ,hμ,e⟩)

private theorem restrict_value (F : Family turn) (U : Set V) :
    ∃ G : Family turn, G.charges ⊆ F.charges ∧
      ∀ μ ∈ G.charges, ∀ ν ∈ G.charges, μ U = ν U := by
  obtain ⟨c,hc⟩ := select_value F U
  let S := {μ ∈ F.charges | μ U = c}
  have cv : Convex ℚ S := by
    intro μ hμ ν hν a b ha hb hab
    refine ⟨F.convex hμ.1 hν.1 ha hb hab,?_⟩
    change a * μ U + b * ν U = c
    rw [hμ.2,hν.2,← add_mul,hab,one_mul]
  have hs (A : Set V) (hA : IsClopen A) : ∃ μ ∈ S, A.Nonempty → 0 < μ A := by
    obtain ⟨μ,hμ,hpos⟩ := F.support A hA
    obtain ⟨ν,hν,a,b,ha,hb,hab,he⟩ := hc μ hμ
    refine ⟨a • μ + b • ν,⟨F.convex hμ hν ha.le hb.le hab,he⟩,fun hn => ?_⟩
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hpos hn))
      (mul_nonneg hb.le ((F.valid ν hν).2.2 A hA))
  exact ⟨⟨S,cv,fun μ hμ => F.valid μ hμ.1,hs⟩,fun _ h => h.1,
    fun _ hμ _ hν => hμ.2.trans hν.2.symm⟩

/-- Every clopen is a finite union of elements of the countable basis. -/
private theorem countable_tests [CompactSpace V] [SecondCountableTopology V] :
    Countable (Clopens V) := by
  have cover (s : Clopens V) := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
    (isBasis_countableBasis V) s.carrier s.isClopen.1.isCompact s.isClopen.2
  choose b hb using cover
  have hinj : Function.Injective b := by
    intro s t h
    ext1
    change s.carrier = t.carrier
    rw [hb s,hb t,h]
  exact hinj.countable

private theorem assemble [CompactSpace V] [SecondCountableTopology V] (F : Family turn) :
    ∃ μ : Set V → ℚ, ClopenCharge μ ∧ (∀ i A, IsClopen A → μ A = μ (turn i '' A)) ∧
      (∀ A, IsClopen A → 0 ≤ μ A) ∧ ∀ U : Set V, IsClopen U → U.Nonempty → 0 < μ U := by
  have : Countable (Clopens V) := countable_tests
  obtain ⟨e,he⟩ := exists_surjective_nat (Clopens V)
  choose step sub fixed using fun (n : ℕ) (G : Family turn) => restrict_value G (e n)
  let S : ℕ → Family turn := Nat.rec F step
  have dec : Antitone (fun n => (S n).charges) :=
    antitone_nat_of_succ_le fun n => sub n (S n)
  choose f hf _ using fun n => (S n).support ∅ isClopen_empty
  let μ := fun U => limUnder atTop (fun n => f n U)
  have stable (U : Set V) (hU : IsClopen U) :
      ∃ N, ∀ ν ∈ (S N).charges, ν U = μ U := by
    obtain ⟨n,hn⟩ := he ⟨U,hU⟩
    refine ⟨n+1,fun ν hν => ?_⟩
    have eq : ∀ᶠ m in atTop, f m U = ν U := by
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      have h := fixed n (S n) (f m) (dec hm (hf m)) ν hν
      rw [hn] at h
      exact h
    have h : (fun m => ν U) =ᶠ[atTop] (fun m => f m U) := eq.mono fun _ heq => heq.symm
    exact (tendsto_const_nhds.congr' h).limUnder_eq.symm
  have lim (U : Set V) (hU : IsClopen U) : ∀ᶠ m in atTop, f m U = μ U := by
    obtain ⟨N,hN⟩ := stable U hU
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hN _ (dec hm (hf m))
  refine ⟨μ,?_,?_,?_,?_⟩
  · intro U A hU hA
    obtain ⟨n,h₁,h₂,h₃⟩ :=
      ((lim U hU).and ((lim _ (hU.inter hA)).and (lim _ (hU.diff hA)))).exists
    rw [← h₁,← h₂,← h₃]
    exact ((S n).valid _ (hf n)).1 _ _ hU hA
  · intro i A hA
    have eq : (fun n => f n A) = fun n => f n (turn i '' A) :=
      funext fun n => ((S n).valid _ (hf n)).2.1 i A hA
    unfold μ
    rw [eq]
  · intro A hA
    obtain ⟨n,hn⟩ := (lim A hA).exists
    rw [← hn]
    exact ((S n).valid _ (hf n)).2.2 A hA
  · intro U hU hne
    obtain ⟨N,hN⟩ := stable U hU
    obtain ⟨ν,hν,hpos⟩ := (S N).support U hU
    rw [← hN ν hν]
    exact hpos hne

end RationalSupport

/-- §6.2. If each nonempty clopen admits a nonnegative invariant rational
charge positive there, one such charge is positive on them all. -/
theorem rational_full_support [CompactSpace V] [SecondCountableTopology V]
    (turn : I → V → V)
    (h : ∀ U : Set V, IsClopen U → U.Nonempty → ∃ μ : Set V → ℚ, ClopenCharge μ ∧
      (∀ i A, IsClopen A → μ A = μ (turn i '' A)) ∧
      (∀ A, IsClopen A → 0 ≤ μ A) ∧ 0 < μ U) :
    ∃ μ : Set V → ℚ, ClopenCharge μ ∧ (∀ i A, IsClopen A → μ A = μ (turn i '' A)) ∧
      (∀ A, IsClopen A → 0 ≤ μ A) ∧ ∀ U : Set V, IsClopen U → U.Nonempty → 0 < μ U := by
  let S := {μ : Set V → ℚ | ClopenCharge μ ∧
    (∀ i A, IsClopen A → μ A = μ (turn i '' A)) ∧ ∀ A, IsClopen A → 0 ≤ μ A}
  refine RationalSupport.assemble (turn := turn) ⟨S,?_,fun _ hμ => hμ,?_⟩
  · intro μ hμ ν hν a b ha hb _
    refine ⟨?_,?_,?_⟩
    · intro U A hU hA
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [add_add_add_comm,← mul_add,← mul_add,hμ.1 _ _ hU hA,hν.1 _ _ hU hA]
    · intro i A hA
      simp only [Pi.add_apply,Pi.smul_apply,hμ.2.1 i A hA,hν.2.1 i A hA]
    · intro A hA
      exact add_nonneg (mul_nonneg ha (hμ.2.2 A hA)) (mul_nonneg hb (hν.2.2 A hA))
  · intro U hU
    by_cases hn : U.Nonempty
    · obtain ⟨μ,hμ,hi,hp,hu⟩ := h U hU hn
      exact ⟨μ,⟨hμ,hi,hp⟩,fun _ => hu⟩
    · exact ⟨fun _ => 0,⟨fun _ _ _ _ => zero_add _,fun _ _ _ => rfl,fun _ _ => le_rfl⟩,
        fun hne => (hn hne).elim⟩

end Paper2
