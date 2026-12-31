import Paper7.CappedSeed
import Mathlib.Algebra.Group.Submonoid.Membership

/-! # Paper 7, §7.6. Countable closure of finite requirements

Each stage adjoins the witnesses for all quadruples in the preceding
stage and then takes the additive closure. Every quadruple in the union
already occurs in a common stage.
-/

open Set
namespace Paper7.Capped
variable {M : Type} [AddCommMonoid M]

private theorem countable_closure {s : Set M} (h : s.Countable) :
    Countable (AddSubmonoid.closure s) := by
  let _ : Countable s := h.to_subtype
  apply Set.countable_coe_iff.mpr
  let eval : List s → M := fun L => (L.map Subtype.val).sum
  apply (countable_range eval).mono
  intro x hx
  change x ∈ AddSubmonoid.closure s at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a,ha⟩],by simp [eval]⟩
  | zero => exact ⟨[],rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ v,by simp [eval,List.sum_append]⟩

variable (F : M → M → M → M → Set M) (s : Set M)

private def more (S : AddSubmonoid M) : Set M :=
  ⋃ a : S, ⋃ b : S, ⋃ c : S, ⋃ d : S, F a b c d

private def stage : ℕ → AddSubmonoid M
  | 0 => AddSubmonoid.closure s
  | k+1 => AddSubmonoid.closure ((stage k : Set M) ∪ more F (stage k))

private theorem mono : Monotone (stage F s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [stage]
  exact fun _ h => AddSubmonoid.subset_closure (Or.inl h)

theorem countable_envelope (hs : s.Countable) (hf : ∀ a b c d, (F a b c d).Countable) :
    ∃ S : AddSubmonoid M, Countable S ∧ s ⊆ S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, F a b c d ⊆ S := by
  let S := ⨆ k, stage F s k
  have mem {x : M} : x ∈ S ↔ ∃ k, x ∈ stage F s k :=
    AddSubmonoid.mem_iSup_of_directed (mono F s).directed_le
  have small (k : ℕ) : Countable (stage F s k) := by
    induction k with
    | zero => exact countable_closure hs
    | succ k ih =>
      rw [stage]
      apply countable_closure
      refine (Set.countable_coe_iff.mp ih).union ?_
      exact countable_iUnion fun a => countable_iUnion fun b =>
        countable_iUnion fun c => countable_iUnion fun d => hf a b c d
  refine ⟨S,?_,fun _ h => mem.mpr ⟨0,AddSubmonoid.subset_closure h⟩,?_⟩
  · apply Set.countable_coe_iff.mpr
    have e : (S : Set M) = ⋃ k, (stage F s k : Set M) := by
      ext x
      exact mem.trans mem_iUnion.symm
    rw [e]
    exact countable_iUnion fun k => Set.countable_coe_iff.mp (small k)
  · intro a ha b hb c hc d hd x hx
    obtain ⟨i,hi⟩ := mem.mp ha
    obtain ⟨j,hj⟩ := mem.mp hb
    obtain ⟨k,hk⟩ := mem.mp hc
    obtain ⟨l,hl⟩ := mem.mp hd
    let t := i+j+k+l
    refine mem.mpr ⟨t+1,?_⟩
    rw [stage]
    apply AddSubmonoid.subset_closure
    apply Or.inr
    let a' : stage F s t := ⟨a,mono F s (show i ≤ t by omega) hi⟩
    let b' : stage F s t := ⟨b,mono F s (show j ≤ t by omega) hj⟩
    let c' : stage F s t := ⟨c,mono F s (show k ≤ t by omega) hk⟩
    let d' : stage F s t := ⟨d,mono F s (show l ≤ t by omega) hl⟩
    exact mem_iUnion.mpr ⟨a',mem_iUnion.mpr ⟨b',mem_iUnion.mpr ⟨c',mem_iUnion.mpr ⟨d',hx⟩⟩⟩⟩

end Paper7.Capped