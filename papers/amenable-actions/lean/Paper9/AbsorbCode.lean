import Paper9.EmbedDefs
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Data.Nat.Pairing

/-! §6.3. A countable family of copies of eventual equality,
together with their common limit point. Each finite index has
its own row of the pairing function, with infinitely many markers
and one place for each bit. -/

open Set Topology OnePoint
namespace Paper9.Absorb
abbrev Bits := ℕ → Bool
abbrev Row := OnePoint ℕ

open scoped Classical
noncomputable def code (i : Row) (u : Bits) (n : ℕ) : Bool :=
  if i = OnePoint.some n.unpair.1 then
    if n.unpair.2 % 2 = 0 then true else u (n.unpair.2 / 2)
  else false

lemma continuous_code : Continuous fun p : Row × Bits => code p.1 p.2 := by
  apply continuous_pi
  intro n
  have h : IsClopen ({(n.unpair.1 : Row)} : Set Row) :=
    ⟨isClosed_singleton, by simpa using (OnePoint.isOpen_image_coe.mpr
      (isOpen_discrete ({n.unpair.1} : Set ℕ)))⟩
  have hp : IsClopen {p : Row × Bits | p.1 = (n.unpair.1 : Row)} :=
    h.preimage continuous_fst
  unfold code
  refine continuous_if ?_ ?_ continuous_const.continuousOn
  · simp [hp.frontier_eq]
  · exact (continuous_if_const _ (fun _ => continuous_const)
      (fun _ => (continuous_apply _).comp continuous_snd)).continuousOn

private lemma mark (i : Row) (u : Bits) (k m : ℕ) :
    code i u (Nat.pair k (2*m)) = true ↔ i = OnePoint.some k := by
  simp [code,Nat.unpair_pair]

private lemma data_bit (i : ℕ) (u : Bits) (m : ℕ) :
    code i u (Nat.pair i (2*m+1)) = u m := by
  simp [code,Nat.unpair_pair,show (2*m+1)/2 = m by omega]

lemma code_index {i j : Row} {u v : Bits} (h : E0 (code i u) (code j v)) : i = j := by
  obtain ⟨m,hm⟩ := h
  have e (k : ℕ) : i = OnePoint.some k ↔ j = OnePoint.some k := by
    rw [← mark i u k m,← mark j v k m,hm _ (le_trans (by omega : m ≤ 2*m)
      (Nat.right_le_pair k _))]
  cases i using OnePoint.rec with
  | coe k => exact ((e k).mp rfl).symm
  | infty =>
    cases j using OnePoint.rec with
    | coe k => exact (e k).mpr rfl
    | infty => rfl

lemma code_inj (i : ℕ) : Function.Injective (code (OnePoint.some i)) := by
  intro u v h
  funext m
  rw [← data_bit i u m,h,data_bit]

lemma code_iff (i : ℕ) (u v : Bits) : E0 (code i u) (code i v) ↔ E0 u v := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,fun m hm => ?_⟩
    rw [← data_bit i u m,hn _ (le_trans (by omega : n ≤ 2*m+1)
      (Nat.right_le_pair i _)),data_bit]
  · rintro ⟨n,hn⟩
    refine ⟨Nat.pair i (2*n),fun m hm => ?_⟩
    by_cases b : i = m.unpair.1
    · have h : 2*n ≤ m.unpair.2 := by
        by_contra! bad
        have lt := Nat.pair_lt_pair_right i bad
        rw [b,Nat.pair_unpair] at lt
        rw [b] at hm
        omega
      simp only [code,hn (m.unpair.2 / 2) (by omega)]
    · simp [code,b]

@[simp] lemma code_infty (u : Bits) : code ∞ u = fun _ => false := by
  funext n
  simp [code]

end Paper9.Absorb
