/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1, and with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.PathCost
import Weiss.WalkProbability
import Weiss.Potential
import Weiss.Fourth
import Weiss.Local

/-! # The auxiliary partition and the exclusion of moving failures

The deterministic tests are fixed before any colors are sampled. One
site variable is a vector of independent letters indexed by the slots.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

open FOne

/-- The form of the Borel local lemma used below. The bound is required
for all color maps, and hence in particular for proper ones. -/
def Avoidance (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    (T : Finset G), SymmMoves T → ∀ (bad : X → (G → Ω) → Prop),
    (∀ u, MeasurableSet {x | bad x u}) →
    (∀ x u v, (∀ g ∈ T, u g = v g) → (bad x u ↔ bad x v)) →
    ∀ p : ℝ, 0 ≤ p → 4 * ((T*T).card : ℝ) * p < 1 →
    (∀ (x : X) (d : ℕ) (χ : X → Fin d),
      (∑ σ : Fin d → Ω, ind (bad x (fun g => σ (χ (g • x))))) ≤
          p^2 * (Fintype.card (Fin d → Ω) : ℝ)) →
    ∃ f : X → Ω, Measurable f ∧ ∀ x, ¬bad x (fun g => f (g • x))

namespace Walk
variable {G X : Type*} [Group G] [MulAction G X]
    {S T : Finset G} {N K Q k H b : ℕ}

def potentialHit (S : Finset G) (z : X → (G → Fin k) → X)
    (ok : X → ℕ → Prop) (x : X) (u : G → Fin Q → Fin k) : G → ℕ → Prop :=
  test (fun h j => ok (h • x) j)
    (fun h _ v => fourthBad S z (h • x) (fun g => v (g*h)))
    (fun i g => u g i)

def danger (S : Finset G) (z : X → (G → Fin k) → X)
    (ok : X → ℕ → Prop) (N K : ℕ) (x : X) (u : G → Fin Q → Fin k) : Prop :=
  walk S (potentialHit S z ok x u) N 1 Q K

theorem local_walk {h : G} {s : ℕ} (hs : 1 ∈ S) {p q : G → ℕ → Prop}
    (hlocal : ∀ t ∈ S^N, ∀ j, p (t*h) j ↔ q (t*h) j) :
    walk S p N h s K ↔ walk S q N h s K := by
  induction N generalizing h s K with
  | zero => simp only [walk]
  | succ N ih =>
    rw [walk,walk]
    refine or_congr (exists_congr fun g => and_congr_right fun hg =>
      ih (h:=g*h) ?_) (and_congr_right fun _ => exists_congr fun j =>
      and_congr_right fun _ => and_congr ?_ (ih ?_))
    · intro t ht j
      simpa only [mul_assoc] using hlocal (t*g) (by rw [pow_succ]; exact mul_mem_mul ht hg) j
    · simpa only [one_mul] using hlocal 1 (one_mem_pow hs) j
    · exact fun t ht => hlocal t (pow_subset_pow_right hs (Nat.le_succ _) ht)

theorem danger_local {z : X → (G → Fin k) → X} (hs : 1 ∈ S) (ht : 1 ∈ T)
    (hz : ∀ x u v, (∀ g ∈ T, u g = v g) →
      (fourthBad S z x u ↔ fourthBad S z x v))
    (ok : X → ℕ → Prop) (x : X) (u v : G → Fin Q → Fin k)
    (huv : ∀ g ∈ domain S T N, u g = v g) :
    danger S z ok N K x u ↔ danger S z ok N K x v := by
  apply local_walk hs
  intro t ht' j
  rw [mul_one]
  refine and_congr_right fun _ => exists_congr fun _ => hz _ _ _ ?_
  intro g hg
  exact congrFun (huv (g*t) (by simpa [domain] using
    (mul_mem_mul (mul_mem_mul hg ht') ht))) _

section Borel
variable [Countable G] [MeasurableSpace X]

theorem danger_borel {z : X → (G → Fin k) → X} {ok : X → ℕ → Prop}
    (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (hz : ∀ u, MeasurableSet {x | fourthBad S z x u})
    (ho : ∀ j, MeasurableSet {x | ok x j}) (u : G → Fin Q → Fin k) :
    MeasurableSet {x | danger S z ok N K x u} := by
  apply bor S (fun x => potentialHit S z ok x u)
  intro t j
  by_cases hj : j < Q
  · simp only [potentialHit, test_iff _ _ _ _ hj]
    exact ((hm t) (ho j)).inter ((hm t) (hz _))
  · simp [potentialHit,test,hj]

end Borel

theorem danger_bound {z : X → (G → Fin k) → X} {ok : X → ℕ → Prop} [NeZero k]
    (ho : ∀ x, ((range Q).filter (ok x)).card ≤ H)
    (hz : ∀ (x : X) (d : ℕ) (χ : X → Fin d),
        (∑ σ : Fin d → Fin k, ind (fourthBad S z x (fun g => σ (χ (g • x))))) ≤
          (1 / (b : ℝ)) * (Fintype.card (Fin d → Fin k) : ℝ))
    (x : X) (d : ℕ) (χ : X → Fin d) :
    freq (fun σ : Fin d → Fin Q → Fin k =>
      danger S z ok N K x (fun g => σ (χ (g • x)))) ≤
        ((S.card : ℝ) + H)^N * (1 / (b : ℝ))^K := by
  let p : G → ℕ → (Fin d → Fin k) → Prop := fun t _ a =>
    fourthBad S z (t • x) (fun g => a (χ ((g*t) • x)))
  let E := fun σ : Fin Q → Fin d → Fin k =>
    walk S (test (fun t : G => fun j => ok (t • x) j) p σ) N 1 Q K
  have he : freq (fun σ : Fin d → Fin Q → Fin k =>
      danger S z ok N K x (fun g => σ (χ (g • x)))) = freq E := by
    apply freq_eq (Equiv.curry _ _ _ |>.symm |>.trans
      ((Equiv.arrowCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.curry _ _ _)))
    intro σ
    unfold danger E
    apply congr_hit
    intro t i hi
    rw [potentialHit,test_iff _ _ _ _ hi,test_iff _ _ _ _ hi]
    rfl
  rw [he]
  apply prob S (fun t : G => fun j => ok (t • x) j) p (fun _ => ho _) (by positivity) _
    N K Q le_rfl (1:G)
  intro t i _
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (Fin d → Fin k) : ℝ))).mpr
  simpa only [p,mul_smul] using hz (t • x) d χ


section Realize
variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X] [NeZero k]
    {C n : ℕ}

def letter (f : X → Fin Q → Fin k) (j : ℕ) (x : X) : Fin k :=
  if hj : j < Q then f x ⟨j,hj⟩ else 0

def realized (z : X → (G → Fin k) → X) (f : X → Fin Q → Fin k) (j : ℕ) (x : X) :=
  z x (fun g => letter f j (g • x))

def missed (S : Finset G) (z : X → (G → Fin k) → X) (f : X → Fin Q → Fin k)
    (ok : X → ℕ → Prop) (x : X) (j : ℕ) : Prop :=
  ok x j ∧ ∃ g ∈ S, realized z f j x ≠ realized z f j (g • x)

omit [Countable G] [StandardBorelSpace X] in
theorem realized_meas {z : X → (G → Fin k) → X} {f : X → Fin Q → Fin k}
    (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (hMz : Measurable (fun p : X × (G → Fin k) => z p.1 p.2))
    (hf : Measurable f) (j : ℕ) :
    Measurable (realized z f j) := by
  have hl : Measurable (letter f j) := by
    unfold letter
    by_cases hj : j < Q
    · simp only [dif_pos hj]
      exact (measurable_pi_apply (⟨j,hj⟩ : Fin Q)).comp hf
    · simp only [dif_neg hj]; exact measurable_const
  exact hMz.comp (measurable_id.prodMk (Measurable.of_eval fun g => hl.comp (hm g)))

theorem missed_meas {z : X → (G → Fin k) → X} {f : X → Fin Q → Fin k}
    {ok : X → ℕ → Prop} (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (hz : ∀ j, Measurable (realized z f j))
    (ho : ∀ j, MeasurableSet {y | ok y j}) (j : ℕ) :
    MeasurableSet {y | missed S z f ok y j} := by
  refine (ho j).inter (ex fun g => ?_)
  exact (const _).inter (measurableSet_eq_fun (hz j) ((hz j).comp (hm g))).compl

omit [MeasurableSpace X] [StandardBorelSpace X] [Countable G] in
theorem no_walk {z : X → (G → Fin k) → X} {f : X → Fin Q → Fin k}
    {ok : X → ℕ → Prop}
    (ha : ∀ x, ¬danger S z ok N K x (fun g => f (g • x))) (x : X) :
    ¬ walk S (missed S z f ok) N x Q K := by
  have h : danger S z ok N K x (fun g => f (g • x)) ↔
      walk S (missed S z f ok) N ((1:G) • x) Q K := by
    apply map_iff (fun g : G => g • x) (missed S z f ok)
    · exact fun g h => mul_smul g h x
    · intro t j hj
      rw [potentialHit,test_iff _ _ _ _ hj]
      simp only [fourthBad, missed, realized, letter, dif_pos hj, mul_smul]
  rw [one_smul] at h
  exact mt h.mpr (ha x)

/-- Put the auxiliary column first. A small increment rules out a
failure both of the fixed columns and of this new column at once. -/
theorem assemble {z : X → (G → Fin k) → X} {f : X → Fin Q → Fin k}
    {ok : X → ℕ → Prop} {D : Finset G} {y : ℕ → Fin C → X → X}
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : SymmMoves S)
    (hy : ∀ j c, Measurable (y j c)) (hdy : ∀ j c x, Adj D x (y j c x))
    (ho : ∀ j, MeasurableSet {x | ok x j})
    (hpad : ∀ x j, j < Q → ¬ ok x j → ∃ c, ∀ t, Adj S x t → y j c x = y j c t)
    (hMz : Measurable (fun p : X × (G → Fin k) => z p.1 p.2))
    (hdz : ∀ x u, Adj T x (z x u)) (hf : Measurable f)
    (ha : ∀ x, ¬danger S z ok (K*(2^(n+6)+1)) K x (fun g => f (g • x))) :
    Nonempty (Row S X (C+1) n K Q) := by
  have hme := realized_meas hm hMz hf
  obtain ⟨F, hF, h0, hB, hI, hS, hH⟩ :=
    real_potential hm hs (missed_meas hm hme ho) (by positivity) (no_walk ha)
  let center : ℕ → Fin (C+1) → X → X := fun j => Fin.cons (realized z f j) (y j)
  refine ⟨⟨T ∪ D, center, F, ?_, ?_, hF, h0, hB, hI, ?_, ?_⟩⟩
  · intro j c
    refine Fin.cases ?_ (fun i => ?_) c
    · simpa only [center,Fin.cons_zero] using hme j
    · simpa only [center,Fin.cons_succ] using hy j i
  · intro j c
    refine Fin.cases ?_ (fun i => ?_) c
    · intro x
      simp only [center,Fin.cons_zero,realized]
      obtain ⟨g,hg,he⟩ := hdz x (fun g => letter f j (g • x))
      exact ⟨g,mem_union_left _ hg,he⟩
    · intro x
      simp only [center,Fin.cons_succ]
      obtain ⟨g,hg,he⟩ := hdy j i x
      exact ⟨g,mem_union_right _ hg,he⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hS
  · intro x j hj hlt
    by_cases h : ok x j
    · refine ⟨0, ?_⟩
      simp only [center, Fin.cons_zero]
      rintro t ⟨g,hg,rfl⟩
      by_contra ne
      exact hlt.not_ge (hH x j hj ⟨h,g,hg,ne⟩)
    · obtain ⟨i,hi⟩ := hpad x j hj h
      exact ⟨i.succ, by simpa only [center, Fin.cons_succ] using hi⟩

end Realize
end Walk

theorem avoidance_of_amenable {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X) :
    Avoidance G X := by
  intro Ω _ _ _ T hs bad hb hloc p hp htp hprob
  exact borel_local_lemma hm ha T hs bad hb hloc p hp htp fun x d χ _ _ => hprob x d χ

open Walk

/-- All error and mesh parameters used to choose K are fixed before Q.
The variable at each site is a whole vector of Q letters. -/
theorem row_supply {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] {C : ℕ}
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X)
    (fixed : ∀ S : Finset G, SymmMoves S → ∃ H : ℕ, FixedRows S X C H) :
    RowSupply G X (C+1) := by
  intro n S hs
  obtain ⟨H, hH⟩ := fixed S hs
  let A := 2 ^ (n+6)
  obtain ⟨b, hb, hchoice⟩ := choose_error S A H
  obtain ⟨T,k,hk,z,ht,_,hMz,hdz,_,hbor,hloc,hprob⟩ := fourth_rule hm ha S hs b hb
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨K, _, p, hp, hsmall, hpow⟩ := hchoice T
  refine ⟨K, fun Q => ?_⟩
  obtain ⟨D,y,ok,hy,hdy,ho,hnum,hpad⟩ := hH Q
  let N := K*(A+1)
  have hfreq (x : X) (d : ℕ) (χ : X → Fin d) :
      (∑ σ : Fin d → Fin Q → Fin k, ind (danger S z ok N K x (fun g => σ (χ (g • x))))) ≤
        p^2 * (Fintype.card (Fin d → Fin Q → Fin k) : ℝ) := by
    rw [freq_raw]
    exact mul_le_mul_of_nonneg_right ((danger_bound hnum hprob x d χ).trans hpow)
      (by positivity)
  obtain ⟨f,hf,hfree⟩ :=
    avoidance_of_amenable hm ha (domain S T N) (sym_domain hs ht N)
      (danger (Q:=Q) S z ok N K) (danger_borel hm hbor ho)
      (danger_local hs.1 ht.1 hloc ok) p hp hsmall hfreq
  exact assemble hm hs hy hdy ho hpad hMz hdz hf hfree

end Weiss
