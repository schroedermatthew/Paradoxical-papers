import ExceptionalSets.Transfer
import Mathlib.Tactic.FieldSimp

/-! §3. Local count and the lower box conclusion in Theorem 1. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]ˣ} {K : Set ℤ_[p]}

def LocalBound (S : Set ℤ_[p]) := ∃ c : ℝ, 0 < c ∧
  ∀ᶠ s : ℕ in atTop, c*(p:ℝ)^s / s ≤ count s S

theorem local_count (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) (comp : IsCompact K)
    (thin : IsNowhereDense K) (min : Minimal (generators a) K)
    {r : ℕ} {x : ℤ_[p]} (meet : (K ∩ ball r x).Nonempty) :
    LocalBound (K ∩ ball r x) := by
  obtain ⟨z,d,V,u,β,b,fin,iso,inf,_,_,bl⟩ := lemma3 ord comp thin min meet
  obtain ⟨c,pos,bound⟩ := lemma4 u β b inf
  let v : ℝ := (Nat.card V : ℝ)+1
  have vp : 0 < v := by unfold v; positivity
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨c / ((p:ℝ)^d*v),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (d+1)] with m hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ m by omega)
  have hs : 1 ≤ s := by omega
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  let S := K ∩ ball r x
  have trans : (count s (pull z d V S):ℝ) ≤ Nat.card V * (count (d+s) S:ℝ) := by
    exact_mod_cast pull_count z d s fin iso S
  calc
    _ = c*(p:ℝ)^s / ((d:ℝ)+s) / v := by
      rw [pow_add,Nat.cast_add]
      field_simp
    _ ≤ c*(p:ℝ)^s / s / v := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) sp (le_add_of_nonneg_left (by positivity))) vp.le
    _ ≤ _ := by
      rw [div_le_iff₀ vp,mul_comm _ v]
      exact (bound _ bl s hs).trans (trans.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))

def box (S : Set ℤ_[p]) (s : ℕ) := Real.logb p (count s S) / s

theorem box_limit {S : Set ℤ_[p]} (bound : LocalBound S) :
    Tendsto (box S) atTop (𝓝 1) := by
  obtain ⟨c,hc,h⟩ := bound
  have p1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have pp : 0 < (p:ℝ) := zero_lt_one.trans p1
  have lp : Real.logb p p = 1 := div_self (Real.log_pos p1).ne'
  have nat : Tendsto (fun s : ℕ => (s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t : Tendsto (fun s : ℕ => Real.logb p s / (s:ℝ)) atTop (𝓝 0) := by
    have u := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nat).div_const (Real.log p)
    simpa only [Function.comp_def,Real.logb,div_right_comm,id_eq,zero_div] using u
  have u : Tendsto (fun s : ℕ => Real.logb p c / (s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop nat
  have lo : Tendsto (fun s : ℕ => Real.logb p c / (s:ℝ) + 1 - Real.logb p s / (s:ℝ))
      atTop (𝓝 1) := by simpa using (u.add_const 1).sub t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [h,eventually_gt_atTop 0] with s hs pos
    have sp : 0 < (s:ℝ) := by exact_mod_cast pos
    have g := Real.logb_le_logb_of_le p1 (by positivity) hs
    rw [Real.logb_div (by positivity) sp.ne',Real.logb_mul hc.ne' (by positivity),
      Real.logb_pow,lp,mul_one] at g
    have k := div_le_div_of_nonneg_right g sp.le
    rw [sub_div,add_div,div_self sp.ne'] at k
    exact k
  · filter_upwards [h,eventually_gt_atTop 0] with s hs pos
    have sp : 0 < (s:ℝ) := by exact_mod_cast pos
    have upper : count s S ≤ p^s := by
      have res := Fintype.card_le_of_injective
        (fun i : PadicInt.toZModPow s '' S => i.val) Subtype.val_injective
      rw [ZMod.card] at res
      exact res
    have g := Real.logb_le_logb_of_le p1 (lt_of_lt_of_le (by positivity) hs)
      (show (count s S:ℝ) ≤ (p:ℝ)^s by exact_mod_cast upper)
    rw [Real.logb_pow,lp,mul_one] at g
    exact (div_le_iff₀ sp).mpr (by rw [one_mul]; exact g)

theorem LocalBound.mono {S U : Set ℤ_[p]} (h : LocalBound S) (sub : S ⊆ U) :
    LocalBound U := by
  obtain ⟨c,hc,ev⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [ev] with s hs
  apply hs.trans
  exact_mod_cast (show count s S ≤ count s U from Fintype.card_le_of_injective
    (Set.inclusion (image_mono (f := PadicInt.toZModPow s) sub)) (Set.inclusion_injective _))

/-- (1) and the box limit, simultaneously for every relatively open patch.
The full limit implies the stated lower limit. -/
theorem theorem1_count {X : Set ℤ_[p]} (H : Exhaustion (generators a) X)
    (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    IsClosed H.stages.F ∧ IsNowhereDense H.stages.F ∧
      ∃ K ⊆ H.stages.F, K.Nonempty ∧ IsCompact K ∧ Minimal (generators a) K ∧
        ∀ O, IsOpen O → (K ∩ O).Nonempty →
          LocalBound (K ∩ O) ∧ Tendsto (box (K ∩ O)) atTop (𝓝 1) := by
  obtain ⟨cl,thin,K,sub,ne,comp,min⟩ := theorem1_core H
  refine ⟨cl,thin,K,sub,ne,comp,min,?_⟩
  rintro O op ⟨x,hx,ho⟩
  obtain ⟨d,inside⟩ := ball_basis (op.mem_nhds ho)
  have b := local_count ord comp (thin.mono sub) min
    (x := x) (r := d) ⟨x,hx,rfl⟩
  have h := b.mono (inter_subset_inter_right K inside)
  exact ⟨h,box_limit h⟩

end ExceptionalSets
