import ExceptionalSets.Repeat
import Mathlib.Tactic.Ring

/-! §2. The two return words and the normalized unit parameters. -/
noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

/-- Pass to a power fixing every precision-t residue as well as the first two digits. -/
theorem congruent_power (a : ℤ_[p]ˣ) (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (a^m).val ∈ ball (max t 2) 1 := by
  let R := ZMod (p^(max t 2))
  let φ := PadicInt.toZModPow (p := p) (max t 2)
  let ψ := Units.map φ.toMonoidHom
  let m := Fintype.card Rˣ
  have h : ψ (a^m) = 1 := by rw [map_pow]; exact pow_card_eq_one
  refine ⟨m,Fintype.card_pos,?_⟩
  change φ (a^m).val = φ 1
  rw [map_one]
  exact congrArg Units.val h

/-- A translation of valuation t reaches any specified finer residue in its ball. -/
theorem correction {δ y x : ℤ_[p]} (ne : δ ≠ 0) (e : x ∈ ball δ.valuation y)
    (d : ℕ) : ∃ n : ℕ, y + n * δ ∈ ball d x := by
  obtain ⟨z,hz⟩ := (residue _ _ _).mp e
  let r := z * ((PadicInt.unitCoeff ne)⁻¹).val
  have hr : r * δ = x-y := by
    calc
      _ = r * ((PadicInt.unitCoeff ne).val * (p:ℤ_[p])^δ.valuation) :=
        congrArg (r * ·) (PadicInt.unitCoeff_spec ne)
      _ = _ := by rw [← mul_assoc,show r * _ = z by simp [r,mul_assoc],mul_comm,hz]
  let n := (PadicInt.toZModPow d r).val
  have hn : PadicInt.toZModPow d (n : ℤ_[p]) = PadicInt.toZModPow d r := by simp [n]
  refine ⟨n,?_⟩
  change PadicInt.toZModPow d (y + (n:ℤ_[p]) * δ) = _
  rw [map_add,map_mul,hn,← map_mul,hr,← map_add,add_sub_cancel]

structure Returns (a : ℤ_[p]ˣ) (L : Set ℤ_[p]) where
  c : ℤ_[p]
  d : ℕ
  u : ℤ_[p]ˣ
  β : ℤ_[p]ˣ
  b : ℤ_[p]
  order : ∀ n : ℕ, 0 < n → β^n ≠ 1
  near : β.val ∈ ball 2 1
  W : Bool → Path (generators a)
  safe : ∀ i, (W i).Safe (ball d c) L
  act : ∀ i y, (W i).atTime (W i).len (chart c d y) = chart c d (normalized u β b i y)

theorem return_words {a : ℤ_[p]ˣ} (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1)
    {L : Set ℤ_[p]} (cl : IsClosed L) (thin : IsNowhereDense L)
    (fail : ¬ Blocks (generators a) L) : Nonempty (Returns a L) := by
  unfold Blocks at fail
  push Not at fail
  obtain ⟨k,_,g,δ,ret,x,miss⟩ := fail
  let t := δ.valuation
  have kt : k ≤ t := by
    apply (PadicInt.mem_span_pow_iff_le_valuation δ ret.1 k).mp
    rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,ret.2.1]
  have safe : g.Safe (ball t x) L :=
    fun y hy _ hi h => (Set.not_nonempty_iff_eq_empty.mpr miss) ⟨_,h,g.in_trace (coarser kt hy) hi⟩
  have fix : MapsTo (· + δ) (ball t x) (ball t x) := by
    have eq : PadicInt.toZModPow t δ = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation δ ret.1]
    intro y hy
    change PadicInt.toZModPow t (y+δ) = _
    rw [map_add,eq,add_zero]
    exact hy
  obtain ⟨m,hm,em⟩ := congruent_power a t
  let β := a^m
  obtain ⟨e,he⟩ := Path.dilation a m
  have ep (z : ℤ_[p]) : β.val * z ∈ ball t z := by
    have h : PadicInt.toZModPow t β.val = PadicInt.toZModPow t 1 :=
      coarser (le_max_left _ _) em
    change PadicInt.toZModPow t (β.val*z) = _
    rw [map_mul,h,map_one,one_mul]
  obtain ⟨c,hc,d,td,se⟩ := e.avoid t x cl thin
  have sub : ball d c ⊆ ball t x := by
    rw [← same_ball hc]
    exact fun _ => coarser td
  have ee : MapsTo (e.atTime e.len) (ball d c) (ball t x) := by
    intro z hz
    rw [he,← same_ball (sub hz)]
    exact ep z
  obtain ⟨A,sA,aA⟩ := Path.translations safe ret.2.2 fix (p^(d-t))
  have ec : c ∈ ball t (β.val*c) := Eq.symm (show PadicInt.toZModPow t (β.val*c) = _ from ep c)
  obtain ⟨n,hn⟩ := correction ret.1 ec d
  obtain ⟨v,sv,ev⟩ := Path.translations safe ret.2.2 fix n
  obtain ⟨b,hb⟩ := chart_onto hn
  let u := PadicInt.unitCoeff ret.1
  let W (i : Bool) := if i then e.join v else A
  refine ⟨⟨c,d,u,β,b,fun j hj => ?_,coarser (le_max_right _ _) em,W,?_,?_⟩⟩
  · unfold β
    rw [← pow_mul]
    exact ord _ (Nat.mul_pos hm hj)
  · rintro (_|_)
    · exact sA.mono sub
    · exact se.join sv ee
  · rintro (_|_) y
    · change A.atTime A.len _ = _
      have dδ : ((p^(d-t) : ℕ) : ℤ_[p])*δ = (p:ℤ_[p])^d * u.val := by
        rw [Nat.cast_pow,PadicInt.unitCoeff_spec ret.1,mul_left_comm,← pow_add,
          show d-t+δ.valuation = d from Nat.sub_add_cancel td,mul_comm]
      rw [aA,dδ]
      simp [chart,normalized,affine,mul_add,add_assoc]
    · change (e.join v).atTime (e.join v).len _ = _
      rw [Path.join_end,ev,he]
      change β.val * (c + (p:ℤ_[p])^d*y) + n*δ = c + (p:ℤ_[p])^d * (β.val*y+b)
      unfold chart at hb
      calc
        _ = (β.val*c + n*δ) + (p:ℤ_[p])^d*(β.val*y) := by ring
        _ = _ := by rw [← hb]; ring

end ExceptionalSets
