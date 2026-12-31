import ExceptionalSets.Chart

/-! §2. Iteration of paths that miss the deleted part of the blocker. -/
open Set Filter Topology
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {D L : Set ℤ_[p]}

namespace Path

def Safe (w : Path T) (D L : Set ℤ_[p]) :=
  ∀ x ∈ D, ∀ i, i ≤ w.len → w.atTime i x ∉ L

theorem join_prefix (w v : Path T) (i : ℕ) (hi : i ≤ (w.join v).len) :
    (∃ j ≤ w.len, (w.join v).atTime i = w.atTime j) ∨
    (∃ j ≤ v.len, (w.join v).atTime i = (w.atTime w.len).trans (v.atTime j)) := by
  change i ≤ w.len + v.len at hi
  by_cases h : i ≤ w.len
  · exact Or.inl ⟨i,h,ite_eq_left h⟩
  exact Or.inr ⟨i-w.len,by omega,ite_eq_right h⟩

theorem Safe.join {w v : Path T} {U : Set ℤ_[p]} (s : Safe w D L) (t : Safe v U L)
    (sub : MapsTo (w.atTime w.len) D U) : Safe (w.join v) D L := by
  intro x hx i hi
  rcases w.join_prefix v i hi with ⟨j,hj,e⟩|⟨j,hj,e⟩
  · rw [e]; exact s x hx j hj
  · rw [e]; exact t _ (sub hx) j hj

theorem Safe.mono {w : Path T} {U : Set ℤ_[p]} (s : Safe w D L) (h : U ⊆ D) :
    Safe w U L := fun x hx => s x (h hx)

theorem translations {w : Path T} (s : Safe w D L)
    {δ : ℤ_[p]} (endw : ∀ x, w.atTime w.len x = x + δ) (pres : MapsTo (· + δ) D D)
    (n : ℕ) : ∃ v : Path T, Safe v D L ∧ ∀ x, v.atTime v.len x = x + n * δ := by
  induction n with
  | zero =>
    refine ⟨nil T,fun x hx i _ => ?_,fun x => by simp [nil]⟩
    have h := s x hx 0 (Nat.zero_le _)
    rw [w.start] at h
    exact h
  | succ n ih =>
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨w.join v,s.join hv (by intro x hx; rw [endw]; exact pres hx),fun x => ?_⟩
    rw [join_end,ev,endw,Nat.cast_succ,add_mul,one_mul,add_assoc,add_comm δ]

theorem dilation (a : ℤ_[p]ˣ) (m : ℕ) :
    ∃ w : Path (generators a), ∀ x, w.atTime w.len x = (a^m).val * x := by
  induction m with
  | zero => exact ⟨nil _,fun x => by simp [nil]⟩
  | succ m ih =>
    obtain ⟨w,e⟩ := ih
    let v : Path (generators a) := single false (affine_iso a 0)
    refine ⟨w.join v,fun x => ?_⟩
    rw [join_end,e,pow_succ']
    change generators a false _ = _
    rw [(generators_apply _ _).1,← mul_assoc]
    rfl

/-- Avoid every prefix at once, then shrink inside their common open set. -/
theorem avoid (w : Path T) (t : ℕ) (x : ℤ_[p]) (cl : IsClosed L)
    (thin : IsNowhereDense L) :
    ∃ c ∈ ball t x, ∃ d ≥ t, Safe w (ball d c) L := by
  let f (i : Fin (w.len+1)) := w.atTime i
  obtain ⟨c,hc,h⟩ := avoid_all (ball_open t x) ⟨x,rfl⟩
    (P := fun y => y ∉ L) thin.isMeagre f
  have ev : ∀ᶠ y in 𝓝 c, ∀ i, f i y ∉ L := eventually_all.mpr fun i =>
    (f i).continuous.continuousAt (cl.isOpen_compl.mem_nhds (h i))
  obtain ⟨d,sub⟩ := ball_basis ev
  exact ⟨c,hc,t+d,Nat.le_add_right _ _,fun _ hy i hi =>
    sub (coarser (Nat.le_add_left d t) hy) ⟨i,Nat.lt_succ_of_le hi⟩⟩

end Path
end ExceptionalSets
