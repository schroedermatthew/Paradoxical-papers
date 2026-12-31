import ExceptionalSets.Collision

/-! # §3. Residue counting along the prefixes of a returning translation -/

noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}

/-- Number of precision-s residues represented in Y. -/
def count (s : ℕ) (Y : Set ℤ_[p]) : ℕ :=
  Fintype.card (PadicInt.toZModPow s '' Y)

theorem prefix_count {Y : Set ℤ_[p]} (b : Blocks T Y) {s : ℕ} (pos : 1 ≤ s)
    (w : Path T) {δ : ℤ_[p]} (ret : w.returns s δ) :
    p^s ≤ (w.len+1)*count s Y := by
  let π := (PadicInt.toZModPow s : ℤ_[p] →+* ZMod (p^s))
  let z (t : ZMod (p^s)) : ℤ_[p] := t.val
  have inv (t) : π (z t) = t := by simp [π,z]
  let I := Fin (w.len+1)
  let f (i : I) (x : ZMod (p^s)) := π (w.atTime i (z x))
  have inj (i : I) : Function.Injective (f i) := by
    intro x y h
    have e : w.atTime i (z x) ∈ ball s (w.atTime i (z y)) := h
    rw [ball_closed,Metric.mem_closedBall,(w.metric i (Nat.le_of_lt_succ i.prop)).dist_eq,
      ← Metric.mem_closedBall,← ball_closed] at e
    exact (inv x).symm.trans ((show π (z x) = π (z y) from e).trans (inv y))
  have cover (x) : ∃ i, f i x ∈ π '' Y := by
    obtain ⟨y,hy,t⟩ := b s pos w δ ret (z x)
    obtain ⟨i,h⟩ := mem_iUnion.mp t
    exact ⟨i,y,hy,h⟩
  choose i act using cover
  let g (x) : I × (π '' Y) := (i x,⟨f (i x) x,act x⟩)
  have gg : Function.Injective g := by
    intro x y h
    have e : i x = i y := congrArg Prod.fst h
    have d : f (i x) x = f (i y) y := congrArg (fun u => u.2.val) h
    rw [e] at d
    exact inj _ d
  have a := Fintype.card_le_of_injective g gg
  rw [ZMod.card,Fintype.card_prod,Fintype.card_fin] at a
  exact a

/-- Lemma 4 after the binary independence choice. This gives the exact
finite estimate, before absorbing the ceiling and prefix into a constant. -/
theorem lemma4_bound {u β : ℤ_[p]ˣ} {b : ℤ_[p]} {h : ℕ} (a : Independent β h)
    {Y : Set ℤ_[p]} (bl : Blocks (normalized u β b) Y) {s : ℕ} (pos : 1 ≤ s) :
    p^s ≤ (2*((2*h+1)*(⌊(s : ℝ) * Real.logb 2 p⌋₊+1))+1)*count s Y := by
  let n := ⌊(s : ℝ) * Real.logb 2 p⌋₊+1
  have many : p^s < 2^n := by
    have g := Nat.lt_floor_add_one ((s : ℝ) * Real.logb 2 p)
    have b : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    have e : Real.logb 2 ((p : ℝ)^s) < (n : ℝ) := by
      rw [Real.logb_pow]
      simpa only [n,Nat.cast_add,Nat.cast_one] using g
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),Real.rpow_natCast] at e
    exact_mod_cast e
  obtain ⟨w,hw,δ,ret⟩ := collision u β b a many
  exact (prefix_count bl pos w ret).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hw))

end ExceptionalSets
