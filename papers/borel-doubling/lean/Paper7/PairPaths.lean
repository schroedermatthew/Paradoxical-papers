import Paper7.PairPacking

/-!
# Paper 7, §8.1. Subdividing packing moves into generators

Replace each long move i by a path of d+1 letters, allowing identity padding.
At a point x choose the largest pair (source rank, path offset) among all paths
currently passing through x. At the next point either the same path continues at
a larger offset, or the endpoint launches its own path at a larger source rank.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {I J X : Type*} {g : I → X ≃ X} {s : J → X ≃ X} {d : ℕ}

structure Paths (g : I → X ≃ X) (s : J → X ≃ X) (d : ℕ) where
  loc : I → ℕ → X ≃ X
  letter : I → ℕ → J
  zero : ∀ i x, loc i 0 x = x
  advance : ∀ i t, t ≤ d → ∀ x, loc i (t+1) x = s (letter i t) (loc i t x)
  last : ∀ i x, loc i (d+1) x = g i x

namespace Paths

abbrev Pos (I : Type*) (d : ℕ) := I × Fin (d+1)
abbrev Table (I : Type*) (d : ℕ) := I × (Pos I d → I × ℕ)

def score (z : Table I d) (u : Pos I d) : ℕ :=
  if (z.2 u).1 = u.1 then (d + 1) * (z.2 u).2 + u.2.val + 1 else 0

variable [Fintype I]

theorem peak_exists (z : Table I d) : ∃ u, ∀ v, score z v ≤ score z u := by
  obtain ⟨u, _, h⟩ := Finset.univ.exists_max_image (score z) ⟨(z.1,0), Finset.mem_univ _⟩
  exact ⟨u, fun v => h v (Finset.mem_univ _)⟩

def peak (z : Table I d) : Pos I d := (peak_exists z).choose

variable (P : Paths g s d) (a : X → I) (r : X → ℕ)

def source (x : X) (u : Pos I d) : X := (P.loc u.1 u.2.val).symm x

def data (x : X) : Table I d := (a x, fun u => (a (P.source x u), r (P.source x u)))

def height (x : X) : ℕ := score (P.data a r x) (peak (P.data a r x))

def next (z : Table I d) := P.letter (peak z).1 (peak z).2.val

def arrow (x : X) : J := P.next (P.data a r x)

theorem le_height (y : X) (t : Fin (d+1)) :
    (d+1) * r y + t.val + 1 ≤ P.height a r (P.loc (a y) t.val y) := by
  have h := (peak_exists (P.data a r (P.loc (a y) t.val y))).choose_spec (a y,t)
  apply le_trans _ h
  simp [score, data, source]

theorem launch_height (x : X) : (d+1) * r x + 1 ≤ P.height a r x := by
  simpa [P.zero] using P.le_height a r x 0

theorem increases (hr : ∀ x, r x < r (parent g a x)) (x : X) :
    P.height a r x < P.height a r (parent s (P.arrow a r) x) := by
  let u := peak (P.data a r x)
  let y := P.source x u
  have hs : P.height a r x =
      if a y = u.1 then (d+1) * r y + u.2.val + 1 else 0 := rfl
  have ha : a y = u.1 := by
    by_contra h
    rw [ite_eq_right h] at hs
    have h0 := P.launch_height a r x
    omega
  rw [ite_eq_left ha] at hs
  have e : parent s (P.arrow a r) x = P.loc (a y) (u.2.val + 1) y := by
    rw [ha, P.advance _ _ (Nat.le_of_lt_succ u.2.isLt)]
    change s (P.letter u.1 u.2.val) x = _
    simp [y, source]
  rw [hs, e]
  by_cases ht : u.2.val + 1 < d+1
  · have h := P.le_height a r y ⟨u.2.val + 1,ht⟩
    exact Nat.lt_of_succ_le (by simpa [Nat.add_assoc] using h)
  · have hl : u.2.val + 1 = d+1 := by omega
    rw [hl, P.last]
    have h := P.launch_height a r (parent g a y)
    have hb := Nat.mul_le_mul_left (d+1) (show r y + 1 ≤ r (parent g a y) from hr y)
    rw [Nat.mul_add, Nat.mul_one] at hb
    change _ < P.height a r (parent g a y)
    omega

variable [Fintype J] [LinearOrder J]

theorem match_borel [MeasurableSpace X]
    (hp : ∀ i t, Measurable (P.loc i t).symm) (hf : ∀ i, Measurable (s i))
    (hb : ∀ i, Measurable (s i).symm) (ha : BorelChoice a) (hr : BorelChoice r)
    (hi : ∀ x, r x < r (parent g a x)) :
    ∃ w : X → Word J, BorelChoice w ∧ Measurable (fun x => eval s (w x) x) ∧
      Function.Involutive (fun x => eval s (w x) x) ∧ ∀ x, eval s (w x) x ≠ x := by
  have h : BorelChoice (P.data a r) :=
    ha.prod (borel_table (fun x u => (a (P.source x u),r (P.source x u)))
      (fun u => (ha.prod hr).pre (hp u.1 u.2.val)))
  exact pairing_borel s hf hb _ (h.comp P.next) _ (P.increases a r hi)

theorem match_baire_one [TopologicalSpace X]
    (hp : ∀ i t, Continuous (P.loc i t).symm) (hf : ∀ i, Continuous (s i))
    (hb : ∀ i, Continuous (s i).symm) (b : ℕ → X → I × ℕ)
    (hl : ∀ n, IsLocallyConstant (b n)) (he : ∀ x, ∀ᶠ n in atTop, b n x = (a x,r x))
    (hi : ∀ x, r x < r (parent g a x)) :
    ∃ w : X → Word J, (∃ u : ℕ → X → Word J, (∀ n, IsLocallyConstant (u n)) ∧
        ∀ x, ∀ᶠ n in atTop, u n x = w x) ∧
      Function.Involutive (fun x => eval s (w x) x) ∧ ∀ x, eval s (w x) x ≠ x := by
  let v : ℕ → X → Table I d := fun n x => ((b n x).1, fun u => b n (P.source x u))
  have hv : ∀ n, IsLocallyConstant (v n) := fun n =>
    ((hl n).comp Prod.fst).prodMk (local_table (fun x u => b n (P.source x u))
      (fun u => (hl n).comp_continuous (hp u.1 u.2.val)))
  apply pairing_baire_one s hf hb _ _ (P.increases a r hi)
    (fun n => P.next ∘ v n) (fun n => (hv n).comp P.next)
  intro x
  filter_upwards [he x, eventually_all.mpr (fun u => he (P.source x u))] with n h0 h1
  have e : v n x = P.data a r x := Prod.ext (congrArg (Prod.fst (β := ℕ)) h0) (funext h1)
  exact congrArg P.next e

end Paths
end Paper7.Pairing

