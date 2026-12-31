import Paper7.PairPaths

/-!
# Paper 7, Theorem B(a) conditional on a finite packing

A finite symmetric generating alphabet is presented with the identity added
for padding, and with each group element a product of its letters. The proof
works for arbitrary group actions with the indicated regularity.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {I J G X : Type*} [Group G] [MulAction G X]

/-- A product may be padded on the right by identity steps. -/
theorem padded_product (s : J → G) (j : J) (hj : s j = 1)
    (l : List J) (m : ℕ) (hm : l.length ≤ m) :
    ∃ (p : ℕ → G) (f : ℕ → J), p 0 = 1 ∧
      (∀ t, t < m → p (t+1) = s (f t) * p t) ∧ p m = (l.map s).prod := by
  induction l generalizing m with
  | nil => exact ⟨fun _ => 1, fun _ => j, rfl, fun _ _ => by simp [hj], rfl⟩
  | cons i l ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      obtain ⟨p, f, h0, h1, h2⟩ := ih m (Nat.le_of_succ_le_succ hm)
      refine ⟨fun t => if t = m+1 then s i * p m else p t,
        fun t => if t = m then i else f t, by simp [h0], ?_, by simp [h2]⟩
      intro t ht
      by_cases h : t = m
      · subst t
        simp
      · simp [h, show t ≠ m+1 by omega, h1 t (by omega)]

theorem paths_of_generators [Fintype I] (s : J → G) (j : J) (hj : s j = 1)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u) (v : I → G) :
    ∃ (d : ℕ) (P : Paths (moves v (X := X)) (moves s) d) (p : I → ℕ → G),
      ∀ i t, (P.loc i t).symm = MulAction.toPerm ((p i t)⁻¹) := by
  choose l hl using (fun i => hgen (v i))
  let d := Finset.univ.sup fun i => (l i).length
  have hlen : ∀ i, (l i).length ≤ d + 1 :=
    fun i => Nat.le_succ_of_le (Finset.le_sup (f := fun i => (l i).length) (Finset.mem_univ i))
  choose p f h0 h1 h2 using (fun i => padded_product s j hj (l i) (d+1) (hlen i))
  let P : Paths (moves v (X := X)) (moves s) d :=
    { loc := fun i t => MulAction.toPerm (p i t)
      letter := f
      zero := fun i x => by simp [h0]
      advance := fun i t ht x => by
        simp [h1 i t (Nat.lt_succ_of_le ht), moves, mul_smul]
      last := fun i x => by simp [h2, hl, moves] }
  exact ⟨d, P, p, fun _ _ => Equiv.ext (fun _ => rfl)⟩

namespace Launch

variable {g : I → X ≃ X} (L : Launch g J) [Fintype J]

def time : ℕ → X → ℕ
  | 0, _ => 0
  | n+1, x => if (L.arrivals (n+1) x).Nonempty then n+1 else time n x

theorem time_eq (x : X) {n : ℕ} (hn : L.rank x ≤ n) : L.time n x = L.rank x := by
  induction n with
  | zero => rw [time]; omega
  | succ n ih =>
    rw [time]
    split
    · rename_i h
      exact le_antisymm ((L.latest x).2 _ h) hn
    · rename_i h
      have ne : L.rank x ≠ n+1 := fun he => h (he ▸ (L.latest x).1)
      exact ih (by omega)

theorem time_local [Fintype I] [TopologicalSpace X] (hg : ∀ i, Continuous (g i).symm)
    (hd : IsLocallyConstant L.d) (n : ℕ) : IsLocallyConstant (L.time n) := by
  induction n with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Eventually.of_forall fun _ => rfl
  | succ n ih =>
    exact ((L.arrivals_local hg hd (n+1)).prodMk ih).comp fun p =>
      if p.1.Nonempty then n+1 else p.2

end Launch

variable [Fintype J] [LinearOrder J] {n : ℕ}

/-- §8.1–8.2. A Borel (n+1)-into-n packing implies pairing in the square of
the graph of any finite generating alphabet, with identity for padding. -/
theorem theoremB_a_of_packs [MeasurableSpace X]
    (s : J → G) (j : J) (hj : s j = 1)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) (h : Packs G X (n+1) n) :
    ∃ w : X → Word J, BorelChoice w ∧ Measurable (fun x => eval (moves s) (w x) x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨l, hf, hm, hi⟩ := h
  let := hf.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  let L := fromPacking l e hi
  obtain ⟨d, P, p, hp⟩ := paths_of_generators (X := X) s j hj hgen (labels l e)
  have hb : ∀ i, Measurable (moves (labels l e) i (X := X)).symm :=
    fun i => hg (labels l e i)⁻¹
  exact P.match_borel L.arrow L.rank (fun i t => by rw [hp]; exact hg _)
    (fun i => hg (s i)) (fun i => hg (s i)⁻¹)
    (L.arrow_borel hb (packet_borel l e hm)) (L.rank_borel hb (packet_borel l e hm))
    L.strictly_increases

/-- §8.1–8.2. From a clopen equivalence the words can be selected as a
pointwise limit of locally constant choices in the same generating alphabet. -/
theorem theoremB_a_of_clopen [TopologicalSpace X]
    (s : J → G) (j : J) (hj : s j = 1)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Continuous (fun x : X => u • x)) (h : ClopenEquiv G X (n+1) n) :
    ∃ w : X → Word J, (∃ v : ℕ → X → Word J, (∀ m, IsLocallyConstant (v m)) ∧
        ∀ x, ∀ᶠ m in atTop, v m x = w x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨l, hf, hm, hi⟩ := h
  let := hf.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  let L := fromPacking l e hi.1
  obtain ⟨d, P, p, hp⟩ := paths_of_generators (X := X) s j hj hgen (labels l e)
  have hb : ∀ i, Continuous (moves (labels l e) i (X := X)).symm :=
    fun i => hg (labels l e i)⁻¹
  have hd : IsLocallyConstant L.d := packet_local l e hm
  refine P.match_baire_one L.arrow L.rank (fun i t => by rw [hp]; exact hg _)
    (fun i => hg (s i)) (fun i => hg (s i)⁻¹)
    (fun m x => (L.guess m x, L.time m x))
    (fun m => (L.guess_local hb hd m).prodMk (L.time_local hb hd m)) ?_ L.strictly_increases
  intro x
  filter_upwards [L.stabilizes x, eventually_ge_atTop (L.rank x)] with m ha hr
  exact Prod.ext ha (L.time_eq x hr)

end Paper7.Pairing

