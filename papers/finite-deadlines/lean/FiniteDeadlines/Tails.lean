import FiniteDeadlines.Comparisons

/-! §§4.2–4.4. Coherent running bounds, increasing deadlines, and the
finite-index conclusion from a local overlap estimate. -/

namespace FiniteDeadlines
open MulAction
variable {G X : Type*} [Group G] [MulAction G X]

/-- Equation (10), with time n+1 indexed by n. -/
noncomputable def envelope (c : ℕ → X → ℕ) (n : ℕ) (x : X) :=
  max (n+1) (running c n x)

theorem envelope_mono (c : ℕ → X → ℕ) (x : X) :
    Monotone (fun n => envelope c n x) := by
  intro i j le
  exact max_le_max (Nat.succ_le_succ le)
    (running_le.mpr fun k hk => le_running c (hk.trans le) x)

/-- A large enough time dominates the finitely many earlier disagreements. -/
theorem envelope_agrees {c : ℕ → X → ℕ} (a : Agrees G c) : Agrees G (envelope c) := by
  intro x y e
  obtain ⟨N, hN⟩ := a e
  refine ⟨max (running c N x) (running c N y), fun n hn => ?_⟩
  have sub (v w : X) (hv : running c N v ≤ n) (ha : ∀ j ≥ N, c j v = c j w) :
      envelope c n v ≤ envelope c n w := by
    refine max_le (le_max_left _ _) (running_le.mpr ?_)
    intro i hi
    rcases le_total i N with le | le
    · exact (le_running c le v).trans (hv.trans
        ((Nat.le_succ n).trans (le_max_left _ _)))
    · rw [ha i le]
      exact (le_running c hi w).trans (le_max_right _ _)
  exact le_antisymm (sub x y ((le_max_left _ _).trans hn) hN)
    (sub y x ((le_max_right _ _).trans hn) fun j le => (hN j le).symm)

variable [MeasurableSpace X]

/-- §4.4. Turning an eventual Borel bound into strictly increasing deadlines
preserves orbitwise agreement, even if the bound itself is not monotone. -/
theorem increasing_deadlines {b : ℕ → X → ℕ} (hm : ∀ n, Measurable (b n))
    (ha : Agrees G b) : ∃ t : ℕ → X → ℕ, (∀ n, Measurable (t n)) ∧
      (∀ x, StrictMono fun n => t n x) ∧ Agrees G t ∧ ∀ n x, b n x ≤ t n x := by
  refine ⟨fun n x => n+1 + envelope b n x, ?_, ?_, ?_, ?_⟩
  · exact fun n => (measurable_of_countable (fun k => n+1 + max (n+1) k)).comp
      (running_measurable hm n)
  · exact fun x _ _ le =>
      Nat.add_lt_add_of_lt_of_le (Nat.succ_lt_succ le) (envelope_mono b x le.le)
  · intro x y e
    obtain ⟨N, hN⟩ := envelope_agrees ha e
    exact ⟨N, fun n hn => congrArg (n+1 + ·) (hN n hn)⟩
  · exact fun n x => (le_running b le_rfl x).trans
      ((le_max_right _ _).trans (Nat.le_add_left _ _))

variable {F : ℕ → Setoid X}

/-- §§2.2 and 4.3. For any d+2 orbit points the eventual test at their first
point must identify two of them. This bounds the number of limit classes. -/
theorem index_of_overlap (h : Tower G F) (d : ℕ) (B : ℕ → X → Set X)
    (covers : ∀ x y, orbitRel G X x y → ∃ N, ∀ n ≥ N, y ∈ B n x)
    (overlap : ∀ x, ∃ N, ∀ n ≥ N, (cell (F n) '' B n x).encard ≤ ↑(d+1)) (x : X) :
    (cell h.limit '' orbit G x).encard ≤ ↑(d+1) := by
  apply ENat.lt_natCast_add_one_iff.mp
  rw [← Nat.cast_add_one]
  by_contra! bad
  obtain ⟨a, ha, inj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp bad
  choose z hz eq using ha
  let y := z ⟨0, Nat.succ_pos _⟩
  have ey : orbitRel G X y x := hz _
  have ex (i) : ∃ N, ∀ n ≥ N, z i ∈ B n y :=
    covers y (z i) ((orbitRel G X).trans ey ((orbitRel G X).symm (hz i)))
  choose start hs using ex
  obtain ⟨N, hn⟩ := overlap y
  let m := max N (Finset.univ.sup start)
  have hb (i) : z i ∈ B m y :=
    hs i _ ((Finset.le_sup (f := start) (Finset.mem_univ i)).trans (le_max_right _ _))
  have low : ↑(d+1+1) ≤ (cell (F m) '' B m y).encard := by
    apply (Set.le_encard_iff_exists_fin_injective _ _).mpr
    refine ⟨fun i => cell (F m) (z i), fun i => ⟨_, hb i, rfl⟩, ?_⟩
    intro i j e
    change cell (F m) (z i) = cell (F m) (z j) at e
    have r : F m (z i) (z j) := by
      change z j ∈ cell (F m) (z i)
      rw [e]
      exact (F m).refl _
    exact inj ((eq i).symm.trans
      ((cell_eq (R := h.limit) (show h.limit (z i) (z j) from ⟨m, r⟩)).trans (eq j)))
  exact (Nat.not_succ_le_self _) (ENat.natCast_le_natCast.mp
    (low.trans (hn m (le_max_left _ _))))

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- §4.3, last paragraph. The local overlap bound is still a hypothesis here. -/
theorem hyperfinite_of_overlap (h : Tower G F) (d : ℕ) (B : ℕ → X → Set X)
    (covers : ∀ x y, orbitRel G X x y → ∃ N, ∀ n ≥ N, y ∈ B n x)
    (overlap : ∀ x, ∃ N, ∀ n ≥ N, (cell (F n) '' B n x).encard ≤ ↑(d+1)) :
    Hyperfinite G X :=
  lemma6 h fun x => (Set.encard_le_coe_iff_finite_ncard_le.mp
    (index_of_overlap h d B covers overlap x)).1

end FiniteDeadlines
