import Paper7.BandSample

/-! # Paper 7, §12.4. Lifting all distance profiles to one physical tree

A vertex is the reduced color word from the fixed root. Simplicity
holds for these words, even when projected types coincide. -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Paper2.Rooted Function Set MeasureTheory
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ}

def prefixPath (c : ℕ → Palette n) : ℕ → List (Palette n)
  | 0 => []
  | j+1 => c j :: prefixPath c j

def PhysicalTracks (d : X n → ℕ) (B : ℕ) :=
  ∃ root : X n, ∀ a, Profile a → ∃ c : ℕ → Palette n,
    Injective (prefixPath c) ∧ ∀ j,
      let x := (prefixPath c j).foldr turn root
      Path turn root (prefixPath c j) ∧ c j ∈ (star x).inc ∧
        a j + 1 ≤ d x ∧ d x ≤ a j + B

theorem lift_profile (y : ℕ → X n) (c : ℕ → Palette n)
    (inc : ∀ j, c j ∈ (star (y j)).inc) (act : ∀ j, turn (c j) (y j) = y (j+1)) :
    Injective (prefixPath c) ∧ ∀ j, Path turn (y 0) (prefixPath c j) ∧
      (prefixPath c j).foldr turn (y 0) = y j := by
  have len (j) : (prefixPath c j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [prefixPath,ih]
  constructor
  · intro j k eq
    rw [← len j,← len k,eq]
  intro j
  induction j with
  | zero => exact ⟨⟨trivial,by simp [prefixPath]⟩,rfl⟩
  | succ j ih =>
    have he : Paper2.Marks.walk turn (prefixPath c j) (y 0) = y j := ih.2
    refine ⟨⟨⟨ih.1.1,by rw [he];exact active.mpr (.inl (inc j))⟩,
      List.isChain_cons.mpr ⟨?_,ih.1.2⟩⟩,by rw [prefixPath,List.foldr_cons,ih.2,act]⟩
    intro i hi
    cases j with
    | zero => simp [prefixPath] at hi
    | succ j =>
      have h : c j = i := Option.some.inj hi
      have ho := (linked' _ _).mp (inc j)
      rw [act] at ho
      exact fun e => (star _).unique (inc (j+1)) (by rw [e,← h];exact ho)

open scoped Port
variable [NeZero n]

theorem sampled (hn : 2 ≤ n)
    (f : X n → X n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (K : ℕ) (μ : Measure (Port.Ω n)), IsProbabilityMeasure μ ∧
      ∃ (L : InteriorLaw (Palette n) μ) (T : Interior L turn h.dist K),
        T.Reads Port.Reader.parent ∧ ∀ x b, T.child x b ∈ (star (T.pt x)).inc := by
  obtain ⟨p,K,hp,hb,he,hK⟩ :=
    section_game_bound hn f hf hi S move (omitted_measurable S move hf) h
  have avail (i : Palette n) : ∃ t : Second ℕ, ∀ a,
      Goal (score p) (nearDist h.dist) true i K (a,againstFirst t a) := hK true i
  choose τ gate using avail
  obtain ⟨μ,hμ,A,inc⟩ := (Port.Cyclic.system n).realize hn τ
  have nonneg (x) : 0 ≤ div p x := by rw [he];split <;> omega
  have cover (x) (hx : div p x = 0) : 0 < h.dist x := by
    rw [he] at hx
    have hcov : x ∈ range f := by_contra fun hh => by simp [hh] at hx
    exact Nat.pos_of_ne_zero fun hz => (h.zero x).mp hz hcov
  obtain ⟨L,T,reads,child⟩ :=
    A.build_with_children p gate nonneg cover (A.integrable p hp hb)
  exact ⟨K,μ,hμ,L,T,reads,fun x b => by rw [(child x b).1,(child x b).2];exact inc _ _⟩

end Paper7.TreeGame
