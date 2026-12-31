import Paper6.MarkLimit

/-!
# Data for the induction of §§5–6

The ambient space W already satisfies the flow equations. The pattern
at each scale records the labels and every incident flow coordinate of
the witness. The base restriction is included separately.
-/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  [TopologicalSpace B] [TopologicalSpace W] {S : Finset Γ}
  {D : Proper S} {R : Readings Γ B W}

/-- The multigraph, finite incident tests and the operation of copying a pattern.
The extra radius bound is a function of the scale and the chosen separation. -/
structure MarkSetup (D : Proper S) (R : Readings Γ B W) where
  Δ : ℕ
  η : ℝ
  h : ℕ
  G : B → EdgeCounts D
  hd : ∀ b, (G b).Bounded Δ
  he : ∀ b, (G b).Expands η
  hη : 6 < η
  hh : (Δ : ℝ) - η + 2 ≤ 2*h
  C : B → Finset Γ → Set B
  cc : ∀ b A, IsClopen (C b A)
  cm : ∀ b A, b ∈ C b A
  agree : ∀ b A, ∀ z ∈ C b A, ∀ v, ∀ x ∈ A, (G z).mult v x = (G b).mult v x
  target : W → Probe Γ → Γ
  lower : ℕ → ℕ → ℕ
  pat : ℕ → Finset Γ → W → Set W
  closed : ∀ i A w, IsClosed (pat i A w)
  rows : ∀ i A w, ∀ y ∈ pat i A w, R.base y ∈ C (R.base w) A →
    ∀ k ≤ i, ∀ v ∈ A, R.row y k v = R.row w k v

namespace MarkSetup

variable (P : MarkSetup D R) (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → W)

/-- (M1) at the identity. -/
def pattern (i : ℕ) : Set W :=
  R.base ⁻¹' E i ∩ P.pat i (J i).B (w i)

/-- Stage n retains the first n patterns. -/
def stage (n : ℕ) : Set W := markLocus D J E R (P.pattern J E w) n

/-- The facts recorded at each step of the recursion. -/
structure Entry (T : Test Γ B) (i : ℕ) : Prop where
  mem : w i ∈ P.stage J E w i
  witness : Witness R J (Test.chosen R T i (P.stage J E w i)) i (w i)
  lower : P.lower i (J i).L ≤ (J i).R
  target : ∀ p ∈ (Test.chosen R T i (P.stage J E w i)).2, P.target (w i) p.1 ∈ (J i).B
  base : R.base (w i) ∈ E i
  subset : E i ⊆ P.C (R.base (w i)) (J i).B ∩
    ((Test.chosen R T i (P.stage J E w i)).1 : Set B)
  good : (P.G (R.base (w i))).Good (P.η-2) (J i).B
  incident : ∀ b ∈ E i, Incident (P.G b) (J i).B P.h

/-- All data of a finite prefix, with the actual witnesses at earlier stages. -/
structure History (t : ℕ → Test Γ B) (n : ℕ) : Prop where
  data : MarkData D J E P.Δ n
  entry : ∀ i < n, P.Entry J E w (t i) i

/-- The finite flow and label completion required in §6.3. -/
def Completes : Prop :=
  ∀ (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → W) (t : ℕ → Test Γ B) (n : ℕ),
    P.History J E w t n → ∀ (b : B) (M : ℕ → Set Γ),
    (∀ i < n, M i ⊆ sites Γ E b i) → Nested J M n → Separated D J M n →
    Covers D J M (sites Γ E b) n → (∀ i, n ≤ i → M i = ∅) →
    ∃ y, R.base y = b ∧ R.mark y = M ∧
      ∀ i < n, ∀ g ∈ M i, g⁻¹ • y ∈ P.pat i (J i).B (w i)

variable {P J E w} {K : ℕ → Shape Γ} {F : ℕ → Set B} {z : ℕ → W}
  {t : ℕ → Test Γ B} {n m i : ℕ}

/-- A listed mark is present at the larger witness. Thus its pattern is
already part of the larger one, with no choice of values left over. -/
theorem History.child (H : P.History J E w t n) {j : ℕ} (hj : j < n)
    {u : Γ} (h : (u,i) ∈ (J j).inner) :
    u⁻¹ • w j ∈ P.pattern J E w i := by
  have W := H.entry j hj
  exact (W.mem.1 i (H.data.geo.inner _ hj _ _ h).1 u (W.witness.listed _ _ h)).2

/-- Consistency of the whole label sequences copied at every scale (§6.3). -/
theorem History.labels (H : P.History J E w t n) {L : Type}
    (lab : W → ℕ → Γ → L)
    (eq : ∀ (g : Γ) y k v, lab (g⁻¹ • y) k v = lab y k (g*v))
    (matchLabel : ∀ i A x, ∀ y ∈ P.pat i A x, ∀ k ≤ i, ∀ v ∈ A, lab y k v = lab x k v) :
    Labels.Consistent J (fun i => lab (w i)) n := by
  intro j hj u i h k hk v hv
  exact (eq u (w j) k v).symm.trans (matchLabel _ _ _ _ (H.child hj h).2 _ hk _ hv)

/-- Conditions on a point at stage n inspect only the first n entries. -/
theorem stage_subset (P : MarkSetup D R) (e : ∀ j < n, K j = J j)
    (f : ∀ j < n, F j = E j) (a : ∀ j < n, z j = w j) :
    P.stage J E w n ⊆ P.stage K F z n := by
  rintro y ⟨h,h₁,h₂,h₃⟩
  refine ⟨?_,?_,h₂.transfer e le_rfl,?_⟩
  · intro i hi g hg
    simp only [sites,pattern,e i hi,f i hi,a i hi]
    exact h _ hi _ hg
  · intro i hi
    rw [e i hi]
    exact h₁ _ hi
  · intro i hi
    simp only [sites,e i hi,f i hi]
    exact h₃ _ hi

theorem stage_eq (P : MarkSetup D R) (e : ∀ j < n, K j = J j)
    (f : ∀ j < n, F j = E j) (a : ∀ j < n, z j = w j) :
    P.stage K F z n = P.stage J E w n :=
  Subset.antisymm
    (P.stage_subset (fun j hj => (e j hj).symm) (fun j hj => (f j hj).symm)
      (fun j hj => (a j hj).symm)) (P.stage_subset e f a)

/-- Preserve the selected test, the listed marks, the incident bounds
and the witness, even if one has increased the newest radius. -/
theorem Entry.transfer {T : Test Γ B} (h : P.Entry J E w T i)
    (e : ∀ j < i, K j = J j) (f : ∀ j < i, F j = E j) (a : ∀ j < i, z j = w j)
    (ei : F i = E i) (wi : z i = w i) (bi : (K i).B = (J i).B)
    (li : (K i).L = (J i).L) (ii : (K i).inner = (J i).inner)
    (ri : (J i).R ≤ (K i).R) : P.Entry K F z T i := by
  have u := P.stage_eq e f a
  constructor
  · rw [u,wi]; exact h.mem
  · rw [u,wi]
    refine ⟨h.witness.ready,h.witness.meets,?_,?_,?_⟩
    · rw [bi]; exact h.witness.support
    · rw [ii]; exact h.witness.listed
    · rw [ii]; exact h.witness.selected
  · rw [li]; exact h.lower.trans ri
  · rw [u,wi,bi]; exact h.target
  · rw [wi,ei]; exact h.base
  · rw [u,wi,bi,ei]; exact h.subset
  · rw [wi,bi]; exact h.good
  · rw [bi,ei]; exact h.incident

theorem Entry.congr {T : Test Γ B} (h : P.Entry J E w T i)
    (e : ∀ j < n, K j = J j) (f : ∀ j < n, F j = E j) (a : ∀ j < n, z j = w j)
    (hi : i < n) : P.Entry K F z T i :=
  h.transfer (fun j hj => e j (hj.trans hi)) (fun j hj => f j (hj.trans hi))
    (fun j hj => a j (hj.trans hi)) (f i hi) (a i hi)
    (by rw [e i hi]) (by rw [e i hi]) (by rw [e i hi]) (by rw [e i hi])

end MarkSetup

variable {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {Δ n m : ℕ}

/-- The geometric data and lists restrict to each earlier stage. -/
theorem MarkData.transfer (h : MarkData D J E Δ n) (le : m ≤ n)
    (e : ∀ j < m, K j = J j) (f : ∀ j < m, F j = E j) :
    MarkData D K F Δ m := by
  have lt {i} (hi : i < m) := hi.trans_le le
  constructor
  · constructor
    · intro i hi; rw [e i hi]; exact h.geo.one _ (lt hi)
    · intro i hi; rw [e i hi]; exact (h.geo.inner _ (lt hi)).transfer e hi.le
    · intro i hi; rw [e i hi]; exact h.geo.gap _ (lt hi)
    · intro i hi; rw [e i hi]; exact h.geo.diam _ (lt hi)
    · intro i j ij hj; rw [e i (ij.trans_lt hj),e j hj]; exact h.geo.mono _ _ ij (lt hj)
    · intro i hi; rw [e i hi,Q_eq e hi.le]; exact h.geo.radius _ (lt hi)
  · constructor
    · intro i hi; rw [e i hi]; exact h.budget.pos _ (lt hi)
    · intro i hi; rw [e i hi]; exact h.budget.bound _ (lt hi)
    · intro i hi; rw [e i hi]; exact h.budget.spread _ (lt hi)
    · intro i hi; rw [width,e i hi,Q_eq e hi.le]; exact h.budget.size _ (lt hi)
  · constructor
    · intro j hj b
      rw [f j hj,e j hj]
      exact fun hb => (h.lists.cov j (lt hj) b hb).transfer e f hj.le
    · intro j hj b
      rw [f j hj,e j hj]
      intro hb v i hi
      unfold sites
      rw [f i ((h.geo.inner j (lt hj) v i hi).1.trans hj)]
      exact h.lists.child j (lt hj) b hb v i hi
    · intro j hj
      obtain ⟨M,hs,hw⟩ := h.lists.witness j (lt hj)
      rw [e j hj]
      exact ⟨_,hs.transfer e hj.le,hw⟩
  · intro i hi; rw [f i hi]; exact h.clopen _ (lt hi)
  · intro i hi; rw [f i hi]; exact h.ne _ (lt hi)
  · intro i hi; rw [e i hi]; exact h.loss_eq _ (lt hi)
  · intro i hi; rw [e i hi]; exact h.ball _ (lt hi)

namespace MarkSetup
variable {P : MarkSetup D R} {w z : ℕ → W} {t : ℕ → Test Γ B}

theorem History.transfer (H : P.History J E w t n) (le : m ≤ n)
    (e : ∀ j < m, K j = J j) (f : ∀ j < m, F j = E j) (a : ∀ j < m, z j = w j) :
    P.History K F z t m :=
  ⟨H.data.transfer le e f,fun _ hi => (H.entry _ (hi.trans_le le)).congr e f a hi⟩

theorem History.restrict (H : P.History J E w t n) (le : m ≤ n) :
    P.History J E w t m :=
  H.transfer le (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end MarkSetup
end Paper6
