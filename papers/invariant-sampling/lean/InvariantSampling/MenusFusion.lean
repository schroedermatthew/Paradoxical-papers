import InvariantSampling.MenusBasic

/-!
# Section 3: the finer topology on sequences of lists

A refinement retains old requirements and makes the prescribed prefix at least as long.
The predicate Residual records countably many dense open tests via their basic refinements.
The construction of a point meeting them is the Baire argument of Section 3.
-/

namespace InvariantSampling.Menus

open Filter Set

/-- The coordinate at time n+1 must contain this many symbols. -/
def quota (k : ℕ → ℕ) (n : ℕ) := (n+1) * k n

/-- Alphabet size of the counterexample. -/
def width (k : ℕ → ℕ) (n : ℕ) := quota k n * 2 ^ (n+1)

abbrev Row (k : ℕ → ℕ) (n : ℕ) :=
  {s : Finset (Fin (width k n)) // s.card = quota k n}
abbrev Z (k : ℕ → ℕ) := ∀ n, Row k n
abbrev Attempt (k : ℕ → ℕ) :=
  ∀ n, {s : Finset (Fin (width k n)) // s.card ≤ k n}

variable {k : ℕ → ℕ}

/-- Each basic open set fixes a prefix and imposes finitely many tail requirements. -/
structure Box (k : ℕ → ℕ) where
  len : ℕ
  stem : Z k
  req : Finset (Attempt k)
  small : req.card ≤ len+1

/-- Membership in the basic open set. -/
def Fits (c : Box k) (z : Z k) : Prop :=
  (∀ n, n < c.len → z n = c.stem n) ∧
  ∀ n, c.len ≤ n → ∀ r ∈ c.req, (r n).val ⊆ (z n).val

lemma fill (s : Finset (Attempt k)) (n : ℕ) (hs : s.card ≤ n+1) :
    ∃ a : Row k n, ∀ r ∈ s, (r n).val ⊆ a.val := by
  have hq : quota k n ≤ Fintype.card (Fin (width k n)) := by
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu := union_bound s (fun r => (r n).val) hs (fun r => (r n).property)
  obtain ⟨a,ha,ea⟩ := Finset.exists_superset_card_eq hu hq
  exact ⟨⟨a,ea⟩, fun r hr _ h => ha (Finset.mem_biUnion.mpr ⟨r,hr,h⟩)⟩

lemma z_nonempty (k : ℕ → ℕ) : Nonempty (Z k) :=
  ⟨fun n => (fill (k := k) ∅ n (by simp)).choose⟩

lemma fits_exists (c : Box k) : ∃ z, Fits c z := by
  have e (n : ℕ) (hn : c.len ≤ n) := fill c.req n
    (c.small.trans (Nat.succ_le_succ hn))
  refine ⟨fun n => if h : c.len ≤ n then (e n h).choose else c.stem n, ?_, ?_⟩
  · intro n hn
    simp [not_le.mpr hn]
  · intro n hn
    simp only [hn, ↓reduceDIte]
    exact (e n hn).choose_spec

/-- Strong refinements also retain the explicit list of requirements. -/
structure Refines (d c : Box k) : Prop where
  len : c.len ≤ d.len
  req : c.req ⊆ d.req
  fits : ∀ z, Fits d z → Fits c z

lemma Refines.self (c : Box k) : Refines c c := ⟨le_rfl, fun _ h => h, fun _ h => h⟩

lemma Refines.trans {a b c : Box k} (hab : Refines a b) (hbc : Refines b c) :
    Refines a c :=
  ⟨hbc.len.trans hab.len, fun _ h => hab.req (hbc.req h),
    fun z hz => hbc.fits z (hab.fits z hz)⟩

lemma refines_of {c d : Box k} {x : Z k} (hx : Fits c x) (hl : c.len ≤ d.len)
    (hs : c.req ⊆ d.req) (he : ∀ i, i < d.len → d.stem i = x i) : Refines d c := by
  refine ⟨hl,hs,fun z hz => ⟨?_,?_⟩⟩
  · intro n hn
    have h := hn.trans_le hl
    exact (hz.1 n h).trans ((he n h).trans (hx.1 n hn))
  · intro n hn r hr
    by_cases h : n < d.len
    · rw [hz.1 n h,he n h]
      exact hx.2 n hn r hr
    · exact hz.2 n (le_of_not_gt h) r (hs hr)

lemma lengthen (c : Box k) (l : ℕ) : ∃ d, Refines d c ∧ l ≤ d.len := by
  obtain ⟨x,hx⟩ := fits_exists c
  let d : Box k := ⟨c.len+l,x,c.req,c.small.trans (by omega)⟩
  exact ⟨d, refines_of hx (Nat.le_add_right _ _) (fun _ h => h) (fun _ _ => rfl),
    Nat.le_add_left _ _⟩

/-- A dense test is one that can be satisfied throughout a refinement of any box. -/
def DenseTest (P : Z k → Prop) : Prop :=
  ∀ c : Box k, ∃ d, Refines d c ∧ ∀ z, Fits d z → P z

/-- The set satisfying P contains an intersection of countably many dense open sets. -/
def Residual (P : Z k → Prop) : Prop :=
  ∃ D : ℕ → Z k → Prop, (∀ n, DenseTest (D n)) ∧ ∀ z, (∀ n, D n z) → P z

lemma DenseTest.residual {P : Z k → Prop} (h : DenseTest P) : Residual P :=
  ⟨fun _ => P, fun _ => h, fun _ hz => hz 0⟩

lemma Residual.mono {P Q : Z k → Prop} (h : Residual P) (hp : ∀ z, P z → Q z) :
    Residual Q := by
  obtain ⟨D,hd,hp'⟩ := h
  exact ⟨D,hd,fun z hz => hp z (hp' z hz)⟩

lemma Residual.and {P Q : Z k → Prop} (h : Residual P) (h' : Residual Q) :
    Residual (fun z => P z ∧ Q z) := by
  obtain ⟨D,hd,hp⟩ := h
  obtain ⟨E,he,hq⟩ := h'
  refine ⟨fun n z => D n z ∧ E n z, ?_, fun z hz =>
    ⟨hp z (fun n => (hz n).1),hq z (fun n => (hz n).2)⟩⟩
  intro n c
  obtain ⟨d,hc,ha⟩ := hd n c
  obtain ⟨e,hd',hb⟩ := he n d
  exact ⟨e,hd'.trans hc,fun z hz => ⟨ha z (hd'.fits z hz),hb z hz⟩⟩

lemma residual_all {P : ℕ → Z k → Prop} (h : ∀ i, Residual (P i)) :
    Residual (fun z => ∀ i, P i z) := by
  choose D hd hp using h
  refine ⟨fun n => D n.unpair.1 n.unpair.2, fun n => hd _ _, ?_⟩
  intro z hz i
  apply hp i z
  intro j
  simpa [Nat.unpair_pair] using hz (Nat.pair i j)

/-- Baire fusion inside an arbitrary basic open set, with all earlier demands retained. -/
theorem residual_fusion {P : Z k → Prop} (h : Residual P) (c : Box k) :
    ∃ z, Fits c z ∧ P z := by
  obtain ⟨D,hD,hP⟩ := h
  have step (n : ℕ) (b : Box k) :
      ∃ d, Refines d b ∧ n < d.len ∧ ∀ z, Fits d z → D n z := by
    obtain ⟨b',hb',hl⟩ := lengthen b (n+1)
    obtain ⟨d,hd,hd'⟩ := hD n b'
    exact ⟨d, hd.trans hb', hl.trans hd.len, hd'⟩
  choose refineBox hn using step
  let seq : ℕ → Box k := Nat.rec c (fun n b => refineBox n b)
  have inc (n : ℕ) : Refines (seq (n+1)) (seq n) := (hn n (seq n)).1
  have long (n : ℕ) : n < (seq (n+1)).len := (hn n (seq n)).2.1
  have mono (n m : ℕ) (h : n ≤ m) : Refines (seq m) (seq n) := by
    induction m, h using Nat.le_induction with
    | base => exact Refines.self _
    | succ m _ ih => exact (inc m).trans ih
  let z : Z k := fun i => (seq (i+1)).stem i
  have localFit (n i : ℕ) : ∃ y, Fits (seq n) y ∧ y i = z i := by
    obtain ⟨y,hy⟩ := fits_exists (seq (max n (i+1)))
    exact ⟨y,(mono _ _ (le_max_left _ _)).fits y hy,
      ((mono _ _ (le_max_right _ _)).fits y hy).1 i (long i)⟩
  have fit (n : ℕ) : Fits (seq n) z := by
    constructor
    · intro i hi
      obtain ⟨y,hy,he⟩ := localFit n i
      exact he.symm.trans (hy.1 i hi)
    · intro i hi a ha
      obtain ⟨y,hy,he⟩ := localFit n i
      rw [← he]
      exact hy.2 i hi a ha
  exact ⟨z,fit 0,hP z (fun n => (hn n (seq n)).2.2 z (fit (n+1)))⟩

def stemBox (z : Z k) (l : ℕ) : Box k := ⟨l,z,∅,by simp⟩

lemma fits_stemBox (z : Z k) (l : ℕ) : Fits (stemBox z l) z :=
  ⟨fun _ _ => rfl, by simp [stemBox]⟩

lemma Residual.exists {P : Z k → Prop} (h : Residual P) : ∃ z, P z := by
  obtain ⟨z⟩ := z_nonempty k
  obtain ⟨x,_,hx⟩ := residual_fusion h (stemBox z 0)
  exact ⟨x,hx⟩

/-- Section 3: a prescribed sequence of menus is eventually captured on a dense open set. -/
theorem capture_dense (m : Attempt k) :
    DenseTest (fun z : Z k => ∀ᶠ n in atTop, (m n).val ⊆ (z n).val) := by
  classical
  intro c
  obtain ⟨z,hz⟩ := fits_exists c
  let d : Box k := ⟨c.len+1, z, insert m c.req, (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ c.small)⟩
  refine ⟨d, refines_of hz (Nat.le_succ _) (Finset.subset_insert _ _)
    (fun _ _ => rfl), ?_⟩
  intro y hy
  exact eventually_atTop.mpr ⟨d.len,fun i hi => hy.2 i hi m (Finset.mem_insert_self _ _)⟩

end InvariantSampling.Menus
