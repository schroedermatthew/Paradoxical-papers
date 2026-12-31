import InvariantSampling.MenusBaire

/-!
# Invariant sampling, Section 3: transfer to every nonsmooth relation and Theorem B

The finite binary blocks are characteristic functions of the rows, concatenated
in order. For the converse the only external input beyond Mathlib is the
explicit hypothesis GlimmEffros. The selector formulation of smoothness is used.
-/

namespace InvariantSampling.Menus

open Filter Set

variable {k : ℕ → ℕ}

lemma width_pos (hk : ∀ n, 0 < k n) (n : ℕ) : 0 < width k n :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (hk _)) (by positivity)

/-- Start of the binary block representing coordinate n. -/
def offset (k : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun n t => t + width k n

lemma offset_mono (k : ℕ → ℕ) : Monotone (offset k) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

lemma offset_ge (hk : ∀ n, 0 < k n) (n : ℕ) : n ≤ offset k n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n + 1 ≤ offset k n + width k n
    exact Nat.add_le_add ih (width_pos hk n)

lemma block_exists (hk : ∀ n, 0 < k n) (i : ℕ) : ∃ n, i < offset k (n+1) :=
  ⟨i,offset_ge hk (i+1)⟩

def block (hk : ∀ n, 0 < k n) (i : ℕ) : ℕ := Nat.find (block_exists hk i)

lemma block_lt (hk : ∀ n, 0 < k n) (i : ℕ) : i < offset k (block hk i + 1) :=
  Nat.find_spec (block_exists hk i)

lemma block_at (hk : ∀ n, 0 < k n) (n : ℕ) (a : Fin (width k n)) :
    block hk (offset k n + a.val) = n := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · change offset k n + a.val < offset k n + width k n
    exact Nat.add_lt_add_left a.isLt _
  · intro j hj
    exact not_lt.mpr ((offset_mono k (show j+1 ≤ n from hj)).trans (Nat.le_add_right _ _))

/-- Bit i in the block corresponding to row n. -/
def readBit (n i : ℕ) (s : Row k n) : Bool :=
  if h : i - offset k n < width k n then decide (⟨i-offset k n,h⟩ ∈ s.val) else false

def encode (hk : ∀ n, 0 < k n) (z : Z k) (i : ℕ) : Bool :=
  readBit _ i (z (block hk i))

lemma encode_at (hk : ∀ n, 0 < k n) (z : Z k) (n : ℕ) (a : Fin (width k n)) :
    encode hk z (offset k n + a.val) = decide (a ∈ (z n).val) := by
  unfold encode
  rw [block_at hk n a]
  simp [readBit,a.isLt]

lemma encode_measurable (hk : ∀ n, 0 < k n) : Measurable (encode hk) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun z : Z k => z (block hk i)) := measurable_id.eval
  exact (measurable_of_countable (readBit (k := k) _ i)).comp he

lemma eq_row_of_bits (hk : ∀ n, 0 < k n) (x y : Z k) (n : ℕ)
    (h : ∀ a : Fin (width k n), encode hk x (offset k n + a.val) =
                                encode hk y (offset k n + a.val)) :
    x n = y n := by
  apply Subtype.ext
  apply Finset.ext
  intro a
  have e := h a
  rw [encode_at hk x n a,encode_at hk y n a] at e
  exact decide_eq_decide.mp e

lemma encode_injective (hk : ∀ n, 0 < k n) : Function.Injective (encode hk) := by
  intro x y h
  exact funext fun n => eq_row_of_bits hk x y n (fun _ => congrFun h _)

/-- Section 3: finite block coding reduces eventual equality to binary eventual equality. -/
theorem encode_tail (hk : ∀ n, 0 < k n) (x y : Z k) :
    SameTail (encode hk x) (encode hk y) ↔ SameTail x y := by
  unfold SameTail
  rw [eventually_atTop,eventually_atTop]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,fun n hn => eq_row_of_bits hk x y n
      (fun _ => hi _ ((hn.trans (offset_ge hk n)).trans (Nat.le_add_right _ _)))⟩
  · rintro ⟨n,hn⟩
    refine ⟨offset k n, fun i hi => ?_⟩
    have h : n ≤ block hk i := by
      by_contra! ht
      exact (not_lt.mpr ((offset_mono k (show block hk i + 1 ≤ n from ht)).trans hi))
        (block_lt hk i)
    simp only [encode, hn _ h]

variable {X : Type*} [MeasurableSpace X] {E : Setoid X} {T : ℕ → X → X}

/-- First meeting the image along T, then applying its Borel inverse. The value off
the saturation is arbitrary and will be replaced by empty forbidden lists. -/
theorem pullback_on_saturation (hT : Enumeration E T) {f : Z k → X}
    (hf : MeasurableEmbedding f) :
    ∃ (A : Set X) (p : X → Z k), MeasurableSet A ∧ Measurable p ∧
      (∀ z x, E.r (f z) x → x ∈ A) ∧ ∀ x ∈ A, E.r x (f (p x)) := by
  classical
  let _ : Nonempty (Z k) := z_nonempty k
  let A : Set X := ⋃ i, T i ⁻¹' range f
  have hm : MeasurableSet A := MeasurableSet.iUnion fun i =>
    hf.measurableSet_range.preimage (hT.measurable i)
  let hit (i : ℕ) (x : X) := T i x ∈ range f ∨ x ∉ A
  have hhit (i : ℕ) : MeasurableSet {x | hit i x} :=
    (hf.measurableSet_range.preimage (hT.measurable i)).union hm.compl
  have hex (x : X) : ∃ i, hit i x := by
    by_cases hx : x ∈ A
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr hx⟩
  let u (x : X) := T (Nat.find (hex x)) x
  have hu : Measurable u := Measurable.find hT.measurable hhit hex
  refine ⟨A,hf.invFun ∘ u,hm,hf.measurable_invFun.comp hu, ?_, ?_⟩
  · intro z x hx
    obtain ⟨i,hi⟩ := (hT.enumerate x (f z)).mp (E.symm hx)
    exact mem_iUnion.mpr ⟨i,z,hi.symm⟩
  · intro x hx
    have h : u x ∈ range f := (Nat.find_spec (hex x)).resolve_right (not_not.mpr hx)
    obtain ⟨z,hz⟩ := h
    have e : f (hf.invFun (u x)) = u x := by
      rw [← hz,hf.leftInverse_invFun]
    exact (hT.enumerate _ _).mpr ⟨Nat.find (hex x),e.symm⟩

/-- Pulling back all proposed menus defeats every point of a full E-class, including
those outside the image of the injection. -/
theorem transfer (hT : Enumeration E T) (hk : ∀ n, 0 < k n)
    {f : Z k → X} (hf : MeasurableEmbedding f)
    (hr : ∀ x y, E.r (f x) (f y) ↔ SameTail x y) : ¬ MenusWork E k := by
  classical
  obtain ⟨A,p,ha,hp,hfull,hproj⟩ := pullback_on_saturation hT hf
  let W (n : ℕ) (x : X) : Finset (Fin (width k n)) := if x ∈ A then (p x n).val else ∅
  have hw : IsProblem (width k) W := by
    refine ⟨width_pos hk, ?_, ?_⟩
    · intro n
      exact Measurable.ite ha (hp.eval (a := n)).subtypeVal measurable_const
    · intro n x
      by_cases hx : x ∈ A
      · simp [W,hx,width]
        exact (p x n).property.le
      · simp [W,hx]
  intro h
  obtain ⟨M,hm,hi,hs,good⟩ := h _ W hw
  obtain ⟨z,hz⟩ := capture_all (k := k) (fun j n y => M j n (f y))
    (fun j n => (hm j n).comp hf.measurable)
    (fun j n x y hxy => hi j n _ _ ((hr x y).mpr hxy))
    (fun j n x => hs j n (f x))
  obtain ⟨j,x,hx,success⟩ := good (f z)
  have hxA := hfull z x hx
  have hxE := hproj x hxA
  have ht := (hr z (p x)).mp (E.trans hx hxE)
  obtain ⟨n,⟨a,ham,han⟩,hcap⟩ := (success.and_eventually (hz j (p x) ht)).exists
  rw [hi j n _ _ hxE] at ham
  apply han
  simpa [W,hxA] using hcap ham

/-- Theorem B, (3) implies (1), given the stated Glimm–Effros input. -/
theorem theoremB_31 [StandardBorelSpace X] (hT : Enumeration E T)
    (hGE : GlimmEffros E) (hk : ∀ n, 0 < k n) (h : MenusWork E k) : Smooth E := by
  by_contra hn
  obtain ⟨g,hg,hinj,hr⟩ := hGE hn
  have hf := (hg.comp (encode_measurable hk)).measurableEmbedding
    (hinj.comp (encode_injective hk))
  exact transfer hT hk hf (fun x y => (hr _ _).trans (encode_tail hk x y)) h

/-- Theorem B. Smoothness, invariant answers and countably many invariant menus
of any prescribed positive sizes are equivalent. Enumeration and the nonsmooth
Glimm–Effros reduction are explicit inputs, as in Sections 1 and 3. -/
theorem theoremB [StandardBorelSpace X] (E : Setoid X) (T : ℕ → X → X)
    (hT : Enumeration E T) (hGE : GlimmEffros E) (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    List.TFAE [Smooth E, Answers E, MenusWork E k] := by
  have ab := theoremB_12 hT
  have bc := theoremB_23 (E := E) hk
  have ca := theoremB_31 hT hGE hk
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨⟨ab,fun h => ca (bc h)⟩,⟨bc,fun h => ab (ca h)⟩,by simp⟩

end InvariantSampling.Menus
