import Paper5.ChargeAmenable

/-!
# Recovering the maps from the zero-dimensional space (§4.3)

Test every coordinate at every rational threshold. On the closure of the sign
patterns there can be ambiguity at equality. The weak inequalities still
specify the original array uniquely. Compactness then gives continuity into
the product of ℓ¹ spaces, with the norm topology in each factor.
-/

noncomputable section
namespace Paper5.AmenableModel

open Euler

variable {Γ : Type*}

structure Probe (Γ : Type*) where
  pos : Γ × Index Γ
  label : Γ
  level : ℚ
  deriving Countable

def tests (x : Arrays Γ) (i : Probe Γ) : ℝ := x i.pos i.label - i.level

theorem compact_tests {K : Set (Arrays Γ)} (hk : IsCompact K) : IsCompact (tests '' K) := by
  apply hk.image
  apply continuous_pi
  intro i
  exact ((LOne.continuous_eval i.label).comp (continuous_apply i.pos)).sub continuous_const

theorem convex_tests {K : Set (Arrays Γ)} (hc : Convex ℝ K) : Convex ℝ (tests '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨_, hc hx hy ha hb hab, ?_⟩
  funext i
  change a * x i.pos i.label + b * y i.pos i.label - i.level =
    a * (x i.pos i.label - i.level) + b * (y i.pos i.label - i.level)
  linear_combination (i.level : ℝ) * hab

def Compatible (c : Probe Γ → Bool) (x : Arrays Γ) :=
  ∀ i, (c i = true ∧ i.level ≤ x i.pos i.label) ∨
    (c i = false ∧ x i.pos i.label ≤ i.level)

theorem compatible_sample (x : Arrays Γ) : Compatible (sign (tests x)) x := by
  intro i
  rcases le_or_gt (i.level : ℝ) (x i.pos i.label) with h | h
  · exact Or.inl ⟨by simp [sign, tests, h], h⟩
  · exact Or.inr ⟨by simp [sign, tests, h.not_ge], h.le⟩

theorem compatible_unique {c : Probe Γ → Bool} {x y : Arrays Γ}
    (hx : Compatible c x) (hy : Compatible c y) : x = y := by
  have aux {v w : Arrays Γ} (hv : Compatible c v) (hw : Compatible c w)
      (p : Γ × Index Γ) (s : Γ) : v p s ≤ w p s := by
    by_contra! h
    obtain ⟨q, hl, hr⟩ := exists_rat_btwn h
    let i : Probe Γ := ⟨p, s, q⟩
    have ha : c i = true := ((hv i).resolve_right (fun h => hr.not_ge h.2)).1
    have hb : c i = false := ((hw i).resolve_left (fun h => hl.not_ge h.2)).1
    exact Bool.noConfusion (ha.symm.trans hb)
  funext p
  exact lp.ext (funext fun s => le_antisymm (aux hx hy p s) (aux hy hx p s))

variable {K : Set (Arrays Γ)}

theorem closed_compatible :
    IsClosed {p : (Probe Γ → Bool) × K | Compatible p.1 p.2.val} := by
  simp only [Compatible, Set.ofPred_forall, Set.ofPred_or, Set.ofPred_and]
  apply isClosed_iInter
  intro i
  have hc : Continuous (fun p : (Probe Γ → Bool) × K => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hx : Continuous (fun p : (Probe Γ → Bool) × K => p.2.val i.pos i.label) :=
    (LOne.continuous_eval i.label).comp
      ((continuous_apply i.pos).comp (continuous_subtypeVal.comp continuous_snd))
  exact ((isClosed_eq hc continuous_const).inter (isClosed_le continuous_const hx)).union
    ((isClosed_eq hc continuous_const).inter (isClosed_le hx continuous_const))

theorem has_decoding (hk : IsCompact K) (c : Codes (tests '' K)) :
    ∃ x : K, Compatible c.val x.val := by
  let _ := isCompact_iff_compactSpace.mp hk
  have hclosed := isClosedMap_fst_of_compactSpace _ (closed_compatible (K := K))
  have hi : sign '' (tests '' K) ⊆
      Prod.fst '' {p : (Probe Γ → Bool) × K | Compatible p.1 p.2.val} := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(_, ⟨x, hx⟩), compatible_sample x, rfl⟩
  obtain ⟨⟨_, y⟩, hy, he⟩ := closure_minimal hi hclosed c.property
  exact ⟨y, he ▸ hy⟩

def decode (hk : IsCompact K) (c : Codes (tests '' K)) := (has_decoding hk c).choose

theorem compatible_decode (hk : IsCompact K) (c : Codes (tests '' K)) :
    Compatible c.val (decode hk c).val := (has_decoding hk c).choose_spec

theorem continuous_decode (hk : IsCompact K) : Continuous (decode hk) := by
  let _ := isCompact_iff_compactSpace.mp hk
  apply continuous_of_isClosed_graph
  have he : Function.graph (decode hk) =
      (fun p : Codes (tests '' K) × K => (p.1.val, p.2)) ⁻¹'
        {p : (Probe Γ → Bool) × K | Compatible p.1 p.2.val} := by
    ext ⟨c, y⟩
    rw [Function.mem_graph]
    exact ⟨by rintro rfl; exact compatible_decode hk c,
      fun h => Subtype.ext (compatible_unique (compatible_decode hk c) h)⟩
  rw [he]
  exact closed_compatible.preimage
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

variable [Group Γ]

instance : MulAction Γ (Probe Γ) where
  smul g i := ⟨(g * i.pos.1, i.pos.2), i.label, i.level⟩
  one_smul i := by
    change Probe.mk (1 * i.pos.1, i.pos.2) i.label i.level = _
    rw [one_mul]
  mul_smul g h i := by
    change Probe.mk (g * h * i.pos.1, i.pos.2) i.label i.level =
      Probe.mk (g * (h * i.pos.1), i.pos.2) i.label i.level
    rw [mul_assoc]

class Invariant (K : Set (Arrays Γ)) : Prop where
  mem : ∀ g x, x ∈ K → shift g x ∈ K

variable [Invariant K]

instance : Stable Γ (tests '' K) where
  stable g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨shift g x, Invariant.mem g x hx, rfl⟩

theorem decode_smul (hk : IsCompact K) (c : Codes (tests '' K)) (g : Γ) :
    (decode hk (g • c)).val = shift g⁻¹ (decode hk c).val :=
  compatible_unique (compatible_decode hk _) (fun i => compatible_decode hk c (g⁻¹ • i))

theorem amenable (hk : IsCompact K) (ha : ∀ x ∈ K, admissible x) :
    TopologicallyAmenable Γ (Codes (tests '' K)) := by
  intro F ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let i : Index Γ := (F, n)
  refine ⟨⟨fun c => (decode hk c).val (1, i),
    (continuous_apply _).comp (continuous_subtypeVal.comp (continuous_decode hk))⟩,
    fun c => (ha _ (decode hk c).property).1 _, fun g hg c => ?_⟩
  simp only [ContinuousMap.coe_mk, decode_smul, shift, mul_one]
  exact ((ha _ (decode hk c).property).2 i g hg).trans_lt hn

end Paper5.AmenableModel
