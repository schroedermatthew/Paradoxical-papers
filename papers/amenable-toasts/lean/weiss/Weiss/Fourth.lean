/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1, and with a weaker hypothesis. The README of this folder lists the changes. -/
import FOne.Menu
import Weiss.Fourth.Priority

/-! # A local random padding rule

Start with a dense menu of Borel centers from `FOne.denseCenters`. At every
vertex give ticket `i` the score stored in coordinate `i` at its center,
and use the center of the winning ticket. If each winner in the closed
neighborhood is a ticket whose center is constant there, all winners agree.

The only random input is a finite alphabet at each site. The bound holds
for uniform independent letters per color, even for a noninjective coloring.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss

section

variable {G X : Type*} [Group G] [MulAction G X]

/-- Failure of padding at the base point. From `s • x` the coordinate
for move `g` is the old coordinate for `g * s`. -/
def fourthBad {Ω : Type} (S : Finset G) (z : X → (G → Ω) → X)
    (x : X) (u : G → Ω) : Prop :=
  ∃ s ∈ S, z x u ≠ z (s • x) (fun g => u (g * s))

/-- Under a global labeling, passing the local test means that the realized
center map is constant on the closed ball when `1 ∈ S`. -/
theorem not_fourthBad_iff {Ω : Type} (S : Finset G) (z : X → (G → Ω) → X)
    (x : X) (f : X → Ω) :
    ¬ fourthBad S z x (fun g => f (g • x)) ↔
      ∀ y, FOne.Adj S x y → z x (fun g => f (g • x)) = z y (fun g => f (g • y)) := by
  simp [fourthBad, FOne.Adj, mul_smul]

namespace Fourth

variable {n k : ℕ}

/-- Read ticket scores at chosen displacements of the menu centers. -/
def rule (hn : 0 < n) (e : Fin k ≃ Scores n) (c : X → Fin n → X)
    (g : X → Fin n → G) (x : X) (u : G → Fin k) : X :=
  c x (winner hn (fun i => e (u (g x i)) i))

omit [Group G] [MulAction G X] in
theorem rule_local (hn : 0 < n) (e : Fin k ≃ Scores n) (c : X → Fin n → X)
    (g : X → Fin n → G) (D : Finset G) (hg : ∀ x i, g x i ∈ D)
    (x : X) (u v : G → Fin k) (h : ∀ a ∈ D, u a = v a) :
    rule hn e c g x u = rule hn e c g x v := by
  unfold rule
  congr 2
  funext i
  rw [h _ (hg x i)]

theorem bad_local {Ω : Type} {D S T : Finset G} (hD : D ⊆ T) (hDS : D * S ⊆ T)
    {z : X → (G → Ω) → X}
    (hloc : ∀ x u v, (∀ a ∈ D, u a = v a) → z x u = z x v)
    (x : X) (u v : G → Ω) (h : ∀ a ∈ T, u a = v a) :
    fourthBad S z x u ↔ fourthBad S z x v := by
  unfold fourthBad
  rw [hloc x u v (fun a ha => h a (hD ha))]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [hloc (s • x) (fun a => u (a * s)) (fun a => v (a * s))
    (fun a ha => h _ (hDS (mem_mul.mpr ⟨a, ha, s, hs, rfl⟩)))]

section Borel

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- Enumerate a fixed finite set of moves and read at the first one
realizing the desired center. No measurable structure on `G` is needed. -/
theorem read_moves (hm : ∀ a : G, Measurable (fun x : X => a • x))
    (k : ℕ) {D : Finset G} (hD : D.Nonempty) {c : X → Fin n → X}
    (hc : ∀ i, Measurable (fun x => c x i)) (hadj : ∀ x i, FOne.Adj D x (c x i)) :
    ∃ g : X → Fin n → G, (∀ x i, g x i ∈ D) ∧ (∀ x i, g x i • x = c x i) ∧
      ∀ i, Measurable (fun p : X × (G → Fin k) => p.2 (g p.1 i)) := by
  obtain ⟨w, hw⟩ := D.finite_toSet.countable.exists_eq_range (coe_nonempty.mpr hD)
  have hex (i : Fin n) (x : X) : ∃ j, w j • x = c x i := by
    obtain ⟨a, ha, he⟩ := hadj x i
    have ha' : a ∈ Set.range w := hw ▸ (show a ∈ (D : Set G) from ha)
    obtain ⟨j, rfl⟩ := ha'
    exact ⟨j, he⟩
  refine ⟨fun x i => w (Nat.find (hex i x)), ?_, fun x i => Nat.find_spec (hex i x), ?_⟩
  · intro x i
    change w _ ∈ (D : Set G)
    rw [hw]
    exact Set.mem_range_self _
  · intro i
    have hidx : Measurable (fun x => Nat.find (hex i x)) :=
      measurable_find (hex i) fun j => measurableSet_eq_fun (hm (w j)) (hc i)
    have hread : Measurable (fun p : ℕ × (G → Fin k) => p.2 (w p.1)) :=
      measurable_from_prod_countable_right fun j => measurable_pi_apply (w j)
    exact hread.comp ((hidx.comp measurable_fst).prodMk measurable_snd)

omit [Group G] [MulAction G X] [StandardBorelSpace X] in
theorem measurable_rule (hn : 0 < n) (e : Fin k ≃ Scores n)
    {c : X → Fin n → X} {g : X → Fin n → G}
    (hc : ∀ i, Measurable (fun x => c x i))
    (hg : ∀ i, Measurable (fun p : X × (G → Fin k) => p.2 (g p.1 i))) :
    Measurable (fun p : X × (G → Fin k) => rule hn e c g p.1 p.2) := by
  have hscore : Measurable (fun p : X × (G → Fin k) => fun i => e (p.2 (g p.1 i)) i) :=
    Measurable.of_eval fun i => (measurable_of_finite (fun a => e a i)).comp (hg i)
  have hsel : Measurable (fun p : Scores n × X => c p.2 (winner hn p.1)) :=
    measurable_from_prod_countable_right fun p => hc (winner hn p)
  exact hsel.comp (hscore.prodMk measurable_fst)

theorem measurable_bad (hm : ∀ a : G, Measurable (fun x : X => a • x))
    (S : Finset G) {Ω : Type} [MeasurableSpace Ω] {z : X → (G → Ω) → X}
    (hz : Measurable (fun p : X × (G → Ω) => z p.1 p.2)) (u : G → Ω) :
    MeasurableSet {x | fourthBad S z x u} := by
  have he : {x | fourthBad S z x u} =
      ⋃ s ∈ S, {x | z x u ≠ z (s • x) (fun a => u (a * s))} := by
    ext x
    simp [fourthBad]
  rw [he]
  refine S.measurableSet_biUnion fun s _ => ?_
  have h1 : Measurable (fun x => z x u) := hz.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable (fun x => z (s • x) (fun a => u (a * s))) :=
    hz.comp ((hm s).prodMk measurable_const)
  exact (measurableSet_eq_fun h1 h2).compl

end Borel

/-- The only exceptional assignments needed are those for which, at
some point of the ball, the chosen ticket changes center somewhere in
the ball. All other assignments pad the base point. -/
theorem bad_bound (hn : 0 < n) (e : Fin k ≃ Scores n)
    (S : Finset G) (hs : 1 ∈ S) (b : ℕ)
    (c : X → Fin n → X) (g : X → Fin n → G) (hg : ∀ x i, g x i • x = c x i)
    (x : X) (hd : S.card * b * 2 *
      (univ.filter fun i => ∃ y, FOne.Adj S x y ∧ c x i ≠ c y i).card ≤ n)
    (d : ℕ) (χ : X → Fin d) :
    b * (univ.filter fun σ : Fin d → Fin k =>
      fourthBad S (rule hn e c g) x (fun a => σ (χ (a • x)))).card ≤
        Fintype.card (Fin d → Fin k) := by
  let A := univ.filter fun i => ∃ y, FOne.Adj S x y ∧ c x i ≠ c y i
  let colors (y : X) (i : Fin n) := χ (c y i)
  let pick (y : X) (σ : Fin d → Fin k) := winner hn (scores e (colors y) σ)
  let W (s : G) := univ.filter fun σ => pick (s • x) σ ∈ A
  have eval_rule (y : X) (σ : Fin d → Fin k) :
      rule hn e c g y (fun a => σ (χ (a • y))) = c y (pick y σ) := by
    simp only [rule, hg]
    rfl
  have sub : (univ.filter fun σ : Fin d → Fin k =>
      fourthBad S (rule hn e c g) x (fun a => σ (χ (a • x)))) ⊆ S.biUnion W := by
    intro σ hσ
    by_contra hout
    have ok (s : G) (h : s ∈ S) : pick (s • x) σ ∉ A :=
      fun hbad => hout (mem_biUnion.mpr ⟨s, h, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩)
    have hx : pick x σ ∉ A := by simpa only [one_smul] using ok 1 hs
    refine (not_fourthBad_iff S (rule hn e c g) x (fun y => σ (χ y))).2 ?_ (mem_filter.mp hσ).2
    rintro _ ⟨s, h, rfl⟩
    have same (i : Fin n) (hi : i ∉ A) : c x i = c (s • x) i := by
      by_contra hdiff
      exact hi (mem_filter.mpr ⟨mem_univ _, s • x, ⟨s, h, rfl⟩, hdiff⟩)
    have agree (i : Fin n) (hi : i ∉ A) :
        scores e (colors x) σ i = scores e (colors (s • x)) σ i := by
      simp only [scores, colors, same i hi]
    have hw : pick x σ = pick (s • x) σ := winner_eq hn (agree _ hx) (agree _ (ok s h))
    rw [eval_rule, eval_rule, hw]
    exact same _ (ok s h)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show S.Nonempty from ⟨1, hs⟩))
  rw [← Nat.mul_assoc]
  calc
    _ ≤ S.card * b * ∑ s ∈ S, (W s).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ s ∈ S, S.card * b * (W s).card := mul_sum _ _ _
    _ ≤ ∑ _s ∈ S, Fintype.card (Fin d → Fin k) :=
      sum_le_sum fun s _ => avoid_bound hn e (colors (s • x)) A (S.card * b) hd
    _ = _ := by simp

end Fourth

end

open Fourth

variable {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- Local random padding with reciprocal error `1/b`. The finite symmetric
set `T` controls the displacement, the letter queries, and the whole failure
test. The estimate holds for every coloring of the orbit points. -/
theorem fourth_rule
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : FOne.Centers G X)
    (S : Finset G) (hs : FOne.SymmMoves S) (b : ℕ) (hb : 0 < b) :
    ∃ (T : Finset G) (k : ℕ) (_ : 0 < k) (z : X → (G → Fin k) → X),
      FOne.SymmMoves T ∧ S ⊆ T ∧
      Measurable (fun p : X × (G → Fin k) => z p.1 p.2) ∧
      (∀ x u, FOne.Adj T x (z x u)) ∧
      (∀ (x : X) (u v : G → Fin k), (∀ g ∈ T, u g = v g) → z x u = z x v) ∧
      (∀ u, MeasurableSet {x | fourthBad S z x u}) ∧
      (∀ (x : X) (u v : G → Fin k), (∀ g ∈ T, u g = v g) →
        (fourthBad S z x u ↔ fourthBad S z x v)) ∧
      ∀ (x : X) (d : ℕ) (χ : X → Fin d),
        (∑ σ : Fin d → Fin k, FOne.ind (fourthBad S z x (fun g => σ (χ (g • x))))) ≤
          (1 / (b : ℝ)) * (Fintype.card (Fin d → Fin k) : ℝ) := by
  obtain ⟨n, hn, F, c, hc, hadj, hd⟩ := FOne.denseCenters hm ha S hs (S.card * b * 2)
  let D := insert 1 F
  let T := D * S ∪ (D * S)⁻¹
  have hDS : D * S ⊆ T := subset_union_left
  have h1 : 1 ∈ D := mem_insert_self _ _
  have hD : D ⊆ T := (subset_mul_left D hs.1).trans hDS
  have hS : S ⊆ T := (subset_mul_right S h1).trans hDS
  have hsym : FOne.SymmMoves T := by
    refine ⟨hD h1, fun a ha' => ?_⟩
    rcases mem_union.mp ha' with h | h
    · exact mem_union_right _ (inv_mem_inv h)
    · exact mem_union_left _ (mem_inv'.mp h)
  let k := Fintype.card (Scores n)
  let e : Fin k ≃ Scores n := (Fintype.equivFin (Scores n)).symm
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨id⟩
  have hdisp (x : X) (i : Fin n) : FOne.Adj D x (c x i) := by
    obtain ⟨a, ha', he⟩ := hadj x i
    exact ⟨a, mem_insert_of_mem ha', he⟩
  obtain ⟨g, hg, he, hread⟩ := read_moves hm k ⟨1, h1⟩ hc hdisp
  have hz := measurable_rule hn e hc hread
  have hloc := rule_local hn e c g D hg
  refine ⟨T, k, hk, rule hn e c g, hsym, hS, hz, ?_, ?_,
    measurable_bad hm S hz, bad_local hD hDS hloc, ?_⟩
  · intro x u
    let i := winner hn (fun j => e (u (g x j)) j)
    exact ⟨g x i, hD (hg x i), he x i⟩
  · exact fun x u v h => hloc x u v (fun a ha' => h a (hD ha'))
  · intro x d χ
    have h := hd x
    unfold FOne.ind at h ⊢
    rw [sum_boole, ← Nat.cast_mul] at h
    rw [sum_boole, div_mul_eq_mul_div, one_mul, le_div_iff₀ (Nat.cast_pos.mpr hb),
      mul_comm, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (bad_bound hn e S hs.1 b c g he x (Nat.cast_le.mp h) d χ)

end Weiss
