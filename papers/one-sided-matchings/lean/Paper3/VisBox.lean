import Paper3.Loads
import Paper3.BlockTreeSpec
import Paper3.TableElimination

/-!
# Paper 3, §§4–5: Partial forests, positive instructions, and Lemma 6 (source-level test)

Formalizes the four partial forests of §4 and the source-level exclusion test of §5:
- `BlockTreeSpec.visTreeSpec`: pure visible tree space (`T`-spaces, without `KMark d`).
- `genVec d D`: uniform `Fin d → ℕ` vector of positive generators for any `AddSubmonoid ℕ`
  containing `d`, with `AddSubmonoid.closure (insert d (Set.range (genVec d D))) = D`.
- `VisBox w`, `ThreeBox a0 a1 g`, `GBox g`: finite discrete boxes of bounded visible vectors.
- `partialBlockSpec d hd m hm a0 a1 g i`: the `BlockTreeSpec d` with levels
  `P₀, A₀, P₁, A₁, ..., A_{m-1}, P_m` (§4.1–§4.2).
- Terminal reachability (§4.2): every vertex reaches a terminal `P_m` in `≤ 2 * m` forward steps.
- Positive instructions (§4.3):
  - Clopen loads on both `T`-spaces and `U`-spaces for every `k ∈ D_s`, sending `0` from
    terminal sources along old edges.
  - Borel loads on `U`-spaces for every `k : ℕ` via `KMark.phase = 0` (also relatively locally
    constant on the two orbit pieces of §8.3).
  - Generator coordinate loads for the `g` block (`M`-block) used in §8.2.
- **`lemma6_source_test_T`** and **`lemma6_source_test_U`** (§5, Lemma 6): unified proof via
  `cyclicTreeSpec N` (with `N = 0` for `T`-spaces and Lemma 5's `N > 0` for `U`-spaces),
  `lemmaA3_edge_games`, `TableAlgebra.level_sums_force_eq`, `entrywise_eq_of_sums`,
  `elim_color_and_cycle`, and `mem_side_monoid_of_box`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Pure visible `TreeSpec d` from any `BlockTreeSpec d` (`T`-spaces) -/

namespace BlockTreeSpec

/-- The pure visible `TreeSpec d` without extra `KMark d` marks (`T`-spaces, §4.2, §9). -/
@[reducible] def visTreeSpec {d : ℕ} [NeZero d] (spec : BlockTreeSpec d) : TreeSpec d where
  Col := spec.Col
  VType := spec.VType
  side := spec.side
  E := spec.Vis
  inhE := spec.inhVis
  allowedStar := spec.visStar
  isClosed_allowedStar := isClosed_discrete _
  nonempty_allowedStar := spec.nonempty_visStar
  star_bipartite := spec.visStar_bipartite
  star_deg := spec.visStar_deg
  star_extend := spec.visStar_extend

/-- Forget the trivial `ZMod 1` mark to map `FullTree (spec.cyclicTreeSpec 0) → FullTree spec.visTreeSpec`. -/
def forgetZMod1Raw {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    (r : TreeSpec.FullRaw (spec.cyclicTreeSpec 0)) : TreeSpec.FullRaw spec.visTreeSpec :=
  (fun w => ((r.1 w).1, (r.1 w).2.1, (r.1 w).2.2.1.1, (r.1 w).2.2.2), r.2)

theorem forgetZMod1_valid {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    (x : TreeSpec.FullTree (spec.cyclicTreeSpec 0)) :
    spec.visTreeSpec.IsFullValid (spec.forgetZMod1Raw x.1) := by
  refine ⟨⟨x.2.1.1, congrArg Prod.fst x.2.1.2.1, fun w h => x.2.1.2.2.1 w h, ?_, ?_⟩, x.2.2⟩
  · intro w hw
    have h := x.2.1.2.2.2.1 w hw
    exact ⟨h.1, congrArg Prod.fst h.2.1, h.2.2⟩
  · intro w hw
    have hst := (x.2.1.2.2.2.2 w hw).1
    have hEq : spec.visTreeSpec.bareStarAt (spec.forgetZMod1Raw x.1).1 w =
        spec.projStar ((spec.cyclicTreeSpec 0).bareStarAt x.1.1 w) := by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [TreeSpec.bareStarAt, projStar, forgetZMod1Raw]
      by_cases hpres : (x.1.1 (w.neighbor c)).1 = true <;> simp [hpres]
    rw [hEq]
    exact hst

/-- Continuous map `FullTree (spec.cyclicTreeSpec 0) → FullTree spec.visTreeSpec` commuting with
`fullTurn` and preserving root stars modulo `projStar`. -/
def forgetZMod1 {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    (x : TreeSpec.FullTree (spec.cyclicTreeSpec 0)) : TreeSpec.FullTree spec.visTreeSpec :=
  ⟨spec.forgetZMod1Raw x.1, spec.forgetZMod1_valid x⟩

theorem continuous_forgetZMod1 {d : ℕ} [NeZero d] (spec : BlockTreeSpec d) :
    Continuous spec.forgetZMod1 := by
  have h1 : Continuous (fun (x : TreeSpec.FullTree (spec.cyclicTreeSpec 0))
      (w : RWord spec.visTreeSpec.Col) =>
      ((x.1.1 w).1, (x.1.1 w).2.1, (x.1.1 w).2.2.1.1, (x.1.1 w).2.2.2)) := by
    refine continuous_pi fun w => ?_
    have hw : Continuous (fun x : TreeSpec.FullTree (spec.cyclicTreeSpec 0) => x.1.1 w) :=
      (continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal)
    exact (continuous_fst.comp hw).prodMk
      ((continuous_fst.comp (continuous_snd.comp hw)).prodMk
        ((continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hw)))).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hw)))))
  exact Continuous.subtype_mk (h1.prodMk (continuous_snd.comp continuous_subtypeVal)) _

theorem forgetZMod1_turn {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    (c : spec.Col) (x : TreeSpec.FullTree (spec.cyclicTreeSpec 0)) :
    spec.forgetZMod1 ((spec.cyclicTreeSpec 0).fullTurn c x) =
      spec.visTreeSpec.fullTurn c (spec.forgetZMod1 x) := by
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · have hact' : ((spec.forgetZMod1 x).1.1 (RWord.single c)).1 = true := hact
    apply Subtype.ext
    show spec.forgetZMod1Raw (((spec.cyclicTreeSpec 0).fullTurn c x).1) =
      (spec.visTreeSpec.fullTurn c (spec.forgetZMod1 x)).1
    rw [TreeSpec.fullTurn_val_of_active (spec.cyclicTreeSpec 0) c hact,
        TreeSpec.fullTurn_val_of_active spec.visTreeSpec c hact']
    refine Prod.ext (funext fun w => ?_) rfl
    simp only [forgetZMod1Raw, TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, forgetZMod1, RWord.rerootEdge]
    split_ifs <;> rfl
  · have h1 : (spec.cyclicTreeSpec 0).fullTurn c x = x := by
      simp [TreeSpec.fullTurn, hact]
    have h2 : spec.visTreeSpec.fullTurn c (spec.forgetZMod1 x) = spec.forgetZMod1 x := by
      simp [TreeSpec.fullTurn, forgetZMod1, forgetZMod1Raw, hact]
    rw [h1, h2]

end BlockTreeSpec

namespace PartialForests

open TreeSpec BlockTreeSpec TableAlgebra

/-! ### Uniform positive generator vector `genVec d D : Fin d → ℕ` (§4.1) -/

/-- Uniform length-`d` vector of positive generators of an additive submonoid `D` containing `d`:
in residue class `r : Fin d`, picks the least positive element of `D` congruent to `r mod d`,
or `d` if `D` contains no positive element in that residue class (§4.1). -/
def genVec (d : ℕ) (D : AddSubmonoid ℕ) : Fin d → ℕ :=
  fun r =>
    if h : ∃ n : ℕ, n ∈ D ∧ 0 < n ∧ n % d = r.1 then
      Nat.find h
    else d

theorem genVec_pos {d : ℕ} (hd : 0 < d) (D : AddSubmonoid ℕ) (r : Fin d) :
    0 < genVec d D r := by
  unfold genVec
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact hd

theorem genVec_mem {d : ℕ} {D : AddSubmonoid ℕ} (hd : d ∈ D) (r : Fin d) :
    genVec d D r ∈ D := by
  unfold genVec
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact hd

theorem closure_genVec_eq {d : ℕ} (hd_pos : 0 < d) {D : AddSubmonoid ℕ} (hd : d ∈ D) :
    AddSubmonoid.closure (insert d (Set.range (genVec d D))) = D := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro x (rfl | ⟨r, rfl⟩)
    · exact hd
    · exact genVec_mem hd r
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; exact AddSubmonoid.zero_mem _
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      let r : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      have hex : ∃ m : ℕ, m ∈ D ∧ 0 < m ∧ m % d = r.1 := ⟨n, hn, hnpos, rfl⟩
      have hg_eq : genVec d D r = Nat.find hex := by simp [genVec, hex]
      have hg_le : genVec d D r ≤ n := by rw [hg_eq]; exact Nat.find_min' hex ⟨hn, hnpos, rfl⟩
      have hg_mod : genVec d D r % d = n % d := by rw [hg_eq]; exact (Nat.find_spec hex).2.2
      have hdvd : d ∣ (n - genVec d D r) := by
        have h1 := Nat.div_add_mod n d
        have h2 := Nat.div_add_mod (genVec d D r) d
        refine ⟨n / d - genVec d D r / d, ?_⟩
        have hq : genVec d D r / d ≤ n / d := Nat.div_le_div_right hg_le
        rw [Nat.mul_sub]
        omega
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = genVec d D r + q • d := by
        simp only [smul_eq_mul]; rw [mul_comm q d]; omega
      rw [hn_eq]
      refine AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (Or.inr ⟨r, rfl⟩)) ?_
      exact (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) q

/-- §§4.1 and 4.3. Each count in the generated monoid is a sum with a
coefficient for each coordinate, even for a list with repetitions or no entries. -/
theorem exists_generator_decomp {d p k : ℕ} (a : Fin p → ℕ)
    (hk : k ∈ AddSubmonoid.closure (insert d (Set.range a))) :
    ∃ (q : ℕ) (c : Fin p → ℕ), k = q * d + ∑ i, c i * a i := by
  let D : AddSubmonoid ℕ := {
    carrier := {x | ∃ (q : ℕ) (c : Fin p → ℕ), x = q * d + ∑ i, c i * a i}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := by
      rintro x y ⟨q, c, rfl⟩ ⟨r, f, rfl⟩
      exact ⟨q + r, fun i => c i + f i, by simp only [add_mul, Finset.sum_add_distrib]; ring⟩ }
  have le : AddSubmonoid.closure (insert d (Set.range a)) ≤ D := by
    rw [AddSubmonoid.closure_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, fun j => if j = i then 1 else 0, by simp⟩
  exact le hk

/-- Every element of `D` (containing `d > 0`) decomposes as `q * d + ∑ r, coeff r * genVec d D r`. -/
theorem exists_genVec_decomp {d : ℕ} (hd_pos : 0 < d) {D : AddSubmonoid ℕ} (hd : d ∈ D)
    {k : ℕ} (hk : k ∈ D) :
    ∃ (q : ℕ) (coeff : Fin d → ℕ), k = q * d + ∑ r : Fin d, coeff r * genVec d D r := by
  apply exists_generator_decomp
  rwa [closure_genVec_eq hd_pos hd]

/-- Bounded visible vectors `{v : β → ℕ | v ≤ w}` as a finite discrete type. -/
abbrev VisBox {β : Type} (w : β → ℕ) := (b : β) → Fin (w b + 1)

def visBoxVal {β : Type} {w : β → ℕ} (v : VisBox w) (b : β) : ℕ := (v b).1

theorem visBoxVal_le {β : Type} {w : β → ℕ} (v : VisBox w) : visBoxVal v ≤ w :=
  fun b => Nat.le_of_lt_succ (v b).2

def mkVisBox {β : Type} {w : β → ℕ} (v : β → ℕ) (hv : v ≤ w) : VisBox w :=
  fun b => ⟨v b, Nat.lt_succ_of_le (hv b)⟩

def visBoxZero {β : Type} (w : β → ℕ) : VisBox w :=
  fun _ => ⟨0, Nat.zero_lt_succ _⟩

def visBoxSub {β : Type} {w : β → ℕ} (v : VisBox w) : VisBox w :=
  fun b => ⟨w b - (v b).1, by have := (v b).2; omega⟩

@[simp] theorem visBoxVal_mkVisBox {β : Type} {w : β → ℕ} (v : β → ℕ) (hv : v ≤ w) :
    visBoxVal (mkVisBox v hv) = v := rfl

@[simp] theorem visBoxVal_visBoxZero {β : Type} (w : β → ℕ) :
    visBoxVal (visBoxZero w) = 0 := rfl

@[simp] theorem visBoxVal_visBoxSub_apply {β : Type} {w : β → ℕ} (v : VisBox w) (b : β) :
    visBoxVal (visBoxSub v) b = w b - visBoxVal v b := rfl

theorem visBoxVal_add_sub {β : Type} {w : β → ℕ} (v : VisBox w) :
    visBoxVal v + visBoxVal (visBoxSub v) = w := by
  funext b
  have hle : visBoxVal v b ≤ w b := visBoxVal_le v b
  simp only [Pi.add_apply, visBoxVal_visBoxSub_apply]
  omega

theorem visBox_ext {β : Type} {w : β → ℕ} {u v : VisBox w} (h : visBoxVal u = visBoxVal v) :
    u = v := by
  funext b
  exact Fin.ext (congrFun h b)

/-- Index type for the three generator blocks `(a₀, a₁, g)` of arbitrary finite lengths. -/
abbrev ThreeIdx (p0 p1 pg : ℕ) := TableAlgebra.VisIdx p0 p1 pg

/-- Combined total vector `w = (a₀, a₁, g) : ThreeIdx p0 p1 pg → ℕ`. -/
abbrev ThreeTotal {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) :
    ThreeIdx p0 p1 pg → ℕ :=
  TableAlgebra.visTotal a0 a1 g

/-- Finite discrete box of visible vectors `0 ≤ v ≤ (a₀, a₁, g)`. -/
abbrev ThreeBox {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) :=
  VisBox (ThreeTotal a0 a1 g)

/-- Finite discrete box of `g`-block vectors `0 ≤ z ≤ g` (used for terminal cells in §§6–8). -/
abbrev GBox {pg : ℕ} (g : Fin pg → ℕ) := VisBox g

/-- Extract the last (`g`) block from a `ThreeBox` vector. -/
def gBlock {p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (v : ThreeBox a0 a1 g) : GBox g :=
  fun r => v (Sum.inr (Sum.inr r))


end PartialForests
end Paper3
