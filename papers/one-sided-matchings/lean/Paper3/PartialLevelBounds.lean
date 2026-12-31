import Paper3.EdgeGames
import Paper3.PartialSpec

/-!
# Paper 3, §5.1: Cyclic level stars and interface table inequalities (`lemma6_level_bounds`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-! ### §5: Lemma 6 (the test on the source levels) -/

/-- Construct an allowed star in `(partialBlockSpec ...).cyclicTreeSpec N` at level `lvl`
from an injective color map `C`, visible vectors `V`, forward/deleted index `a`,
cyclic base `t`, and block permutation `π : Equiv.Perm (Fin d)`. -/
def mkCyclicLevelStar {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (N : ℕ)
    (lvl : Fin (2 * m + 1)) (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox a0 a1 g)
    (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)) :
    ((partialBlockSpec d hd m hm a0 a1 g i).cyclicTreeSpec N).StarData :=
  (lvl, fun c =>
    match (mkLevelVisStar hm lvl C V a).2 c with
    | Sum.inl () => Sum.inl ()
    | Sum.inr (lvl', v) =>
      let r : Fin d := if h : ∃ j : Fin d, C j = c then Classical.choose h else ⟨0, by omega⟩
      Sum.inr (lvl', (v, t + ((π r).1 : ZMod (2 * N + 1)))))

theorem mkCyclicLevelStar_mem {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (N : ℕ)
    (lvl : Fin (2 * m + 1)) {C : Fin d → Fin (d + 1)} (_hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g) (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d))
    (hvis : mkLevelVisStar hm lvl C V a ∈ partialVisStar d m a0 a1 g i) :
    mkCyclicLevelStar hd hm N lvl C V a t π ∈
      ((partialBlockSpec d hd m hm a0 a1 g i).cyclicTreeSpec N).allowedStar := by
  let bspec := partialBlockSpec d hd m hm a0 a1 g i
  refine ⟨?_, ?_⟩
  · have hproj : bspec.projStar (mkCyclicLevelStar hd hm N lvl C V a t π) =
        mkLevelVisStar hm lvl C V a := by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [projStar, mkCyclicLevelStar]
      cases (mkLevelVisStar hm lvl C V a).2 c with
      | inl u => cases u; rfl
      | inr p => rcases p with ⟨lvl', v⟩; rfl
    rwa [hproj]
  · let pos : Fin (d + 1) → Fin d := fun c =>
      π (if h : ∃ j : Fin d, C j = c then Classical.choose h else ⟨0, by omega⟩)
    refine ⟨t, pos, ?_, ?_⟩
    · intro c₁ c₂ h1 h2 hne heq
      have hact (c : Fin (d + 1))
          (hc : ((mkCyclicLevelStar hd hm (i := i) N lvl C V a t π).2 c).isRight = true) :
          ∃ j : Fin d, C j = c := by
        by_contra hno; push Not at hno
        simp [mkCyclicLevelStar, mkLevelVisStar_apply_not_mem hm lvl C V a hno] at hc
      have he1 := hact c₁ h1
      have he2 := hact c₂ h2
      have hpinj := π.injective heq
      simp only [dite_eq_left he1, dite_eq_left he2] at hpinj
      exact hne ((Classical.choose_spec he1).symm.trans (by rw [hpinj]; exact Classical.choose_spec he2))
    · intro c lvl' vis m' hm'
      simp only [mkCyclicLevelStar] at hm'
      cases hv : (mkLevelVisStar hm lvl C V a).2 c with
      | inl _ => rw [hv] at hm'; cases hm'
      | inr p =>
        rw [hv] at hm'
        have h2 := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm')).2).2
        rw [← h2]


/-- Extract the interface tables `xval` (on `P_j A_j`) and `yval` (on `A_j P_{j+1}`)
from a Lemma A.3 table `val` and verify the `P₀`, `A_j`, and `P_{j+1}` star inequalities (§5.1). -/
theorem lemma6_level_bounds {d m N k p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (s : Bool) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (val : EdgeKind ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) s → ℕ)
    (hval_lo : ∀ st (hst : st ∈ ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).allowedStar)
      (hside : levelSide (!s) st.1 = s),
      k ≤ ∑ idx : StarIdx ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) st,
        val ⟨idx.1, st.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).2,
          hside,
          by
            have hbip := ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).star_bipartite
              st hst idx.1 _ _ (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx)
            change levelSide (!s) _ = !levelSide (!s) st.1 at hbip
            rw [hside] at hbip; exact hbip,
          ⟨st, hst, rfl, ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx⟩⟩)
    (hval_hi : ∀ st (hst : st ∈ ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).allowedStar)
      (hside : levelSide (!s) st.1 = !s),
      (∑ idx : StarIdx ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) st,
        val ⟨idx.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).1,
          st.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).2,
          by
            have hbip := ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).star_bipartite
              st hst idx.1 _ _ (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx)
            change levelSide (!s) _ = !levelSide (!s) st.1 at hbip
            rw [hside, Bool.not_not] at hbip; exact hbip,
          hside,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).extHR st hst idx).hex⟩) ≤ k) :
    ∃ (xval yval : Fin m → Fin (d + 1) → ThreeBox a0 a1 g → ZMod (2 * N + 1) → ℕ),
      (∀ {C : Fin d → Fin (d + 1)}, Function.Injective C →
        ∀ {V : Fin d → ThreeBox a0 a1 g}, VisAdmissible a0 a1 g (!s) (fun r => visBoxVal (V r)) →
        ∀ (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
          ∑ r : Fin d, xval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) ≤ k) ∧
      (∀ (j : Fin m) {C : Fin d → Fin (d + 1)}, Function.Injective C →
        ∀ {V : Fin d → ThreeBox a0 a1 g}, VisAdmissible a0 a1 g s (fun r => visBoxVal (V r)) →
        ∀ (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
          k ≤ (∑ r ∈ Finset.univ.erase a, xval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) +
              yval j (C a) (V a) (t + ((π a).1 : ZMod (2 * N + 1)))) ∧
      (∀ (j : Fin m) {C : Fin d → Fin (d + 1)}, Function.Injective C →
        ∀ {V : Fin d → ThreeBox a0 a1 g}, (∑ r : Fin d, visBoxVal (V r)) = ThreeTotal a0 a1 g →
        ∀ (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
          (∑ r ∈ Finset.univ.erase a, yval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) +
            (if hj : j.1 + 1 < m then xval ⟨j.1 + 1, hj⟩ (C a) (V a) (t + ((π a).1 : ZMod (2 * N + 1))) else 0) ≤ k) := by
  let bspec := partialBlockSpec d hd m hm a0 a1 g (!s)
  let cspec := bspec.cyclicTreeSpec N
  have hEK_ext : ∀ κ₁ κ₂ : EdgeKind cspec s,
      κ₁.col = κ₂.col → κ₁.src = κ₂.src → κ₁.tgt = κ₂.tgt → κ₁.mark = κ₂.mark → κ₁ = κ₂ := by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl; rfl
  -- Level helpers: `lvlP j = 2 * j` (side `!s`), `lvlA j = 2 * j + 1` (side `s`).
  let lvlP (j : Fin (m + 1)) : Fin (2 * m + 1) := ⟨2 * j.1, by omega⟩
  let lvlA (j : Fin m) : Fin (2 * m + 1) := ⟨2 * j.1 + 1, by omega⟩
  have hsideP : ∀ j : Fin (m + 1), levelSide (!s) (lvlP j) = !s := fun j => by
    simp [levelSide, lvlP]
  have hsideA : ∀ j : Fin m, levelSide (!s) (lvlA j) = s := fun j => by
    simp [levelSide, lvlA]
  -- Existence of allowed stars realizing every `(c, v, t)` on `P_j A_j` (`x_j`) and `A_j P_{j+1}` (`y_j`).
  have hex_PA : ∀ (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)),
      ∃ st ∈ cspec.allowedStar, st.1 = lvlA j ∧ st.2 c = Sum.inr (lvlP ⟨j.1, by omega⟩, (v, t)) := by
    intro j c v t
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    have hC0 : C ⟨0, by omega⟩ = c := by simp [C, placeFirst]
    let V := pairFullVec (d := d) v
    let a : Fin d := ⟨1, by omega⟩
    let st := mkCyclicLevelStar hd hm (i := !s) N (lvlA j) C V a t (Equiv.refl _)
    have hvis : mkLevelVisStar hm (lvlA j) C V a ∈ partialVisStar d m a0 a1 g (!s) :=
      mkLevelVisStar_mem hm (lvlA j) hC V a
        (fun _ => visAdmissible_of_full (sum_pairFullVec hd v) _) (fun h => by simp [lvlA] at h; omega)
    refine ⟨st, mkCyclicLevelStar_mem hd hm N (lvlA j) hC V a t (Equiv.refl _) hvis, rfl, ?_⟩
    have hex0 : ∃ r : Fin d, C r = c := ⟨⟨0, by omega⟩, hC0⟩
    have hch0 : Classical.choose hex0 = ⟨0, by omega⟩ := hC ((Classical.choose_spec hex0).trans hC0.symm)
    have hvis0 : (mkLevelVisStar hm (lvlA j) C V a).2 c =
        Sum.inr (lvlP ⟨j.1, by omega⟩, v) := by
      have h0 : (lvlA j).1 ≠ 0 := by simp [lvlA]
      have htm : (lvlA j).1 ≠ 2 * m := by simp [lvlA]; omega
      have h0a : (⟨0, by omega⟩ : Fin d) ≠ a := by simp [a, Fin.ext_iff]
      have hpred : (⟨(lvlA j).1 - 1, by omega⟩ : Fin (2 * m + 1)) = lvlP ⟨j.1, by omega⟩ :=
        Fin.ext (by simp [lvlA, lvlP])
      have hV0 : V ⟨0, by omega⟩ = v := by simp [V, pairFullVec]
      have h : (mkLevelVisStar hm (lvlA j) C V a).2 (C ⟨0, by omega⟩) = _ :=
        mkLevelVisStar_apply hm (lvlA j) hC V a ⟨0, by omega⟩
      rw [hC0, hV0] at h
      simp only [h0, htm, h0a, hpred, ↓reduceDIte, ↓reduceIte] at h
      exact h
    simp [st, mkCyclicLevelStar, hvis0, hex0, hch0]
  have hex_AP : ∀ (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)),
      ∃ st ∈ cspec.allowedStar, st.1 = lvlA j ∧ st.2 c = Sum.inr (lvlP ⟨j.1 + 1, by omega⟩, (v, t)) := by
    intro j c v t
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    have hC0 : C ⟨0, by omega⟩ = c := by simp [C, placeFirst]
    let V := pairFullVec (d := d) v
    let a : Fin d := ⟨0, by omega⟩
    let st := mkCyclicLevelStar hd hm (i := !s) N (lvlA j) C V a t (Equiv.refl _)
    have hvis : mkLevelVisStar hm (lvlA j) C V a ∈ partialVisStar d m a0 a1 g (!s) :=
      mkLevelVisStar_mem hm (lvlA j) hC V a
        (fun _ => visAdmissible_of_full (sum_pairFullVec hd v) _) (fun h => by simp [lvlA] at h; omega)
    refine ⟨st, mkCyclicLevelStar_mem hd hm N (lvlA j) hC V a t (Equiv.refl _) hvis, rfl, ?_⟩
    have hex0 : ∃ r : Fin d, C r = c := ⟨⟨0, by omega⟩, hC0⟩
    have hch0 : Classical.choose hex0 = ⟨0, by omega⟩ := hC ((Classical.choose_spec hex0).trans hC0.symm)
    have hvis0 : (mkLevelVisStar hm (lvlA j) C V a).2 c =
        Sum.inr (lvlP ⟨j.1 + 1, by omega⟩, v) := by
      have h0 : (lvlA j).1 ≠ 0 := by simp [lvlA]
      have htm : (lvlA j).1 ≠ 2 * m := by simp [lvlA]; omega
      have hsucc : (⟨(lvlA j).1 + 1, by omega⟩ : Fin (2 * m + 1)) = lvlP ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp [lvlA, lvlP]; omega)
      have hV0 : V ⟨0, by omega⟩ = v := by simp [V, pairFullVec]
      have h : (mkLevelVisStar hm (lvlA j) C V a).2 (C ⟨0, by omega⟩) = _ :=
        mkLevelVisStar_apply hm (lvlA j) hC V a ⟨0, by omega⟩
      rw [hC0, hV0] at h
      simp only [h0, htm, a, hsucc, ↓reduceDIte, ↓reduceIte] at h
      exact h
    simp [st, mkCyclicLevelStar, hvis0, hex0, hch0]
  -- Define `x j` (on `P_j A_j`) and `y j` (on `A_j P_{j+1}`) from `val`!
  let kindPA (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)) :
      EdgeKind cspec s :=
    ⟨c, lvlA j, lvlP ⟨j.1, by omega⟩, (v, t), hsideA j, hsideP ⟨j.1, by omega⟩, hex_PA j c v t⟩
  let kindAP (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)) :
      EdgeKind cspec s :=
    ⟨c, lvlA j, lvlP ⟨j.1 + 1, by omega⟩, (v, t), hsideA j, hsideP ⟨j.1 + 1, by omega⟩, hex_AP j c v t⟩
  let xval (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)) : ℕ :=
    val (kindPA j c v t)
  let yval (j : Fin m) (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)) : ℕ :=
    val (kindAP j c v t)
  -- Star-evaluation inequalities for ANY injective `C`, `V`, `a`, `t`, `π`:
  -- 1. At `P_0` (side `!s`): sum of `xval 0` ≤ `k` for any `!s`-admissible `V`!
  have hP0_le : ∀ {C : Fin d → Fin (d + 1)} (_hC : Function.Injective C)
      {V : Fin d → ThreeBox a0 a1 g} (hadm : VisAdmissible a0 a1 g (!s) (fun r => visBoxVal (V r)))
      (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      ∑ r : Fin d, xval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) ≤ k := by
    intro C hC V hadm t π
    let st := mkCyclicLevelStar hd hm (i := !s) N (lvlP ⟨0, by omega⟩) C V ⟨0, by omega⟩ t π
    have hvis : mkLevelVisStar hm (lvlP ⟨0, by omega⟩) C V ⟨0, by omega⟩ ∈ partialVisStar d m a0 a1 g (!s) :=
      mkLevelVisStar_mem hm (lvlP ⟨0, by omega⟩) hC V ⟨0, by omega⟩
        (fun _ => by simpa [hsideP] using hadm) (fun h => by simp [lvlP] at h; omega)
    have hst := mkCyclicLevelStar_mem hd hm N (lvlP ⟨0, by omega⟩) hC V ⟨0, by omega⟩ t π hvis
    have hhi := hval_hi st hst (hsideP ⟨0, by omega⟩)
    have hbij : (∑ idx : StarIdx cspec st,
          val ⟨idx.1, (cspec.starEnd st idx).1, st.1, (cspec.starEnd st idx).2,
            by
              have hbip := cspec.star_bipartite st hst idx.1 _ _ (cspec.starEnd_spec st idx)
              rw [show cspec.side st.1 = !s from hsideP ⟨0, by omega⟩, Bool.not_not] at hbip; exact hbip,
            hsideP ⟨0, by omega⟩, (cspec.extHR st hst idx).hex⟩) =
        ∑ r : Fin d, xval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
      have hex_idx : ∀ idx : StarIdx cspec st, ∃ r : Fin d, C r = idx.1 := fun idx => by
        by_contra hno; push Not at hno
        have h2 := idx.2
        simp [st, mkCyclicLevelStar, mkLevelVisStar_apply_not_mem hm _ C V _ hno] at h2
      refine Finset.sum_bij (fun idx _ => Classical.choose (hex_idx idx))
        (fun _ _ => Finset.mem_univ _)
        (fun idx₁ _ idx₂ _ heq => Subtype.ext
          ((Classical.choose_spec (hex_idx idx₁)).symm.trans (by rw [heq]; exact Classical.choose_spec (hex_idx idx₂))))
        (fun r _ => ⟨⟨C r, by
          simp [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V _ r, lvlP]⟩,
          Finset.mem_univ _, hC (Classical.choose_spec (hex_idx _))⟩)
        (fun idx _ => by
          let r := Classical.choose (hex_idx idx)
          have hcr : C r = idx.1 := Classical.choose_spec (hex_idx idx)
          have hse : cspec.starEnd st idx = (lvlA ⟨0, hm⟩, (V r, t + ((π r).1 : ZMod (2 * N + 1)))) := by
            have hspec := cspec.starEnd_spec st idx
            rw [← hcr] at hspec
            have hexr : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
            have hchr : Classical.choose hexr = r := hC (Classical.choose_spec hexr)
            have h0p : (lvlP ⟨0, by omega⟩).1 = 0 := by simp [lvlP]
            have h1a : (⟨1, by omega⟩ : Fin (2 * m + 1)) = lvlA ⟨0, hm⟩ := Fin.ext (by simp [lvlA])
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V _ r, h0p,
              ↓reduceDIte, dite_eq_left hexr, hchr, h1a, Sum.inr.injEq] at hspec
            exact hspec.symm
          exact congrArg val (hEK_ext _ _ hcr.symm (congrArg Prod.fst hse) rfl (congrArg Prod.snd hse)))
    rwa [hbij] at hhi
  -- 2. At `A_j` (side `s`): for any `s`-admissible `V` and forward slot `a`,
  --    `k ≤ ∑_{r ≠ a} xval j r + yval j a`!
  have hAj_ge : ∀ (j : Fin m) {C : Fin d → Fin (d + 1)} (_hC : Function.Injective C)
      {V : Fin d → ThreeBox a0 a1 g} (hadm : VisAdmissible a0 a1 g s (fun r => visBoxVal (V r)))
      (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      k ≤ (∑ r ∈ Finset.univ.erase a, xval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) +
          yval j (C a) (V a) (t + ((π a).1 : ZMod (2 * N + 1))) := by
    intro j C hC V hadm a t π
    let st := mkCyclicLevelStar hd hm (i := !s) N (lvlA j) C V a t π
    have hvis : mkLevelVisStar hm (lvlA j) C V a ∈ partialVisStar d m a0 a1 g (!s) :=
      mkLevelVisStar_mem hm (lvlA j) hC V a
        (fun _ => by simpa [hsideA] using hadm) (fun h => by simp [lvlA] at h; omega)
    have hst := mkCyclicLevelStar_mem hd hm N (lvlA j) hC V a t π hvis
    have hlo := hval_lo st hst (hsideA j)
    have h0 : (lvlA j).1 ≠ 0 := by simp [lvlA]
    have htm : (lvlA j).1 ≠ 2 * m := by simp [lvlA]; omega
    have hbij : (∑ idx : StarIdx cspec st,
          val ⟨idx.1, st.1, (cspec.starEnd st idx).1, (cspec.starEnd st idx).2,
            hsideA j,
            by
              have hbip := cspec.star_bipartite st hst idx.1 _ _ (cspec.starEnd_spec st idx)
              rw [show cspec.side st.1 = s from hsideA j] at hbip; exact hbip,
            ⟨st, hst, rfl, cspec.starEnd_spec st idx⟩⟩) =
        ∑ r : Fin d, if r = a then yval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))
          else xval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
      have hex_idx : ∀ idx : StarIdx cspec st, ∃ r : Fin d, C r = idx.1 := fun idx => by
        by_contra hno; push Not at hno
        have h2 := idx.2
        simp [st, mkCyclicLevelStar, mkLevelVisStar_apply_not_mem hm _ C V _ hno] at h2
      refine Finset.sum_bij (fun idx _ => Classical.choose (hex_idx idx))
        (fun _ _ => Finset.mem_univ _)
        (fun idx₁ _ idx₂ _ heq => Subtype.ext
          ((Classical.choose_spec (hex_idx idx₁)).symm.trans (by rw [heq]; exact Classical.choose_spec (hex_idx idx₂))))
        (fun r _ => ⟨⟨C r, by
          by_cases hra : r = a
          · simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte]
            rw [ite_eq_left hra]; exact rfl
          · simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte]
            rw [ite_eq_right hra]; exact rfl⟩,
          Finset.mem_univ _, hC (Classical.choose_spec (hex_idx _))⟩)
        (fun idx _ => by
          let r := Classical.choose (hex_idx idx)
          have hcr : C r = idx.1 := Classical.choose_spec (hex_idx idx)
          have hexr : ∃ u : Fin d, C u = C r := ⟨r, rfl⟩
          have hchr : Classical.choose hexr = r := hC (Classical.choose_spec hexr)
          have hspec := cspec.starEnd_spec st idx
          rw [← hcr] at hspec
          by_cases hra : r = a
          · have hsucc : (⟨(lvlA j).1 + 1, by omega⟩ : Fin (2 * m + 1)) = lvlP ⟨j.1 + 1, by omega⟩ :=
              Fin.ext (by simp [lvlA, lvlP]; omega)
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte] at hspec
            rw [ite_eq_left hra] at hspec
            simp only [dite_eq_left hexr, hchr, hsucc, Sum.inr.injEq] at hspec
            rw [ite_eq_left hra]
            exact congrArg val (hEK_ext _ _ hcr.symm rfl (congrArg Prod.fst hspec.symm)
              (congrArg Prod.snd hspec.symm))
          · have hpred : (⟨(lvlA j).1 - 1, by omega⟩ : Fin (2 * m + 1)) = lvlP ⟨j.1, by omega⟩ :=
              Fin.ext (by simp [lvlA, lvlP])
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte] at hspec
            rw [ite_eq_right hra] at hspec
            simp only [dite_eq_left hexr, hchr, hpred, Sum.inr.injEq] at hspec
            rw [ite_eq_right hra]
            exact congrArg val (hEK_ext _ _ hcr.symm rfl (congrArg Prod.fst hspec.symm)
              (congrArg Prod.snd hspec.symm)))
    rw [hbij, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hlo
    simpa [Finset.sum_congr rfl fun r hr => ite_eq_right (Finset.mem_erase.mp hr).1] using hlo
  -- 3. At `P_{j+1}` (side `!s`): for any full `V` and index `a`,
  --    `∑_{r ≠ a} yval j r + (if j+1 < m then xval (j+1) a else 0) ≤ k`!
  have hPj1_le : ∀ (j : Fin m) {C : Fin d → Fin (d + 1)} (_hC : Function.Injective C)
      {V : Fin d → ThreeBox a0 a1 g} (hfull : (∑ r : Fin d, visBoxVal (V r)) = ThreeTotal a0 a1 g)
      (a : Fin d) (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      (∑ r ∈ Finset.univ.erase a, yval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) +
        (if hj : j.1 + 1 < m then xval ⟨j.1 + 1, hj⟩ (C a) (V a) (t + ((π a).1 : ZMod (2 * N + 1))) else 0) ≤ k := by
    intro j C hC V hfull a t π
    let st := mkCyclicLevelStar hd hm (i := !s) N (lvlP ⟨j.1 + 1, by omega⟩) C V a t π
    have hvis : mkLevelVisStar hm (lvlP ⟨j.1 + 1, by omega⟩) C V a ∈ partialVisStar d m a0 a1 g (!s) :=
      mkLevelVisStar_mem hm (lvlP ⟨j.1 + 1, by omega⟩) hC V a
        (fun _ => visAdmissible_of_full hfull _)
        (fun _ b => by
          calc ∑ r ∈ Finset.univ.erase a, visBoxVal (V r) b
              ≤ ∑ r : Fin d, visBoxVal (V r) b := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = ThreeTotal a0 a1 g b := by simpa [Finset.sum_apply] using congrFun hfull b)
    have hst := mkCyclicLevelStar_mem hd hm N (lvlP ⟨j.1 + 1, by omega⟩) hC V a t π hvis
    have hhi := hval_hi st hst (hsideP ⟨j.1 + 1, by omega⟩)
    have h0 : (lvlP ⟨j.1 + 1, by omega⟩).1 ≠ 0 := by simp [lvlP]
    by_cases hj : j.1 + 1 < m
    · have htm : (lvlP ⟨j.1 + 1, by omega⟩).1 ≠ 2 * m := by simp [lvlP]; omega
      have hbij : (∑ idx : StarIdx cspec st,
            val ⟨idx.1, (cspec.starEnd st idx).1, st.1, (cspec.starEnd st idx).2,
              by
                have hbip := cspec.star_bipartite st hst idx.1 _ _ (cspec.starEnd_spec st idx)
                rw [show cspec.side st.1 = !s from hsideP ⟨j.1 + 1, by omega⟩, Bool.not_not] at hbip; exact hbip,
              hsideP ⟨j.1 + 1, by omega⟩, (cspec.extHR st hst idx).hex⟩) =
          ∑ r : Fin d, if r = a then xval ⟨j.1 + 1, hj⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))
            else yval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
        have hex_idx : ∀ idx : StarIdx cspec st, ∃ r : Fin d, C r = idx.1 := fun idx => by
          by_contra hno; push Not at hno
          have h2 := idx.2
          simp [st, mkCyclicLevelStar, mkLevelVisStar_apply_not_mem hm _ C V _ hno] at h2
        refine Finset.sum_bij (fun idx _ => Classical.choose (hex_idx idx))
          (fun _ _ => Finset.mem_univ _)
          (fun idx₁ _ idx₂ _ heq => Subtype.ext
            ((Classical.choose_spec (hex_idx idx₁)).symm.trans (by rw [heq]; exact Classical.choose_spec (hex_idx idx₂))))
          (fun r _ => ⟨⟨C r, by
            by_cases hra : r = a
            · simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte]
              rw [ite_eq_left hra]; exact rfl
            · simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte]
              rw [ite_eq_right hra]; exact rfl⟩,
            Finset.mem_univ _, hC (Classical.choose_spec (hex_idx _))⟩)
          (fun idx _ => by
            let r := Classical.choose (hex_idx idx)
            have hcr : C r = idx.1 := Classical.choose_spec (hex_idx idx)
            have hexr : ∃ u : Fin d, C u = C r := ⟨r, rfl⟩
            have hchr : Classical.choose hexr = r := hC (Classical.choose_spec hexr)
            have hspec := cspec.starEnd_spec st idx
            rw [← hcr] at hspec
            by_cases hra : r = a
            · have hsucc : (⟨(lvlP ⟨j.1 + 1, by omega⟩).1 + 1, by omega⟩ : Fin (2 * m + 1)) =
                  lvlA ⟨j.1 + 1, hj⟩ := Fin.ext (by simp [lvlP, lvlA])
              simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte] at hspec
              rw [ite_eq_left hra] at hspec
              simp only [dite_eq_left hexr, hchr, hsucc, Sum.inr.injEq] at hspec
              rw [ite_eq_left hra]
              exact congrArg val (hEK_ext _ _ hcr.symm (congrArg Prod.fst hspec.symm) rfl
                (congrArg Prod.snd hspec.symm))
            · have hpred : (⟨(lvlP ⟨j.1 + 1, by omega⟩).1 - 1, by omega⟩ : Fin (2 * m + 1)) =
                  lvlA j := Fin.ext (by simp [lvlP, lvlA]; omega)
              simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, htm, ↓reduceDIte] at hspec
              rw [ite_eq_right hra] at hspec
              simp only [dite_eq_left hexr, hchr, hpred, Sum.inr.injEq] at hspec
              rw [ite_eq_right hra]
              exact congrArg val (hEK_ext _ _ hcr.symm (congrArg Prod.fst hspec.symm) rfl
                (congrArg Prod.snd hspec.symm)))
      rw [hbij, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hhi
      simp only [hj, ↓reduceDIte]
      simpa [Finset.sum_congr rfl fun r hr => ite_eq_right (Finset.mem_erase.mp hr).1] using hhi
    · have htm : (lvlP ⟨j.1 + 1, by omega⟩).1 = 2 * m := by simp [lvlP]; omega
      have hbij : (∑ idx : StarIdx cspec st,
            val ⟨idx.1, (cspec.starEnd st idx).1, st.1, (cspec.starEnd st idx).2,
              by
                have hbip := cspec.star_bipartite st hst idx.1 _ _ (cspec.starEnd_spec st idx)
                rw [show cspec.side st.1 = !s from hsideP ⟨j.1 + 1, by omega⟩, Bool.not_not] at hbip; exact hbip,
              hsideP ⟨j.1 + 1, by omega⟩, (cspec.extHR st hst idx).hex⟩) =
          ∑ r ∈ Finset.univ.erase a, yval j (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
        have hex_idx : ∀ idx : StarIdx cspec st, ∃ r : Fin d, C r = idx.1 := fun idx => by
          by_contra hno; push Not at hno
          have h2 := idx.2
          simp [st, mkCyclicLevelStar, mkLevelVisStar_apply_not_mem hm _ C V _ hno] at h2
        refine Finset.sum_bij (fun idx _ => Classical.choose (hex_idx idx))
          (fun idx _ => by
            let r := Classical.choose (hex_idx idx)
            have hcr : C r = idx.1 := Classical.choose_spec (hex_idx idx)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hra
            have h2 := idx.2
            rw [← hcr] at h2
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, ↓reduceDIte] at h2
            simp only [htm, ↓reduceDIte] at h2
            rw [ite_eq_left hra] at h2
            cases h2)
          (fun idx₁ _ idx₂ _ heq => Subtype.ext
            ((Classical.choose_spec (hex_idx idx₁)).symm.trans (by rw [heq]; exact Classical.choose_spec (hex_idx idx₂))))
          (fun r hr => ⟨⟨C r, by
            have hra : r ≠ a := (Finset.mem_erase.mp hr).1
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, ↓reduceDIte]
            simp only [htm, hra, ↓reduceDIte, ↓reduceIte, Sum.isRight_inr]⟩,
            Finset.mem_univ _, hC (Classical.choose_spec (hex_idx _))⟩)
          (fun idx _ => by
            let r := Classical.choose (hex_idx idx)
            have hcr : C r = idx.1 := Classical.choose_spec (hex_idx idx)
            have hra : r ≠ a := fun h => by
              have h2 := idx.2; rw [← hcr] at h2
              simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, ↓reduceDIte] at h2
              simp only [htm, ↓reduceDIte] at h2
              rw [ite_eq_left h] at h2
              cases h2
            have hexr : ∃ u : Fin d, C u = C r := ⟨r, rfl⟩
            have hchr : Classical.choose hexr = r := hC (Classical.choose_spec hexr)
            have hspec := cspec.starEnd_spec st idx
            rw [← hcr] at hspec
            have hpred : (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) =
                lvlA j := Fin.ext (by simp [lvlA]; omega)
            simp only [st, mkCyclicLevelStar, mkLevelVisStar_apply hm _ hC V a r, h0, ↓reduceDIte] at hspec
            simp only [htm, hra, ↓reduceDIte, ↓reduceIte, dite_eq_left hexr, hchr, hpred, Sum.inr.injEq] at hspec
            exact congrArg val (hEK_ext _ _ hcr.symm (congrArg Prod.fst hspec.symm) rfl
              (congrArg Prod.snd hspec.symm)))
      simpa only [dite_eq_right hj, add_zero, ← hbij] using hhi
  exact ⟨xval, yval, hP0_le, hAj_ge, hPj1_le⟩

end PartialForests
end Paper3
