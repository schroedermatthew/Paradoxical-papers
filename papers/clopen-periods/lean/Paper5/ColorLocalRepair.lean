import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.LocallyConstant.Basic
import Paper5.ColorRepair

/-!
# Continuous repair with uniformly finite support (§14.3)

A correction at one parameter remains valid where the original defect
agrees on its finite support and the changed edges retain their original
values and stay outside the holes. A finite clopen cover selects a
locally constant correction on the whole compact parameter space.
-/

noncomputable section
namespace Paper5.Cayley

open Set Filter Topology
open scoped Classical

variable {Γ Z : Type*} [Group Γ] [TopologicalSpace Z] [CompactSpace Z]

private theorem clopen_choice (U : Z → Set Z) (hu : ∀ z, IsClopen (U z))
    (hz : ∀ z, z ∈ U z) : ∃ p : Z → Z, IsLocallyConstant p ∧ ∀ z, z ∈ U (p z) := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun z => (hu z).isOpen)
    (fun z _ => mem_iUnion.mpr ⟨z, hz z⟩)
  have sel (D : Finset Z) : ∃ p : Z → Z, IsLocallyConstant p ∧
      ∀ i ∈ D, ∀ z ∈ U i, z ∈ U (p z) := by
    induction D using Finset.induction_on with
    | empty =>
      cases isEmpty_or_nonempty Z with
      | inl h => exact ⟨id, fun _ => by simp, by simp⟩
      | inr h => exact ⟨_, IsLocallyConstant.const (Classical.choice h), by simp⟩
    | @insert i D _ ih =>
      obtain ⟨p, hp, he⟩ := ih
      let q := fun z => if z ∈ U i then i else p z
      refine ⟨q, ?_, ?_⟩
      · apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro z
        by_cases h : z ∈ U i
        · filter_upwards [(hu i).isOpen.mem_nhds h] with y hy
          simp [q, h, hy]
        · filter_upwards [(hu i).compl.isOpen.mem_nhds h, hp.eventually_eq z] with y hy hy'
          change y ∉ U i at hy
          simp [q, h, hy, hy']
      · intro j hj z h
        by_cases h' : z ∈ U i
        · simp [q, h']
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (h' h).elim
          · simpa [q, h'] using he j hj z h
  obtain ⟨p, hp, he⟩ := sel F
  refine ⟨p, hp, fun z => ?_⟩
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact he i hi z h

variable {S T : Finset Γ} {C k : ℤ}

/-- The supported corrections form a finite family even if the input
space is uncountable. The repaired flow varies continuously. -/
theorem continuous_repair (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (f : Z → Γ → Γ → ℤ)
    (hc : Continuous f) (P : Z → Set Γ) (hp : ∀ x, IsClopen {z | x ∈ P z})
    (hf : ∀ z, Valid S C (f z))
    {l : ℝ} (hg : ∀ z, Good S (C : ℝ) l (P z)) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hcross : ∀ z, Crosses S C (P z) (f z)) (hbal : ∀ z, Balanced S k (P z) (f z) T) :
    ∃ g : Z → Γ → Γ → ℤ, Continuous g ∧ IsLocallyConstant (fun z => g z - f z) ∧
      {e : Γ × Γ | ∃ z, g z e.1 e.2 ≠ f z e.1 e.2}.Finite ∧
      (∀ z, Valid S C (g z) ∧ Modifies S (P z) (f z) (g z) ∧ ∀ x, divAt S (g z) x = k) ∧
      (∀ z, ∀ v ∉ P z, ∀ w ∉ P z, Connected S v w → FreePath S C (P z) (g z) v w) := by
  choose G hv hm hd using fun z =>
    repair hsym (hf z) (hg z) hl hk (hcross z) (hbal z)
  let A (z : Z) := {e : Γ × Γ | G z e.1 e.2 ≠ f z e.1 e.2}
  have ha (z : Z) : (A z).Finite := (hm z).1
  let U (z : Z) := {y | (∀ x ∈ T, divAt S (f y) x = divAt S (f z) x) ∧
      ∀ e ∈ A z, f y e.1 e.2 = f z e.1 e.2 ∧ e.1 ∉ P y ∧ e.1 * e.2 ∉ P y}
  have hu (z : Z) : IsClopen (U z) := by
    have ce (x s : Γ) : Continuous fun y => f y x s :=
      (continuous_apply s).comp ((continuous_apply x).comp hc)
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine IsClopen.inter (isClopen_biInter_finset fun x _ => ?_)
      ((ha z).isClopen_biInter fun e _ => ?_)
    · exact (isClopen_discrete {divAt S (f z) x}).preimage
        (continuous_finsetSum S (fun s _ => ce x s))
    · exact ((isClopen_discrete {f z e.1 e.2}).preimage (ce e.1 e.2)).inter
        ((hp e.1).compl.inter (hp (e.1 * e.2)).compl)
  have hz (z : Z) : z ∈ U z :=
    ⟨fun _ _ => rfl, fun e he => ⟨rfl, ((hm z).2 _ _ he).2⟩⟩
  obtain ⟨p, hpc, hpu⟩ := clopen_choice U hu hz
  let g (z : Z) := f z + (G (p z) - f (p z))
  have hc' : IsLocallyConstant (fun z => G (p z) - f (p z)) :=
    hpc.comp fun i => G i - f i
  have hchange (z : Z) (x s : Γ) (h : g z x s ≠ f z x s) : (x, s) ∈ A (p z) := by
    change G (p z) x s ≠ f (p z) x s
    intro he
    exact h (by simp [g, he])
  have spec (z : Z) : Valid S C (g z) ∧ Modifies S (P z) (f z) (g z) ∧
      ∀ x, divAt S (g z) x = k := by
    have hv' : Valid S C (g z) := by
      intro x s hs
      obtain ⟨hb, he⟩ := hf z x s hs
      refine ⟨?_, ?_⟩
      · by_cases h : g z x s = f z x s
        · exact h.symm ▸ hb
        · have eq : f z x s = f (p z) x s := ((hpu z).2 _ (hchange z x s h)).1
          rw [show g z x s = G (p z) x s by simp [g, eq]]
          exact (hv _ x s hs).1
      · simp only [g, Pi.add_apply, Pi.sub_apply, he, (hf (p z) x s hs).2, (hv (p z) x s hs).2]
        ring
    have hm' : Modifies S (P z) (f z) (g z) :=
      ⟨(ha (p z)).subset (fun e h => hchange z _ _ h), fun x s h =>
        ⟨((hm (p z)).2 _ _ (hchange z x s h)).1, ((hpu z).2 _ (hchange z x s h)).2⟩⟩
    refine ⟨hv', hm', fun x => ?_⟩
    have hdiv : divAt S (f z) x = divAt S (f (p z)) x := by
      by_cases h : x ∈ T
      · exact (hpu z).1 x h
      · have ex (y : Z) : divAt S (f y) x = k := by
          by_contra hn
          exact h ((hbal y).1 _ (sub_ne_zero.mpr (Ne.symm hn))).1
        rw [ex z, ex (p z)]
    change (∑ s ∈ S, (f z x s + (G (p z) x s - f (p z) x s))) = k
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change divAt S (f z) x + (divAt S (G (p z)) x - divAt S (f (p z)) x) = k
    rw [hdiv, hd]
    ring
  refine ⟨g, hc.add hc'.continuous, ?_, ?_, spec, ?_⟩
  · simpa only [g, add_sub_cancel_left] using hc'
  · apply (hpc.range_finite.biUnion (fun i _ => ha i)).subset
    rintro ⟨x, s⟩ ⟨z, h⟩
    exact mem_iUnion₂.mpr ⟨p z, mem_range_self z, hchange z x s h⟩
  · intro z v hvz w hwz hvw
    exact repaired_connectivity hsym (hg z) hl hk (hcross z) (spec z).1
      (spec z).2.1 (spec z).2.2 hvz hwz hvw

/-- A directed walk with the specified number of edges. -/
inductive Steps (R : Γ → Γ → Prop) (v : Γ) : Γ → ℕ → Prop
  | here : Steps R v v 0
  | next {x y n} : Steps R v x n → R x y → Steps R v y (n + 1)

omit [CompactSpace Z] in
/-- Each fixed free route persists in a neighborhood of the parameter. -/
theorem steps_nearby (g : Z → Γ → Γ → ℤ) (hc : Continuous g)
    (P : Z → Set Γ) (hp : ∀ x, IsClopen {z | x ∈ P z})
    {z : Z} {v w : Γ} (h : FreePath S C (P z) (g z) v w) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 z, Steps (FreeStep S C (P y) (g y)) v w n := by
  induction h with
  | refl => exact ⟨0, Eventually.of_forall fun _ => .here⟩
  | @tail x w _ he ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨hx, hw, s, hs, hxs, hlt⟩ := he
    have hcont : Continuous (fun y => g y x s) :=
      (continuous_apply s).comp ((continuous_apply x).comp hc)
    refine ⟨n + 1, ?_⟩
    filter_upwards [hn, (hp x).compl.isOpen.mem_nhds hx, (hp w).compl.isOpen.mem_nhds hw,
      (isOpen_lt hcont (continuous_const (y := C))).mem_nhds hlt] with y hy hxy hwy hty
    exact .next hy ⟨hxy, hwy, s, hs, hxs, hty⟩

/-- The final compactness argument of §14.3. The length bound depends on
the endpoints, and works at every parameter for which both are eligible. -/
theorem uniform_steps (g : Z → Γ → Γ → ℤ) (hc : Continuous g)
    (P : Z → Set Γ) (hp : ∀ x, IsClopen {z | x ∈ P z})
    (v w : Γ) (h : ∀ z, v ∉ P z → w ∉ P z → FreePath S C (P z) (g z) v w) :
    ∃ p : ℕ, ∀ z, v ∉ P z → w ∉ P z →
      ∃ n ≤ p, Steps (FreeStep S C (P z) (g z)) v w n := by
  let K := {z | v ∉ P z ∧ w ∉ P z}
  let O (n : ℕ) := interior {z | Steps (FreeStep S C (P z) (g z)) v w n}
  have hk : IsCompact K :=
    ((hp v).compl.isClosed.inter (hp w).compl.isClosed).isCompact
  have hsub : K ⊆ ⋃ n, O n := by
    intro z hz
    obtain ⟨n, hn⟩ := steps_nearby g hc P hp (h z hz.1 hz.2)
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover O (fun _ => isOpen_interior) hsub
  refine ⟨F.sup id, fun z hv hw => ?_⟩
  obtain ⟨n, hn, hz⟩ := mem_iUnion₂.mp (hF (show z ∈ K from ⟨hv, hw⟩))
  exact ⟨n, Finset.le_sup (f := id) hn, interior_subset hz⟩

end Paper5.Cayley
