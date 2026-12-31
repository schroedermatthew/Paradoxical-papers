import Paper2.Blocks
import Paper2.Routes
import Paper2.Avoidance

/-!
# The word obstruction for the blocks

Theorem 6 is reduced here to a graph with the stated local incidence data
and invariant clopen values. The argument never subtracts values. In particular,
composition can use an intermediate stack of arbitrary locally constant height.
-/

noncomputable section

namespace Paper2

open Classical Avoidance

variable {V I Q : Type*} [TopologicalSpace V] [AddCommMonoid Q] {μ : Set V → Q}

/-- The sum of the values of the layers of a stack. On compact V a locally
constant height has finite range. -/
def stackValue (μ : Set V → Q) (p : V → ℕ) : Q :=
  ∑ᶠ n : ℕ, n • μ {x | p x = n}

namespace Avoidance.ClopenValue

theorem on_partition {J : Type*} [Fintype J] (hμ : ClopenValue μ) {p : V → J}
    (hp : IsLocallyConstant p) (f : J → ℕ) :
    stackValue μ (fun x => f (p x)) = ∑ j, f j • μ {x | p x = j} := by
  let S := Finset.univ.image f
  unfold stackValue
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · have split (n : ℕ) : n • μ {x | f (p x) = n} =
        ∑ j, n • μ ({x | f (p x) = n} ∩ {x | p x = j}) := by
      have hc : IsClopen {x | f (p x) = n} := (hp.comp f).isClopen_fiber n
      rw [hμ.split hp hc, Finset.smul_sum]
    simp_rw [split]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (f j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_]
    · congr 2
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨And.right, fun h => ⟨congrArg f h, h⟩⟩
    · intro n _ hn
      have he : {x | f (p x) = n} ∩ {x | p x = j} = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun x h => hn (h.1.symm.trans (congrArg f h.2))
      simp [he, hμ.empty]
  · intro n h
    by_contra hn
    have he : {x | f (p x) = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hn (Finset.mem_image.mpr ⟨p x, Finset.mem_univ _, hx⟩)
    exact h (by simp [he, hμ.empty])

theorem stack (hμ : ClopenValue μ) {A : Set V} (hA : IsClopen A) (k : ℕ) :
    stackValue μ (Graph.stack A k) = k • μ A := by
  have hp : IsLocallyConstant (fun x => if x ∈ A then true else false) :=
    lc_if hA (.const true) (.const false)
  have he : Graph.stack A k = fun x => cond (if x ∈ A then true else false) k 0 := by
    funext x
    by_cases hx : x ∈ A <;> simp [Graph.stack,hx]
  rw [he, hμ.on_partition hp (fun b => cond b k 0)]
  simp

variable [CompactSpace V]

theorem add_value (hμ : ClopenValue μ) {p q : V → ℕ}
    (hp : IsLocallyConstant p) (hq : IsLocallyConstant q) :
    stackValue μ (p + q) = stackValue μ p + stackValue μ q := by
  let R := Set.range fun x => (p x, q x)
  let _ : Fintype R := (hp.prodMk hq).range_finite.fintype
  let f : V → R := fun x => ⟨(p x,q x), x, rfl⟩
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun x => ((hp.prodMk hq).eventually_eq x).mono fun _ h => Subtype.ext h
  exact (hμ.on_partition hf (fun i => i.val.1 + i.val.2)).trans (by
    simp_rw [add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hμ.on_partition hf (fun i => i.val.1)).symm
      (hμ.on_partition hf (fun i => i.val.2)).symm)

theorem sum_value [Fintype I] (hμ : ClopenValue μ) (p : I → V → ℕ)
    (hp : ∀ i, IsLocallyConstant (p i)) :
    stackValue μ (fun x => ∑ i, p i x) = ∑ i, stackValue μ (p i) := by
  suffices ∀ S : Finset I, IsLocallyConstant (∑ i ∈ S, p i) ∧
      stackValue μ (∑ i ∈ S, p i) = ∑ i ∈ S, stackValue μ (p i) by
    simpa only [← Finset.sum_apply] using (this Finset.univ).2
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.const 0, by simpa using hμ.stack isClopen_univ 0⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(hp i).add ih.1, by rw [hμ.add_value (hp i) ih.1, ih.2]⟩

end Avoidance.ClopenValue

namespace Graph

variable [Fintype I] {G : Graph V I}

omit [Fintype I] in
private theorem color_value (hinv : ∀ r ∈ G.pairs, μ r.1 = μ r.2)
    {w : V → I → ℕ} (hw : G.Valid w) (hl : IsLocallyConstant w) (i : I) :
    stackValue μ (fun x => if x ∈ G.left then w x i else 0) =
      stackValue μ (fun x => if x ∈ G.left then 0 else w x i) := by
  unfold stackValue
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  congr 1
  let A := {x | (if x ∈ G.left then w x i else 0) = n}
  let B := {x | (if x ∈ G.left then 0 else w x i) = n}
  have hA : IsClopen A :=
    (lc_if G.left_clopen (hl.comp fun v => v i) (.const 0)).isClopen_fiber n
  have hsub : A ⊆ G.active i ∩ G.left := by
    intro x hx
    change (if x ∈ G.left then w x i else 0) = n at hx
    split at hx
    next h => exact ⟨Classical.byContradiction fun ht => hn (hx.symm.trans (hw.off _ _ ht)), h⟩
    · exact (hn hx.symm).elim
  refine hinv (A,B) ⟨i,hA,hsub,?_⟩
  change B = G.turn i '' A
  ext x
  have he : x ∈ G.turn i '' A ↔ G.turn i x ∈ A := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [G.invol]
    exact fun hx => ⟨_,hx,G.invol _ _⟩
  rw [he]
  by_cases hx : x ∈ G.active i
  · by_cases h : x ∈ G.left <;> simp [A,B,h,G.changes _ _ hx,hw.symm _ _ hx]
  · have ht := hw.turn_eq x i
    simp [A,B,ht,hw.off x i hx,Ne.symm hn]

variable [CompactSpace V]

/-- Every finite clopen routing preserves the sum of the values of its tagged layers. -/
theorem Route.preserves {p q : V → ℕ} (h : G.Route p q) (hμ : ClopenValue μ)
    (hinv : ∀ r ∈ G.pairs, μ r.1 = μ r.2) : stackValue μ p = stackValue μ q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | add h g ih ig =>
    rw [hμ.add_value h.lc.1 g.lc.1, hμ.add_value h.lc.2 g.lc.2, ih, ig]
  | @edge w hw hl =>
    let a (i : I) (x : V) := if x ∈ G.left then w x i else 0
    let b (i : I) (x : V) := if x ∈ G.left then 0 else w x i
    have ha : ∀ i, IsLocallyConstant (a i) :=
      fun i => lc_if G.left_clopen (hl.comp fun v => v i) (.const 0)
    have hb : ∀ i, IsLocallyConstant (b i) :=
      fun i => lc_if G.left_clopen (.const 0) (hl.comp fun v => v i)
    have hs : stackValue μ (fun x => ∑ i, a i x) = stackValue μ (fun x => ∑ i, b i x) := by
      rw [hμ.sum_value a ha, hμ.sum_value b hb]
      exact Finset.sum_congr rfl fun i _ => color_value hinv hw hl i
    have ea : (fun x => ∑ i, a i x) = (fun x => if x ∈ G.left then ∑ i, w x i else 0) := by
      funext x
      by_cases h : x ∈ G.left <;> simp [a,h]
    have eb : (fun x => ∑ i, b i x) = (fun x => if x ∈ G.left then 0 else ∑ i, w x i) := by
      funext x
      by_cases h : x ∈ G.left <;> simp [b,h]
    rwa [ea,eb] at hs

/-- The spectrum conclusion of Theorem 6 for any realization with these clopen
values and block incidences. The hypotheses do not include a spectrum condition. -/
theorem theorem6_of_blocks {d t : ℕ} [NeZero d] (ht : 2 ≤ t)
    (hd : 2 * t - 1 ≤ d)
    (B : BlockData G t d) (ι : BoxCone t d →+ Q) (hi : Function.Injective ι)
    (hμ : ClopenValue μ) (hinv : ∀ r ∈ G.pairs, μ r.1 = μ r.2)
    (hX : μ G.left = ι (BoxCone.total t d))
    (hYZ : μ G.leftᶜ = 2 • ι (BoxCone.total t d)) :
    (G.clopenSpectrum : Set ℕ) = {k | k = 0 ∨ t ≤ k} ∧
    (G.wordSpectrum : Set ℕ) = {k | k = 0 ∨ t ≤ k} := by
  refine B.spectra hd ht ι hi G.clopen_le_word fun k hk => ?_
  change G.Route (stack G.left k) (stack G.leftᶜ k) at hk
  have he := hk.preserves hμ hinv
  rw [hμ.stack G.left_clopen, hμ.stack G.left_clopen.compl, hX, hYZ,
    ← mul_smul, mul_comm k] at he
  exact he

end Graph
end Paper2
