import Paper5.ShapeAppend
import Paper5.ShapeStage
import Paper5.ShapeEnergy

/-!
# Forcing a prescribed pattern in the next space (§§12.2–12.3)

The stage used here contains all flows admitting the required marks.
A retained subspace may be any smaller invariant set. The witness can
be chosen in that subspace since only its marking rules are used.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset TopologicalSpace

variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {k : ℕ} {H : ℤ} {J K : ℕ → Shape G} {F L : ℕ → Space S k H}
  {n : ℕ} {C l η l₀ : ℝ}

theorem restrict_stage (e : ∀ i < n, K i = J i) (e' : ∀ i < n, L i = F i) :
    (stage D K L (n+1) : Set (Space S k H)) ⊆ (stage D J F n : Set _) := by
  rintro f ⟨m,hm,hf⟩
  have hs := hm.prefix (Nat.le_succ n)
  refine ⟨m,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [← e i hi]
    exact hs.nested _ hi
  · intro i j hij hj g hg u hu ne
    simpa only [hole,e i (hij.trans_lt hj),e j hj] using hs.far _ _ hij hj _ hg _ hu ne
  · intro i hi
    rw [← e i hi]
    exact hs.cover _ hi
  · intro i hi
    rw [← e i hi,← e' i hi]
    exact hf i (Nat.lt_succ_of_lt hi)

/-- A finite vertex pattern suffices for an arbitrary open neighborhood. -/
theorem finite_test {O : Set (Space S k H)} (ho : IsOpen O) {f} (hf : f ∈ O) :
    ∃ N : Finset G, ∀ f' : Space S k H, (∀ v ∈ N, f'.val v = f.val v) → f' ∈ O := by
  obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp ho
  obtain ⟨N,V,hV,hsub⟩ := isOpen_pi_iff.mp hU f.val (by rwa [← e] at hf)
  refine ⟨N,fun f' he => ?_⟩
  rw [← e]
  apply hsub
  intro v hv
  change f'.val v ∈ V v
  rw [he v hv]
  exact (hV v hv).2

/-- Formula (32), using the witness stored at the new scale. -/
theorem hits {O : Set (Space S k H)} {N : Finset G}
    (hO : ∀ f' : Space S k H, (∀ v ∈ N, f'.val v = (F n).val v) → f' ∈ O)
    (hN : N ⊆ (J n).B) {m : ℕ} (hn : n < m) {f : Space S k H}
    (hf : f ∈ (stage D J F m : Set _)) :
    ∃ g : G, D.d 1 g ≤ (J n).R ∧ g⁻¹ • f ∈ O := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨g,hg,he⟩ := hp.cover n hn 1
  refine ⟨g,he,hO _ (fun v hv => ?_)⟩
  change f.val (g⁻¹⁻¹*v) = _
  rw [inv_inv]
  exact hf _ hn _ hg _ (hN hv)

/-- All metric, mark and copying data for the next stage. The bounds
Lmin and Rmin may be selected after the new finite shape is known, as
required when one repair must be isolated from another in §14.4. -/
theorem prepare_stage (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hC : 0 ≤ C)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U)
    (hr : Ready D J C l n) (hl : l₀ < C * η) (hp : 0 < l) (hd : l + loss J n ≤ l₀)
    {O : Set (Space S k H)} (ho : IsOpen O) {f : Space S k H}
    (hf : f ∈ (stage D J F n : Set _)) (hfo : f ∈ O) :
    ∃ (B : Finset G) (Λ : Finset (Mark G)) (m : Marks G),
      admissible D J F n (f,m) ∧
      (∀ g i, (g,i) ∈ Λ → g ∈ markedAt m i) ∧
      1 ∈ B ∧ Good S C l B ∧ ListOK J n B Λ ∧ Covered D J n B Λ ∧
      ∀ δ : ℝ, 0 < δ → ∀ Lmin Rmin : ℕ,
        ∃ (K : ℕ → Shape G) (L : ℕ → Space S k H),
          Ready D K C l (n+1) ∧ (∀ i < n, K i = J i) ∧ (∀ i < n, L i = F i) ∧
          (K n).B = B ∧ (K n).inner = Λ ∧ L n = f ∧
          (K n).δ = δ ∧ Lmin ≤ (K n).L ∧ Rmin ≤ (K n).R ∧
          (stage D K L (n+1) : Set (Space S k H)) ⊆ (stage D J F n : Set _) ∧
          ∀ f' ∈ (stage D K L (n+1) : Set (Space S k H)), ∃ g : G,
            D.d 1 g ≤ (K n).R ∧ g⁻¹ • f' ∈ O := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨N,hN⟩ := finite_test ho hfo
  obtain ⟨B,Λ,hone,hsub,hg,hok,hw,hcov⟩ :=
    new_shape hsym hC hexp hr hm.1 hl hp hd N
  refine ⟨B,Λ,m,hm,hw,hone,hg,hok,hcov,fun δ hδ Lmin Rmin => ?_⟩
  obtain ⟨K,e,r,hB,hΛ,eδ,lb,rb,_⟩ := choose_shape hr hone hg hok δ hδ Lmin Rmin
  let L := Function.update F n f
  have e' (i : ℕ) (hi : i < n) : L i = F i := Function.update_of_ne hi.ne _ _
  have en : L n = f := Function.update_self _ _ _
  refine ⟨K,L,r,e,e',hB,hΛ,en,eδ,lb,rb,restrict_stage e e',fun f' hf' => ?_⟩
  apply hits (F := L) (N := N) _ _ (Nat.lt_succ_self n) hf'
  · rw [en]
    exact hN
  · rwa [hB]

end Paper5.Reduction.Shapes
