import Paper2.OldSupport

/-! §6.2. Push the rational frequencies along the continuous lift.
The same formula counts whole fibers and detects prescribed finite tests. -/
noncomputable section
open Classical
namespace Paper2.Rooted.Scheme
open Marks
variable {S K I P : Type} {d n : ℕ} {M : Menu S K I d}
    (A : Scheme M P) [Fintype P] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

omit [Finite S] in
theorem push (F : Motion n) (q : P → F.X → M.rules.Full)
    (hq : ∀ p, Continuous (q p))
    (hi : ∀ i p, ∃ f : F.X → F.X, (∀ V, IsClopen V → F.mass (f ⁻¹' V) = F.mass V) ∧
      ∀ x, M.graph.turn i (q p x) = q (A.swap i p) (f x)) :
    ∃ μ : Set M.rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i U, IsClopen U → μ U = μ (M.graph.turn i '' U)) ∧
      (∀ U, 0 ≤ μ U) ∧ ∀ U, μ U = ∑ p, F.mass (q p ⁻¹' U) := by
  let w (U : Set M.rules.Full) (p : P) := F.mass (q p ⁻¹' U)
  refine ⟨fun U => ∑ p, w U p,?_,?_,fun U =>
    Finset.sum_nonneg fun _ _ => F.nonneg _,fun _ => rfl⟩
  · intro U V hu hv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => F.split _ _ (hu.preimage (hq p)) (hv.preimage (hq p))
  · intro i U hU
    let e := (A.swap_inv i).toPerm
    change (∑ p, w U p) = ∑ p, w (M.graph.turn i '' U) p
    rw [← Equiv.sum_comp e (w (M.graph.turn i '' U))]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨f,hf,he⟩ := hi i p
    have eq : q p ⁻¹' U = f ⁻¹' (q (e p) ⁻¹' (M.graph.turn i '' U)) := by
      ext x
      change q p x ∈ U ↔ q (A.swap i p) (f x) ∈ M.graph.turn i '' U
      rw [← he]
      constructor
      · exact fun hx => ⟨_,hx,rfl⟩
      · rintro ⟨y,hy,he'⟩
        exact (M.graph.turn i).injective he' ▸ hy
    have hu : IsClopen (M.graph.turn i '' U) :=
      ⟨(M.graph.turn i).isClosedMap _ hU.1,(M.graph.turn i).isOpenMap _ hU.2⟩
    unfold w
    rw [eq,hf _ (hu.preimage (hq (e p)))]

/-- A state condition has exactly the number of prescribed fibers as mass. -/
theorem charge :
    ∃ μ : Set M.rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i U, IsClopen U → μ U = μ (M.graph.turn i '' U)) ∧
      ∀ (U : Set M.rules.Full) (h : P → Prop),
        (∀ p x, M.state x = A.label p → (x ∈ U ↔ h p)) →
        μ U = ∑ p, if h p then 1 else 0 := by
  let : Fintype M.tags := Fintype.ofFinite _
  obtain ⟨F⟩ := FreeProbability.exists_motion (Fintype.card M.tags)
  obtain ⟨q,hq,hs,hi,_⟩ := A.lift_with (Fintype.equivFin M.tags).toEmbedding F
    (fun _ => false) (fun _ => False) (fun _ _ => 0) 0 (by simp)
  obtain ⟨μ,hμ,inv,_,heq⟩ := A.push F q hq hi
  refine ⟨μ,hμ,inv,fun U h he => ?_⟩
  rw [heq]
  refine Finset.sum_congr rfl fun p _ => ?_
  have eq : q p ⁻¹' U = if h p then Set.univ else ∅ := by
    ext x
    rw [Set.mem_preimage,he p _ (hs p x)]
    by_cases hp : h p <;> simp [hp]
  by_cases hp : h p <;> simp [eq,hp,F.total,F.empty]

/-- The chosen test contains a whole fiber of mass one. -/
theorem support (b : P → Bool) (on : P → Prop) (l : P → ∀ j, Palette d j)
    (N : ℕ) (p₀ : P) (U : Set M.rules.Full)
    (hp : ∀ (n : ℕ) (g : M.tags ↪ Fin n) (F : Motion n) (j : ℕ), j ≤ N →
      ∀ x y : P × F.X, y ∈ near (A.act g F) j x → on x.1 → on y.1 → l x.1 j ≠ l y.1 j)
    (hU : ∀ y : M.rules.Full, (∀ w, y.val.1.val w =
        (A.label (walk A.perm w p₀), b (walk A.perm w p₀))) →
      (∀ w j, j ≤ N → on (walk A.perm w p₀) → y.val.2 w j = l (walk A.perm w p₀) j) →
      y ∈ U) :
    ∃ μ : Set M.rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i V, IsClopen V → μ V = μ (M.graph.turn i '' V)) ∧
      (∀ V, IsClopen V → 0 ≤ μ V) ∧ 0 < μ U := by
  let : Fintype M.tags := Fintype.ofFinite _
  let g := (Fintype.equivFin M.tags).toEmbedding
  obtain ⟨F⟩ := FreeProbability.exists_motion (Fintype.card M.tags)
  obtain ⟨q,hq,_,hi,ht⟩ := A.lift_with g F b on l N (hp _ g F)
  obtain ⟨μ,hμ,inv,hn,he⟩ := A.push F q hq hi
  refine ⟨μ,hμ,inv,fun V _ => hn V,?_⟩
  have eq : q p₀ ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun x =>
    hU _ (ht p₀ x).1 (ht p₀ x).2
  rw [he]
  exact lt_of_lt_of_le (by rw [eq,F.total]; norm_num : 0 < F.mass (q p₀ ⁻¹' U))
    (Finset.single_le_sum (fun p _ => F.nonneg (q p ⁻¹' U)) (Finset.mem_univ p₀))

end Paper2.Rooted.Scheme
