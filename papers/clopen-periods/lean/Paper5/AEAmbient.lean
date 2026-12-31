import Paper5.AEMonoid
import Paper5.Realization

/-!
# A clopen representative for the one-generator monoid (§3.3)

This is the instance of [AE14, Theorem 7.11 and Corollaries 7.6, 7.12]
used in the paper. We only need the equalities among multiples of a single
clopen. Realize the two families of maps from that clopen to partitions of
its complement. Their disjoint domains and ranges allow global exchanges.
The splitting value from Paper 2 detects every equality of multiples.
-/

noncomputable section
open Classical TopologicalSpace
namespace Paper5.AE
open Paper2 Model AEMonoid

variable {V Q : Type} [TopologicalSpace V] [AddCommMonoid Q] {μ : Set V → Q}
  [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
  {A : Set V} {q k : ℕ}

/-- The two families have q and q+k letters respectively. -/
abbrev Letters (q k : ℕ) := Fin q ⊕ Fin (q+k)

theorem rank (q k : ℕ) : Fintype.card (Letters q k) = 2*q+k := by
  simp [Letters]
  omega

/-- Make n disjoint images of A which cover its complement. -/
private theorem family (h : Pairing.Splitting μ) (ha : IsClopen A)
    {n : ℕ} (eq : n • μ A = μ Aᶜ) :
    ∃ e : Fin n → V ≃ₜ V, (∀ i, Preserves μ (e i)) ∧
      ∀ y, ∑ i, stack (e i '' A) 1 y = stack Aᶜ 1 y := by
  obtain ⟨D,hD,hd,hu,hv⟩ := h.split_fin ha.compl (fun _ : Fin n => μ A) (by simpa using eq)
  have sep (i : Fin n) : Disjoint A (D i) := by
    have hs : D i ⊆ Aᶜ := (Set.subset_iUnion D i).trans hu.subset
    exact Set.disjoint_left.mpr fun _ hx hy => hs hy hx
  choose e he hmap using fun i => exchange h ha (hD i) (sep i) (hv i).symm
  refine ⟨e,he,fun y => ?_⟩
  simp_rw [hmap]
  exact sum_partition D hd hu y

/-- Use one free generator per image, for a global action of rank 2q+k.
Both stacks rearrange onto the same complement. -/
private theorem two_families (h : Pairing.Splitting μ) (ha : IsClopen A)
    (left : q • μ A = μ Aᶜ) (right : (q+k) • μ A = μ Aᶜ) :
    ∃ (_ : MulAction (FreeGroup (Letters q k)) V)
      (_ : ContinuousConstSMul (FreeGroup (Letters q k)) V),
      (∀ g : FreeGroup (Letters q k), Preserves μ (motion g)) ∧
      Moves (FreeGroup (Letters q k)) (stack A q) (stack A (q+k)) := by
  obtain ⟨e,he,h₁⟩ := family h ha left
  obtain ⟨f,hf,h₂⟩ := family h ha right
  let b : Letters q k → V ≃ₜ V := Sum.elim e f
  have hb : ∀ i, Preserves μ (b i) := by
    rintro (i|i)
    · exact he i
    · exact hf i
  obtain ⟨act,cts,inv,hb'⟩ := on_letters b hb
  have pack {n : ℕ} (a : Fin n → Letters q k)
      (hp : ∀ y, ∑ i, stack (b (a i) '' A) 1 y = stack Aᶜ 1 y) :
      Moves (FreeGroup (Letters q k)) (stack A n) (stack Aᶜ 1) := by
    refine ⟨Fin n,inferInstance,fun _ => A,fun i => FreeGroup.of (a i),fun _ => ha,?_,?_⟩
    · intro x
      by_cases hx : x ∈ A <;> simp [stack,hx]
    · intro y
      simp_rw [hb']
      exact hp y
  exact ⟨act,cts,inv,(pack Sum.inl h₁).trans (pack Sum.inr h₂).symm⟩

section
variable {G : Type} [Group G] [MulAction G V] [ContinuousConstSMul G V]

omit [MetrizableSpace V] [ZeroDimensionalSpace V] in
/-- The relation among the clopen types gives all formal equalities. -/
theorem of_relation (ha : IsClopen A)
    (step : Moves G (stack A q) (stack A (q+k))) {i j : ℕ}
    (eq : i • u q k = j • u q k) : Moves G (stack A i) (stack A j) := by
  apply descend (r := fun a b => Moves G (stack A a) (stack A b)) _ _ step eq
  · exact ⟨fun a => Moves.refl G (stack_lc ha a),fun h => h.symm,fun h e => h.trans e⟩
  · intro a b h c
    have add (m : ℕ) : stack A (m+c) = stack A m + stack A c := by
      ext x
      by_cases hx : x ∈ A <;> simp [stack,hx]
    rw [add,add]
    exact h.add (Moves.refl G (stack_lc ha c))

end

/-- The part of the Ara–Exel theorem used in §3.3. The clopen A
represents the generator faithfully for every pair of multiples. -/
theorem clopen_generator (hq : 0 < q) (hk : 0 < k) :
    ∃ (_ : MulAction (FreeGroup (Letters q k)) (ℕ → Bool))
      (_ : ContinuousConstSMul (FreeGroup (Letters q k)) (ℕ → Bool))
      (A : Set (ℕ → Bool)), IsClopen A ∧ A.Nonempty ∧
      ∀ i j : ℕ, Moves (FreeGroup (Letters q k)) (stack A i) (stack A j) ↔
        i • u q k = j • u q k := by
  have : Finite (M q k) := AEMonoid.finite hk
  let C : Ambient.Cone := { M := M q k, conical := AEMonoid.conical hq }
  obtain ⟨R,mon,ct,hc,hs,hr,f,hf⟩ := Ambient.countable_ambient Ambient.canStep C
  have div : DivisibleCone R := by
    intro x n hn
    obtain ⟨y,hy,_⟩ := hr x n hn 0 0 rfl
    exact ⟨y,hy⟩
  let v := f (u q k)
  have vne : v ≠ 0 := by
    intro eq
    have bad : u q k = 0 := hf (eq.trans (map_zero f).symm)
    have := (pattern q k 0 1 (by decide)).mp (by simp [bad])
    omega
  have hn : v + q • v ≠ 0 := fun e => vne (hc _ _ e).1
  have : PerfectSpace (ℕ → Bool) := perfect_binary_streams
  obtain ⟨μ,h,ht⟩ := ValueStage.realize (ℕ → Bool) (refines_of_square hc hs) div hc _ hn
  obtain ⟨A,ha,mA,mB⟩ := h.split_value Set.univ isClopen_univ v (q • v) ht.symm
  rw [Set.univ_inter] at mA
  rw [show Set.univ \ A = Aᶜ by ext; simp] at mB
  have left : q • μ A = μ Aᶜ := by rw [mA, mB]
  have right : (q+k) • μ A = μ Aᶜ := by
    rw [mA,mB]
    change (q+k) • f (u q k) = q • f (u q k)
    rw [← map_nsmul, ← map_nsmul, relation]
  obtain ⟨act,cts,inv,step⟩ := two_families h ha left right
  refine ⟨act,cts,A,ha,(h.nonempty_iff ha).mpr (mA.symm ▸ vne),
    fun i j => ⟨fun he => ?_,of_relation ha step⟩⟩
  have eq := conserved_on h inv ha he
  rw [mA] at eq
  apply hf
  rw [map_nsmul,map_nsmul]
  exact eq

end Paper5.AE
