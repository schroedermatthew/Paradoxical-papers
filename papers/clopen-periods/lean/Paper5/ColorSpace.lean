import Paper5.Color
import Paper5.Period
import Paper5.ChargeFree

/-!
# The universal product of color spaces (§13.1)

Greedy completion on a finite buffer gives the finite-change density
property. This argument requires no assumptions about a free subgroup.
-/

namespace Paper5

open Set Topology
open scoped Pointwise

variable {Γ : Type*} [Group Γ]

namespace Coloring

variable {S : Finset Γ}

/-- Fill a finite set of uncolored vertices without touching the rest. -/
theorem complete_buffer (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {B : Set Γ} (hB : B.Finite) (f : Γ → Fin (S.card + 1))
    (hf : ∀ x ∉ B, ∀ s ∈ S, x * s ∉ B → f (x * s) ≠ f x) :
    ∃ c : Coloring S, ∀ x ∉ B, c.1 x = f x := by
  classical
  induction B, hB using Set.Finite.induction_on generalizing f with
  | empty => exact ⟨⟨f, fun x s hs => hf x (notMem_empty _) s hs (notMem_empty _)⟩,
      fun _ _ => rfl⟩
  | @insert a B _ _ ih =>
    obtain ⟨i, hi⟩ := spare (S := S) fun s => f (a * s.val)
    let d := Function.update f a i
    have ha (s : Γ) (hs : s ∈ S) : d (a * s) ≠ d a := by
      have hne : a * s ≠ a := fun h => h1 ((mul_left_cancel (h.trans (mul_one a).symm)) ▸ hs)
      unfold d
      rw [Function.update_of_ne hne, Function.update_self]
      exact hi ⟨s, hs⟩
    have hd (x : Γ) (hx : x ∉ B) (s : Γ) (hs : s ∈ S) (hy : x * s ∉ B) :
        d (x * s) ≠ d x := by
      by_cases hxa : x = a
      · subst x; exact ha s hs
      by_cases hya : x * s = a
      · have h := ha s⁻¹ (hsym s hs)
        rw [← hya, mul_inv_cancel_right] at h
        exact h.symm
      · unfold d
        rw [Function.update_of_ne hya, Function.update_of_ne hxa]
        exact hf x (by simp [hxa, hx]) s hs (by simp [hya, hy])
    obtain ⟨c, hc⟩ := ih d hd
    refine ⟨c, fun x hx => ?_⟩
    rw [hc x (fun h => hx (mem_insert_of_mem _ h))]
    exact Function.update_of_ne (fun h => hx (mem_insert_iff.mpr (.inl h))) _ _

/-- Copy the pattern of `d` on `F`, leaving `c` unchanged off the closed
one-step neighborhood. -/
theorem copy_pattern (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (c d : Coloring S) {F : Set Γ} (hF : F.Finite) :
    ∃ e : Coloring S, (∀ x ∈ F, e.1 x = d.1 x) ∧
      (∀ x ∉ F * insert (1 : Γ) (S : Set Γ), e.1 x = c.1 x) := by
  classical
  let D := F * insert (1 : Γ) (S : Set Γ)
  let B := D \ F
  have hB : B.Finite := (hF.mul (S.finite_toSet.insert 1)).sdiff
  let f := F.piecewise d.1 c.1
  have hf (x : Γ) (hx : x ∉ B) (s : Γ) (hs : s ∈ S) (hy : x * s ∉ B) :
      f (x * s) ≠ f x := by
    unfold f
    by_cases h : x ∈ F
    · have h' : x * s ∈ F := by
        by_contra hn
        exact hy ⟨Set.mul_mem_mul h (mem_insert_of_mem _ hs), hn⟩
      rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h']
      exact d.2 _ _ hs
    · have h' : x * s ∉ F := by
        intro hy'
        have hm : x * s * s⁻¹ ∈ D := Set.mul_mem_mul hy' (mem_insert_of_mem _ (hsym s hs))
        exact hx ⟨by simpa using hm, h⟩
      rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h']
      exact c.2 _ _ hs
  obtain ⟨e, he⟩ := complete_buffer h1 hsym hB f hf
  refine ⟨e, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he _ (fun h => h.2 hx)]
    exact piecewise_eq_of_mem _ _ _ hx
  · rw [he _ (fun h => hx h.1)]
    apply piecewise_eq_of_notMem
    intro hm
    exact hx (by simpa only [mul_one] using
      (Set.mul_mem_mul hm (mem_insert (1 : Γ) (S : Set Γ))))

/-- Each neighborhood contains a finite modification of any fixed coloring. -/
theorem finite_change (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (c d : Coloring S) {V : Set (Coloring S)} (hV : V ∈ 𝓝 d) :
    ∃ e ∈ V, {x | e.1 x ≠ c.1 x}.Finite := by
  have hn : V ∈ Filter.comap (fun q : Coloring S => q.1) (𝓝 d.1) := by
    rw [← nhds_induced]
    exact hV
  obtain ⟨W, hW, hw⟩ := Filter.mem_comap.mp hn
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨F, U, hU, hu⟩ := hW
  obtain ⟨e, he, he'⟩ := copy_pattern h1 hsym c d F.finite_toSet
  refine ⟨e, hw (hu ?_), (F.finite_toSet.mul (S.finite_toSet.insert 1)).subset ?_⟩
  · intro x hx
    change e.1 x ∈ U x
    rw [he x hx]
    exact mem_of_mem_nhds (hU x)
  · intro x hx
    by_contra hn'
    exact hx (he' x hn')

end Coloring

/-- Index set and product `U` of §13.1. -/
abbrev ColorIndex (Γ : Type*) [Group Γ] :=
  {S : Finset Γ // S.Nonempty ∧ (1 : Γ) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S}

abbrev ColorSpace (Γ : Type*) [Group Γ] := ∀ i : ColorIndex Γ, Coloring i.1

namespace ColorSpace

theorem free (g : Γ) (u : ColorSpace Γ) (h : g • u = u) : g = 1 := by
  classical
  by_contra hne
  let i : ColorIndex Γ :=
    ⟨{g, g⁻¹}, by simp, by simp [Ne.symm hne, hne], by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl <;> simp⟩
  have he : g • u i = u i := congrFun h i
  have hcol := congrArg (fun q : Coloring i.1 => q.1 1) he
  apply (u i).2 1 g⁻¹ (by simp [i])
  simpa only [Coloring.smul_apply, mul_one, one_mul] using hcol

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ZeroDimensionalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]

theorem receives_free_action (hfree : ∀ (g : Γ) (z : Z), g • z = z → g = 1) :
    ∃ k : C(Z, ColorSpace Γ), ∀ (g : Γ) z, k (g • z) = g • k z := by
  choose f hc he using fun i : ColorIndex Γ =>
    Coloring.exists_equivariant i.2.2.1 i.2.2.2 hfree
  exact ⟨⟨fun z i => f i z, continuous_pi hc⟩, fun g z => funext fun i => he i g z⟩

/-- The period argument of §13.1 with an arbitrary free infinite-period source. -/
theorem period_zero_of_free (hfree : ∀ (g : Γ) (z : Z), g • z = z → g = 1)
    (hzero : period Γ Z = 0) : period Γ (ColorSpace Γ) = 0 := by
  obtain ⟨k, hk⟩ := receives_free_action hfree
  have h := period_dvd_of_map k hk
  rwa [hzero, zero_dvd_iff] at h

/-- Applying Lemma 4 shows that the product is nonempty and has infinite period. -/
theorem universal (Γ : Type*) [Group Γ] [Countable Γ] [Infinite Γ] :
    Nonempty (ColorSpace Γ) ∧ period Γ (ColorSpace Γ) = 0 := by
  obtain ⟨X, t, hc, act, cont, hf, ⟨μ⟩⟩ := rational_free_charge Γ
  obtain ⟨p, hp⟩ := receives_free_action hf
  exact ⟨Nonempty.map p hc.nonempty, (μ.push p hp).infinite_period⟩

/-- In every neighborhood of `v` there is a point differing from `u` in
only finitely many layers, each changed at only finitely many sites. -/
theorem finite_change (u v : ColorSpace Γ) {V : Set (ColorSpace Γ)} (hV : V ∈ 𝓝 v) :
    ∃ w ∈ V, {i | w i ≠ u i}.Finite ∧ ∀ i, {x | (w i).1 x ≠ (u i).1 x}.Finite := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨F, U, hU, hu⟩ := hV
  choose d hd he using fun i : ColorIndex Γ =>
    Coloring.finite_change i.2.2.1 i.2.2.2 (u i) (v i) (hU i)
  refine ⟨F.piecewise d u, hu ?_, F.finite_toSet.subset ?_, ?_⟩
  · intro i hi
    simpa [Finset.mem_coe.mp hi] using hd i
  · intro i hi
    by_contra hn
    exact hi (Finset.piecewise_eq_of_notMem _ _ _ hn)
  · intro i
    by_cases hi : i ∈ F
    · simpa only [Finset.piecewise_eq_of_mem _ _ _ hi] using he i
    · simp [hi]

end ColorSpace
end Paper5
