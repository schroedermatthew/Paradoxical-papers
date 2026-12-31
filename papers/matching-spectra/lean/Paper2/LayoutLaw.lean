import Paper2.LayoutMass

/-! The exceptional α pieces give precisely the coordinates of (2)
on the named graph. The last color wins the terminal priority test. -/

namespace Paper2.Layout

variable {d t : ℕ} {g : Fin t → ℕ}

/-- Only the values on the box are tested. Clipping defines the name
on all vectors without a separate default cell. -/
private def priorityMap (hd : 3 ≤ d) (g : Fin t → ℕ) (z : Fin t → ℕ) : Map d g :=
  .alpha (⟨Fin.last d, by simp; omega⟩, ⟨z ⊓ g, show z ⊓ g ≤ g from inf_le_right⟩)

private theorem priority_weight (hd : 3 ≤ d) (k : Index d g) (z : Fin t → ℕ) (hz : z ≤ g) :
    Map.weight k (priorityMap hd g z) = occurrences k.val z := by
  simp [priorityMap, Map.weight, Aux.mass, inf_eq_left.mpr hz]

private theorem only_priority (hd : 3 ≤ d) (k : Index d g) (a : Map d g)
    (h : Map.weight k a ≠ 0) : ∃ z ≤ g, priorityMap hd g z = a := by
  cases a with
  | alpha e =>
    have hc : e.1.val = Fin.last d := by
      by_contra hn
      simp [Map.weight, Aux.mass, hn] at h
    refine ⟨e.2.val, e.2.property, congrArg Map.alpha ?_⟩
    exact Prod.ext (Subtype.ext hc.symm) (Subtype.ext (inf_eq_left.mpr e.2.property))
  | _ => exact (h rfl).elim

/-- The source for z = 0 may also contain all the R₀ pieces of the
priority class. Its single prescribed point still accounts for the
entire discrepancy. -/
theorem charge_law {V : Type} [TopologicalSpace V] [T2Space V]
    {D : Graph V (Fin (d+1) ⊕ Bool)} {H : Graph V (Name d g)}
    {μ : Index d g → Set V → ℚ} {r : V → Site d g} {p : Map d g → V}
    (hd : 3 ≤ d)
    (hs : Graph.SignedExtension D H μ (src r) (dst r) p (fun a k => Map.weight k a))
    (hp : ∀ a, p a ∈ src r a) (hl : IsLocallyConstant r)
    (hi : ∀ k, Filling.Invariant D.pairs (μ k)) (hdiff : ∀ k, μ k D.left - μ k D.leftᶜ = 1) :
    ∃ c x, H.ChargeLaw d g c x := by
  let n := priorityMap hd g
  refine ⟨fun z => .inr (n z), fun z => p (n z),
    hs.chargeLaw H rfl le_rfl n _ (fun z => src r (n z)) ?_ ?_ ?_ ?_⟩
  · intro z hz u hu he
    have eq : z ⊓ g = u ⊓ g :=
      congrArg (fun e : Cell d g => e.2.val) (Map.alpha.inj he)
    rwa [inf_eq_left.mpr hz, inf_eq_left.mpr hu] at eq
  · intro z _
    refine ⟨?_, hp _, Set.Subset.rfl⟩
    simpa [src] using (hl.comp (n z).source).isClopen_fiber True
  · intro z _
    refine ⟨?_, fun _ _ => rfl⟩
    rw [← hs.source]
    exact Set.inter_subset_left
  · intro F hF
    let k : Index d g := ⟨F,hF⟩
    exact ⟨k,hi k,hdiff k,priority_weight hd k,only_priority hd k⟩

end Paper2.Layout
