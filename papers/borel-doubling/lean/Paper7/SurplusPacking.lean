import Paper7.SurplusRoute
import Paper7.PairBorel

/-!
# Paper 7, §2.2. Regularity of the packing of surplus arrows

The code is a function of the input position and countably many possible
tables of multiplicities. Each table is read at the vertex and at its finitely
many possible destinations. No measurability on the group is needed.
-/

noncomputable section
open Classical Filter

namespace Paper7.Flow

variable {G X : Type} [Group G] [MulAction G X] {m : ℕ}
    (s : Fin m → G) (a : Fin m → X → ℕ)

theorem departure_bound {N : ℕ} (h : ∀ i x, a i x ≤ N) :
    ∀ x, (∑ i, departures a x i) ≤ m * N := by
  intro x
  calc
    _ ≤ ∑ _ : Fin m, N := Finset.sum_le_sum fun i _ => h i x
    _ = _ := by simp

variable {n : ℕ} (hb : ∀ x, (∑ i, departures a x i) ≤ n)
    (hs : ∀ x, (∑ i, arrivals s a x i) < ∑ i, departures a x i)

section Borel

variable [MeasurableSpace X]

theorem tables_measurable (hg : ∀ g : G, Measurable fun x : X => g • x)
    (ha : ∀ i, Measurable (a i)) : Measurable (tables s a) := by
  have hd : Measurable (departures a) := Measurable.of_eval ha
  have hi : Measurable (arrivals s a) :=
    Measurable.of_eval (fun i => (ha i).comp (hg (s i)⁻¹))
  exact hd.prodMk (hi.prodMk (Measurable.of_eval (fun i => hi.comp (hg (s i)))))

theorem packingCode_borel (hg : ∀ g : G, Measurable fun x : X => g • x)
    (ha : ∀ i, Measurable (a i)) : Pairing.BorelChoice (packingCode s a hb hs) := by
  let v : X × Fin (n+1) → Tables m × ℕ := fun p => (tables s a p.1,p.2.val)
  have hv : Measurable v := ((tables_measurable s a hg ha).comp measurable_fst).prodMk
    ((measurable_of_countable (Fin.val (n := n+1))).comp measurable_snd)
  have hv' : Pairing.BorelChoice v := fun t => hv (MeasurableSet.singleton t)
  intro t
  have e : {p | packingCode s a hb hs p = t} =
      {p | (sendSlot s ∘ v) p = (t.1,t.2.val)} := by
    ext p
    simp [packingCode, raw, v, Prod.ext_iff, Fin.ext_iff]
  rw [e]
  exact hv'.comp _ _

/-- §2.2. Bounded Borel multiplicities with a strict surplus yield a finite
Borel packing of one more copy into one fewer. -/
theorem packs_of_surplus
    (bound : ∃ N, ∀ i x, a i x ≤ N)
    (sur : ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x)
    (hg : ∀ g : G, Measurable fun x : X => g • x) (ha : ∀ i, Measurable (a i)) :
    ∃ n, Packs G X (n+1) n := by
  obtain ⟨N,hN⟩ := bound
  have h := departure_bound a hN
  exact ⟨m*N, packingCode s a h sur, packingCode_finite s a h sur,
    packingCode_borel s a h sur hg ha, packingCode_injective s a h sur⟩

end Borel

section Clopen

variable [TopologicalSpace X] [ContinuousConstSMul G X]

theorem tables_local (ha : ∀ i, IsLocallyConstant (a i)) : IsLocallyConstant (tables s a) := by
  have hd : IsLocallyConstant (departures a) := Pairing.local_table _ ha
  have hi : IsLocallyConstant (arrivals s a) := Pairing.local_table _
    (fun i => (ha i).comp_continuous (continuous_const_smul (s i)⁻¹))
  exact hd.prodMk (hi.prodMk (Pairing.local_table _
    (fun i => hi.comp_continuous (continuous_const_smul (s i)))))

theorem packingCode_local (ha : ∀ i, IsLocallyConstant (a i)) :
    IsLocallyConstant (packingCode s a hb hs) := by
  let v : X × Fin (n+1) → Tables m × ℕ := fun p => (tables s a p.1,p.2.val)
  have hv : IsLocallyConstant v :=
    ((tables_local s a ha).comp_continuous continuous_fst).prodMk
      ((IsLocallyConstant.of_discrete Fin.val).comp_continuous continuous_snd)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hv p] with q h
  have he : raw s a q.1 q.2.val = raw s a p.1 p.2.val := congrArg (sendSlot s) h
  exact Prod.ext (congrArg (Prod.fst (β := ℕ)) he) (Fin.ext (congrArg Prod.snd he))

/-- §2.2. The same slots give a clopen injection for locally constant data. -/
theorem clopen_of_surplus
    (bound : ∃ N, ∀ i x, a i x ≤ N)
    (sur : ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x)
    (ha : ∀ i, IsLocallyConstant (a i)) :
    ∃ n, ∃ l : Code G X (n+1) n, IsLocallyConstant l ∧ Function.Injective (dispatch l) := by
  obtain ⟨N,hN⟩ := bound
  have h := departure_bound a hN
  exact ⟨m*N, packingCode s a h sur, packingCode_local s a h sur ha,
    packingCode_injective s a h sur⟩

/-- Compactness gives the bound automatically. -/
theorem clopen_of_compact_surplus [CompactSpace X]
    (sur : ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x)
    (ha : ∀ i, IsLocallyConstant (a i)) :
    ∃ n, ∃ l : Code G X (n+1) n, IsLocallyConstant l ∧ Function.Injective (dispatch l) := by
  obtain ⟨N,hN⟩ := (Set.finite_iUnion fun i => (ha i).range_finite).bddAbove
  exact clopen_of_surplus s a ⟨N, fun i x => hN (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)⟩ sur ha

end Clopen
end Paper7.Flow

