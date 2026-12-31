import Paper5.Tagged

/-!
# Paper 5, §3.3. Orbit sections in the proof from Ara and Exel

A matching of stacks on a clopen set restricts to every orbit. Count the
two ends of each piece on that orbit to rule out a finite nonempty section.
-/

namespace Paper5.AE

open Finset

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {A : Set Z} {q k : ℕ}

omit [TopologicalSpace Z] in
/-- The height equation confines each piece to the given set. -/
private theorem pieces_subset {J : Type} [Fintype J] (U : J → Set Z) {n : ℕ}
    (count : ∀ z, ∑ i, stack (U i) 1 z = stack A n z) (i : J) : U i ⊆ A := by
  intro z hz
  by_contra h
  have lt := (number_props U z 0).1 i hz
  rw [count] at lt
  simp [stack, h] at lt

/-- Restrict the motion of a single piece to the part of the orbit in `A`. -/
private theorem count_piece (x : Z) (fin : (A ∩ MulAction.orbit G x).Finite)
    (U : Set Z) (g : G) (hu : U ⊆ A) (hv : motion g '' U ⊆ A) :
    ∑ z ∈ fin.toFinset, stack U 1 z =
      ∑ z ∈ fin.toFinset, stack (motion g '' U) 1 z := by
  classical
  unfold stack
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun z _ => motion g z) ?_
    (fun _ _ _ _ h => (motion g).injective h) ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hs, hu'⟩ := mem_filter.mp hz
    have hv' : motion g z ∈ motion g '' U := ⟨z, hu', rfl⟩
    refine mem_filter.mpr ⟨fin.mem_toFinset.mpr ⟨hv hv', ?_⟩, hv'⟩
    obtain ⟨a, ha⟩ := (fin.mem_toFinset.mp hs).2
    exact ⟨g * a, by dsimp only at ha ⊢; rw [mul_smul, ha, motion_apply]⟩
  · intro y hy
    obtain ⟨hs, z, hz, rfl⟩ := mem_filter.mp hy
    refine ⟨z, mem_filter.mpr ⟨fin.mem_toFinset.mpr ⟨hu hz, ?_⟩, hz⟩, rfl⟩
    obtain ⟨a, ha⟩ := (fin.mem_toFinset.mp hs).2
    exact ⟨g⁻¹ * a, by dsimp only at ha ⊢; rw [mul_smul, ha, motion_apply, inv_smul_smul]⟩

/-- In §3.3 the matching of `q` with `q + k` copies implies that every
orbit meeting `A` meets it in infinitely many points. -/
theorem infinite_orbit (hk : 0 < k) (h : Moves G (stack A q) (stack A (q+k))) (x : A) :
    (A ∩ MulAction.orbit G (x : Z)).Infinite := by
  classical
  intro fin
  obtain ⟨J, _, U, g, _, src, tgt⟩ := h
  let S := fin.toFinset
  have hn : 0 < S.card := card_pos.mpr ⟨x, fin.mem_toFinset.mpr
    ⟨x.property, MulAction.mem_orbit_self _⟩⟩
  have total (n : ℕ) : ∑ z ∈ S, stack A n z = S.card * n :=
    sum_const_nat fun _ hz => ite_eq_left (fin.mem_toFinset.mp hz).1
  have eq : S.card * q = S.card * (q+k) := by
    rw [← total, ← total]
    simp_rw [← src, ← tgt]
    rw [sum_comm, sum_comm (s := S)]
    exact sum_congr rfl fun i _ => count_piece (x : Z) fin (U i) (g i)
      (pieces_subset U src i) (pieces_subset _ tgt i)
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hk) hn).ne eq

/-- A second point of the orbit in `A` supplies the auxiliary move at a
fixed point in the last paragraph of the proof. -/
theorem moving (hk : 0 < k) (h : Moves G (stack A q) (stack A (q+k))) (x : A) :
    ∃ g : G, g • (x : Z) ∈ A ∧ g • (x : Z) ≠ (x : Z) := by
  by_contra none
  apply infinite_orbit hk h x
  refine (Set.finite_singleton (x : Z)).subset ?_
  rintro z ⟨hz, g, rfl⟩
  exact show g • (x : Z) = (x : Z) from by_contra fun ne => none ⟨g, hz, ne⟩

end Paper5.AE
