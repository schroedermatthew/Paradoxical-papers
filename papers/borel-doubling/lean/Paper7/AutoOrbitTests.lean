import Paper7.AutoCompression

/-!
# Paper 7, §10. Orbit and metric interpretations

Meeting of forward paths for a bijection is exactly the orbit relation of
its integer powers. A uniform bound in the generator-step relation is
exactly a graph-distance bound within a component.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Auto
open Paper7.Ordering

variable {G I X : Type} [Group G] [MulAction G X]

theorem walk_steps (s : I → G) {x y : X} (p : (orbitGraph s).Walk x y) :
    Steps (Generator s) p.length x y := by
  induction p with
  | nil => exact .stay _
  | @cons x y z h p ih =>
    have e : Steps (Generator s) 1 x y := by
      obtain ⟨_,i,hi|hi⟩ := h
      · exact .edge ⟨i,hi⟩
      · exact (Steps.edge (R := Generator s) ⟨i,hi⟩).rev
    exact e.join ih (by rw [SimpleGraph.Walk.length_cons]; omega)

theorem steps_iff_distance (s : I → G) (k : ℕ) (x y : X) :
    Steps (Generator s) k x y ↔ Within (orbitGraph s) k x y := by
  refine ⟨within_of_steps,?_⟩
  rintro ⟨hr,hd⟩
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  exact (walk_steps s p).weaken (hp.trans_le hd)

theorem connected_iff_translate (s : I → G)
    (hgen : ∀ g : G, ∃ l : List I, (l.map s).prod = g) (x y : X) :
    (orbitGraph s).Reachable x y ↔ ∃ g : G, g • x = y := by
  constructor
  · rintro ⟨p⟩
    exact steps_orbit (walk_steps s p)
  · rintro ⟨g,rfl⟩
    obtain ⟨l,rfl⟩ := hgen g
    exact (within_of_steps (list_steps s l x)).1

variable [MeasurableSpace X]

theorem meet_iff_zpow (F : X ≃ᵐ X) (x y : X) :
    Meet F x y ↔ ∃ n : ℤ, ((F.toEquiv : Equiv.Perm X) ^ n) x = y := by
  let p : Equiv.Perm X := F.toEquiv
  have pos (n : ℕ) : (p ^ (n : ℤ)) x = y ↔ F^[n] x = y := by
    rw [zpow_natCast,Equiv.Perm.coe_pow]
    rfl
  have neg (n : ℕ) : (p ^ (-(n : ℤ))) x = y ↔ F^[n] y = x := by
    rw [zpow_neg,zpow_natCast]
    change (p ^ n).symm x = y ↔ _
    rw [Equiv.symm_apply_eq,Equiv.Perm.coe_pow]
    exact eq_comm
  rw [← Along.comparable F.injective]
  constructor
  · rintro (⟨n,h⟩|⟨n,h⟩)
    · exact ⟨n,(pos n).mpr h⟩
    · exact ⟨-(n : ℤ),(neg n).mpr h⟩
  · rintro ⟨(_|n),h⟩
    · exact Or.inl ⟨_,(pos _).mp h⟩
    · exact Or.inr ⟨n+1,(neg (n+1)).mp (by simpa [p,Int.negSucc_eq] using h)⟩

theorem Transversal.integer_orbits {F : X ≃ᵐ X} {D : Set X} (h : Transversal F D) (x : X) :
    ∃! y, y ∈ D ∧ ∃ n : ℤ, ((F.toEquiv : Equiv.Perm X) ^ n) x = y := by
  simpa only [meet_iff_zpow] using h.2 x

theorem InfiniteOrbits.integer_orbits {F : X ≃ᵐ X} (h : InfiniteOrbits F) (x : X) :
    (range fun n : ℤ => ((F.toEquiv : Equiv.Perm X) ^ n) x).Infinite := by
  apply (h x).mono
  rintro _ ⟨n,rfl⟩
  refine ⟨(n : ℤ),?_⟩
  change ((F.toEquiv : Equiv.Perm X) ^ (n : ℤ)) x = F^[n] x
  rw [zpow_natCast,Equiv.Perm.coe_pow]
  rfl

end Paper7.Auto

