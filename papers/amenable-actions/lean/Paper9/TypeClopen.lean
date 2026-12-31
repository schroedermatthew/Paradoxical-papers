import Paper9.TypeComparison

/-! §§2–3. Clopen type equality and order, with transfer of comparison
from finite stacks to the quotient. No countability of the group is
needed for this transfer. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X I : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] [ContinuousConstSMul G X]
    [Finite I] [TopologicalSpace I] [DiscreteTopology I]

/-- On a common set of sheets, type equality is bijective clopen packing. -/
theorem clopen_eq_iff (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (A B : Set (X × I)) (a : IsClopen A) (b : IsClopen B) :
    ofClopen G A a = ofClopen G B b ↔
      ∃ p : Packing (G × Equiv.Perm I) A B (Fin 1) (Fin 1),
        ∀ y ∈ B, ∃ x ∈ A, (p.step 0 x).1 • x = y := by
  unfold ofClopen
  rw [eq_iff _ clopen_law clopen_slices]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨⟨p.step,?_,p.into,p.inj⟩,h⟩
    intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact ((p.read i).2 (p.step i x)).2.mem_nhds rfl
  rintro ⟨p,h⟩
  exact ⟨⟨p.step,fun i => ⟨(p.lc i).range_finite,(p.lc i).isClopen_fiber⟩,p.into,p.inj⟩,h⟩

/-- On a common set of sheets, type comparison is clopen packing. -/
theorem clopen_iff (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (A B : Set (X × I)) (a : IsClopen A) (b : IsClopen B) (m n : ℕ) (pos : 0 < n) :
    m • ofClopen G A a ≤ n • ofClopen G B b ↔ Fits (G × Equiv.Perm I) A B m n :=
  (packs_iff _ clopen_law clopen_slices pos).trans clopen_packs

/-- Comparison on every finite stack implies almost unperforation. -/
theorem clopen_comparison
    (h : ∀ (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I],
      Unperforated (G × Equiv.Perm I) (X × I)) :
    ∀ a b : Monoid (clopen_law (G := G) (X := X)), ∀ n : ℕ, 0 < n →
      (n+1) • a ≤ n • b → a ≤ b := by
  intro a b n pos
  obtain ⟨J,fin,A,B,u,v,rfl,rfl⟩ := common _ a b
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  have ha := (clopen_slices A).mpr u
  have hb := (clopen_slices B).mpr v
  intro p
  have pq := h J A B ha hb n pos ((clopen_iff G A B ha hb _ _ pos).mp p)
  have r := (clopen_iff G A B ha hb 1 1 (by decide)).mpr pq
  rwa [one_smul,one_smul] at r

end Paper9.Cut.Types
