import SparseErrors.Reserve

/-! # Absorbing the spoiled vertices into good cells -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable {D : Finset G} (u : Approximation X D) (S : Finset G) (k : ℕ)

/-- Pull the old classes back along any Borel map with finitely many moves. -/
theorem regroup {r : X → X} (m : Measurable r) (W : Finset G) (one : 1 ∈ W)
    (step : ∀ x, ∃ w ∈ W, w • x = r x) :
    ∃ v : Approximation X (W⁻¹ * D * W), ∀ x y, v.rel x y ↔ u.rel (r x) (r y) := by
  refine ⟨⟨fun x y => u.rel (r x) (r y),⟨fun _ => u.eqv.refl _,u.eqv.symm,u.eqv.trans⟩,
    u.borel.preimage ((m.comp measurable_fst).prodMk (m.comp measurable_snd)),?_,?_,?_⟩,
    fun _ _ => Iff.rfl⟩
  · intro x y h
    obtain ⟨a,ha,ea⟩ := step x
    obtain ⟨b,hb,eb⟩ := step y
    obtain ⟨d,hd,e⟩ := u.moves _ _ h
    exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
      ⟨_,Finset.mem_inv.mpr ⟨_,hb,rfl⟩,_,hd,rfl⟩,_,ha,rfl⟩,
      by rw [mul_smul,ea,mul_smul,e,← eb,inv_smul_smul]⟩
  · exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
      ⟨_,Finset.mem_inv.mpr ⟨_,one,rfl⟩,_,u.one,rfl⟩,_,one,by simp⟩
  intro g hg
  obtain ⟨q,hq,a,ha,rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨b,hb,d,hd,rfl⟩ := Finset.mem_mul.mp hq
  obtain ⟨c,hc,rfl⟩ := Finset.mem_inv.mp hb
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
    ⟨_,Finset.mem_inv.mpr ⟨_,ha,rfl⟩,_,u.symm _ hd,rfl⟩,_,hc,by simp [mul_assoc]⟩

/-- Each old good class keeps all its vertices. Its new boundary is
contained in the old boundary together with its assigned extra points. -/
theorem absorb [StandardBorelSpace X] [MeasurableConstSMul G X] {R : Set X}
    (good : R ⊆ (spoiled u S k)ᶜ)
    (size : ∀ y ∉ spoiled u S k, (part u R y).card = (block u y).card / (2*k))
    {f : X → X} (m : Measurable f) (hit : MapsTo f (spoiled u S k) R)
    (inj : InjOn f (spoiled u S k)) {W : Finset G} (move : ∀ x, ∃ w ∈ W, w • x = f x) :
    ∃ L : Finset G, ∃ v : Approximation X L,
      ∀ x, k * (edge S v x).card < (block v x).card := by
  let C := spoiled u S k
  let r (x : X) := if x ∈ C then f x else x
  have mr : Measurable r := Measurable.ite (measurable_spoiled u S k) m measurable_id
  have clean (x) : r x ∉ C := by
    by_cases h : x ∈ C
    · rw [show r x = f x from ite_eq_left h]
      exact good (hit h)
    exact (show r x = x from ite_eq_right h).symm ▸ h
  have step (x) : ∃ w ∈ insert 1 W, w • x = r x := by
    by_cases h : x ∈ C
    · obtain ⟨w,hw,e⟩ := move x
      exact ⟨_,Finset.mem_insert_of_mem hw,e.trans (ite_eq_left h).symm⟩
    exact ⟨1,Finset.mem_insert_self ..,(one_smul G x).trans (ite_eq_right h).symm⟩
  obtain ⟨v,rel⟩ := regroup u mr _ (Finset.mem_insert_self ..) step
  refine ⟨_,v,?_⟩
  intro x
  let B := block u (r x)
  have stable {y} (h : u.rel (r x) y) : r y = y :=
    ite_eq_right (show y ∉ C from fun e => clean _ ((spoiled_iff u S k h).mpr e))
  have sub : B ⊆ block v x := by
    intro y hy
    have a := (mem_block _ _ _).mp hy
    apply (mem_block _ _ _).mpr
    rw [rel,stable a]
    exact a
  let A := part v C x
  have count : A.card ≤ (part u R (r x)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      obtain ⟨b,c⟩ := (mem_part v C x y).mp hy
      have h := (rel x y).mp ((mem_block _ _ _).mp b)
      rw [show r y = f y from ite_eq_left c] at h
      exact (mem_part _ _ _ _).mpr ⟨(mem_block _ _ _).mpr h,hit c⟩
    exact inj.mono fun y hy => ((mem_part v C x y).mp hy).2
  have cover : edge S v x ⊆ edge S u (r x) ∪ A := by
    intro y hy
    obtain ⟨b,g,hg,miss⟩ := Finset.mem_filter.mp hy
    by_cases c : y ∈ C
    · exact Finset.mem_union_right _ ((mem_part _ _ _ _).mpr ⟨b,c⟩)
    have ry : r y = y := ite_eq_right c
    have h := (rel x y).mp ((mem_block _ _ _).mp b)
    rw [ry] at h
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr h,g,hg,?_⟩)
    intro e
    apply miss
    rw [rel,ry,stable (u.eqv.trans h e)]
    exact e
  have low : 2*k*(edge S u (r x)).card < B.card := lt_of_not_ge (clean x)
  rw [size _ (clean x)] at count
  have hi : 2*k*A.card ≤ B.card := (Nat.mul_le_mul_left _ count).trans (Nat.mul_div_le ..)
  have strict : k*((edge S u (r x)).card + A.card) < B.card := by
    rw [Nat.mul_assoc] at low hi
    rw [Nat.mul_add]
    omega
  exact (Nat.mul_le_mul_left k ((Finset.card_le_card cover).trans
    (Finset.card_union_le ..))).trans_lt (strict.trans_le (Finset.card_le_card sub))

end SparseErrors.Tiles
