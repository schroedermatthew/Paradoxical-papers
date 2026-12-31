import Paper5.ShapeNear
import Paper5.ReductionCenters

/-! # Placing the holes on a free parameter space (§13.2) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset
open scoped Pointwise

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  [TopologicalSpace Z] [MulAction G Z]
  [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z] [ContinuousConstSMul G Z]
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {C l : ℝ} {n : ℕ}

/-- A supplied coloring for each nonempty punctured ball. On the universal
color space these are the existing coordinates. -/
def Palettes (G Z : Type) [Group G] [TopologicalSpace Z] [MulAction G Z] : Prop :=
  ∀ T : Finset G, T.Nonempty → 1 ∉ T → (∀ s ∈ T, s⁻¹ ∈ T) →
    ∃ c : Z → Coloring T, Continuous c ∧ ∀ (g : G) z, c (g • z) = g • c z

theorem separated_with (D : Proper S) (hf : Paper1.IsFreeAction G Z)
    (palette : Palettes G Z)
    (r : ℕ) (A : Z → Set G) (ca : ∀ v, IsClopen {z | v ∈ A z})
    (ea : ∀ (g : G) z x, x ∈ A (g • z) ↔ g⁻¹*x ∈ A z) :
    ∃ N : Z → Set G, (∀ z, N z ⊆ A z) ∧ (∀ v, IsClopen {z | v ∈ N z}) ∧
      (∀ (g : G) z x, x ∈ N (g • z) ↔ g⁻¹*x ∈ N z) ∧
      (∀ z, ∀ x ∈ N z, ∀ y ∈ N z, x ≠ y → r < D.d x y) ∧
      ∀ z, ∀ x ∈ A z, ∃ i ∈ N z, D.d x i ≤ r := by
  let T := ((D.finite 1 r).sdiff (t := {1})).toFinset
  have mem (x : G) : x ∈ T ↔ D.d 1 x ≤ r ∧ x ≠ 1 := Set.Finite.mem_toFinset _
  have sym (x) (h : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨le,n⟩ := (mem _).mp h
    refine (mem _).mpr ⟨?_,inv_ne_one.mpr n⟩
    rw [← D.left x,mul_inv_cancel,mul_one,D.symm]
    exact le
  have one : 1 ∉ T := fun h => ((mem _).mp h).2 rfl
  obtain ⟨c,hc,he⟩ := show ∃ c : Z → Coloring T, Continuous c ∧
      ∀ (g : G) z, c (g • z) = g • c z from by
    by_cases ht : T.Nonempty
    · exact palette T ht one sym
    exact Coloring.exists_equivariant one sym hf
  refine ⟨fun z => (c z).greedy (A z),fun z => Coloring.greedy_subset _ _,
    Coloring.greedy_clopen hc ca,?_,?_,?_⟩
  · intro g z x
    have e : A (g • z) = g • A z := by
      ext y
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact ea g z y
    dsimp only
    rw [he,e,Coloring.greedy_smul,Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  · intro z i hi j hj ne
    by_contra! bad
    refine Coloring.greedy_separated sym (c z) _ hi hj ((mem _).mpr ⟨?_,mt inv_mul_eq_one.mp ne⟩)
    rw [← D.left i,mul_one,mul_inv_cancel_left]
    exact bad
  · intro z x hx
    obtain ⟨s,hs,t⟩ := Coloring.greedy_covers (c z) _ hx
    refine ⟨_,t,?_⟩
    rw [← D.left x⁻¹,inv_mul_cancel,inv_mul_cancel_left]
    rcases hs with h|h
    · rw [h,D.self]; omega
    exact ((mem s).mp h).1

theorem separated_fresh (D : Proper S) (hf : Paper1.IsFreeAction G Z)
    (r : ℕ) (A : Z → Set G) (ca : ∀ v, IsClopen {z | v ∈ A z})
    (ea : ∀ (g : G) z x, x ∈ A (g • z) ↔ g⁻¹*x ∈ A z) :
    ∃ N : Z → Set G, (∀ z, N z ⊆ A z) ∧ (∀ v, IsClopen {z | v ∈ N z}) ∧
      (∀ (g : G) z x, x ∈ N (g • z) ↔ g⁻¹*x ∈ N z) ∧
      (∀ z, ∀ x ∈ N z, ∀ y ∈ N z, x ≠ y → r < D.d x y) ∧
      ∀ z, ∀ x ∈ A z, ∃ i ∈ N z, D.d x i ≤ r := by
  exact separated_with D hf (fun _ _ a b => Coloring.exists_equivariant a b hf) r A ca ea

omit [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    [ContinuousConstSMul G Z] in
theorem move_fresh (D : Proper S) (J : ℕ → Shape G) {P : Z → Set (Mark G)}
    (eq : ∀ (g : G) z x i, (x,i) ∈ P (g • z) ↔ (g⁻¹*x,i) ∈ P z)
    (i : ℕ) (g : G) (z : Z) (x : G) :
    x ∈ fresh D J (P (g • z)) i ↔ g⁻¹*x ∈ fresh D J (P z) i := by
  have one (g : G) (z : Z) (x : G) (h : x ∈ fresh D J (P (g • z)) i) :
      g⁻¹*x ∈ fresh D J (P z) i := by
    rintro u ⟨⟨a,r⟩,ha,he⟩
    rw [← D.left g,mul_inv_cancel_left]
    refine h _ ⟨(g*a,r),(eq _ _ _ _).mpr (by simpa),?_⟩
    rcases branch_mem.mp he with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
    · exact mem_insert_self _ _
    exact branch_mem.mpr (.inr ⟨_,hv,mul_assoc _ _ _⟩)
  refine ⟨one g z x,fun h => ?_⟩
  simpa using one g⁻¹ (g • z) (g⁻¹*x) (by simpa)

theorem greedy_place_with (hf : Paper1.IsFreeAction G Z) (palette : Palettes G Z)
    (hr : Ready D J C l n) (hh : History D J F n) :
    ∃ P : Z → Set (Mark G), (∀ z, Placed D J (P z) n 0) ∧
      (∀ p, IsClopen {z | p ∈ P z}) ∧
        ∀ (g : G) z x i, (x,i) ∈ P (g • z) ↔ (g⁻¹*x,i) ∈ P z := by
  suffices ∀ m ≤ n, ∃ P : Z → Set (Mark G), (∀ z, Placed D J (P z) n m) ∧
      (∀ p, IsClopen {z | p ∈ P z}) ∧
        ∀ (g : G) z x i, (x,i) ∈ P (g • z) ↔ (g⁻¹*x,i) ∈ P z from this 0 (Nat.zero_le _)
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => ∅,fun _ => ⟨by simp,by simp,fun i le lt => ?_⟩,
      fun _ => isClopen_empty,by simp⟩
    omega
  | of_succ i hi ih =>
    obtain ⟨P,hp,cp,ep⟩ := ih
    obtain ⟨N,sub,cn,en,sep,cover⟩ := separated_with D hf palette (J i).R
      (fun z => fresh D J (P z) i) (fresh_clopen hr (fun z => (hp z).scattered) cp i)
      (move_fresh D J ep i)
    let Q : Z → Set (Mark G) := fun z => P z ∪ {p | p.2 = i ∧ p.1 ∈ N z}
    refine ⟨Q,?_,?_,?_⟩
    · intro z
      have apart (x : G) (hx : x ∈ N z) (p) (h : p ∈ P z) :
          Apart D J (x,i) p :=
        fresh_apart hr hh (sub z hx) h (Nat.le_of_succ_le ((hp z).bounds p h).1)
          ((hp z).bounds p h).2
      constructor
      · rintro ⟨x,j⟩ (h|⟨e,_⟩)
        · exact ⟨Nat.le_of_succ_le ((hp z).bounds _ h).1,((hp z).bounds _ h).2⟩
        · exact e.symm ▸ show i ≤ i ∧ i < n from ⟨le_rfl,hi⟩
      · rintro ⟨x,j⟩ (h|⟨e,h⟩) ⟨y,r⟩ (t|⟨e',t⟩) ne
        · exact (hp z).far _ h _ t ne
        · change r = i at e'; subst r
          exact (apart y t _ h).symm
        · change j = i at e; subst j
          exact apart x h _ t
        · change j = i at e; change r = i at e'; subst j r
          have lt := sep z x h y t (fun a => ne (by rw [a]))
          apply fresh_apart (P := {(y,i)}) hr hh _ (Set.mem_singleton _) le_rfl hi
          rintro u ⟨p,rfl,hu⟩
          rcases branch_mem.mp hu with ⟨rfl,_⟩|⟨v,hv,_⟩
          · exact lt
          · exact ((lt_irrefl i) (hr.inner _ hi _ _ hv).1).elim
      · intro j le lt v
        have inc (u) (h : u ∈ descendants J (P z) j) : u ∈ descendants J (Q z) j := by
          obtain ⟨p,hp,e⟩ := h
          exact ⟨p,.inl hp,e⟩
        rcases le.eq_or_lt with rfl|ij
        · by_cases h : v ∈ fresh D J (P z) i
          · obtain ⟨u,hu,t⟩ := cover z v h
            exact ⟨u,member_desc (.inr ⟨rfl,hu⟩),t⟩
          obtain ⟨u,hu,t⟩ := not_not.mp (mt fresh_iff.mpr h)
          exact ⟨u,inc u hu,t⟩
        obtain ⟨u,hu,t⟩ := (hp z).cover j ij lt v
        exact ⟨u,inc u hu,t⟩
    · intro p
      by_cases e : p.2 = i
      · simpa [Q,e,Set.ofPred_or] using (cp p).union (cn p.1)
      · simpa [Q,e] using cp p
    · intro g z x j
      exact or_congr (ep g z x j) (and_congr Iff.rfl (en g z x))

theorem greedy_place (hf : Paper1.IsFreeAction G Z)
    (hr : Ready D J C l n) (hh : History D J F n) :
    ∃ P : Z → Set (Mark G), (∀ z, Placed D J (P z) n 0) ∧
      (∀ p, IsClopen {z | p ∈ P z}) ∧
        ∀ (g : G) z x i, (x,i) ∈ P (g • z) ↔ (g⁻¹*x,i) ∈ P z := by
  exact greedy_place_with hf (fun _ _ a b => Coloring.exists_equivariant a b hf) hr hh

end Paper5.Reduction.Shapes
