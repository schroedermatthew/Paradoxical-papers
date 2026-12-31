import Paper5.ShapeInsert

/-! # Restoring lower-scale coverage after insertion at 1 (§14.3) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G Z : Type} [Group G] [TopologicalSpace Z] {S : Finset G} {k : ℕ} {H : ℤ}
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {n : ℕ} {C l : ℝ}
  {A B : Z → Set (Mark G)}

structure Seeded (D : Proper S) (J : ℕ → Shape G) (P : Set (Mark G)) (n : ℕ)
    extends Scattered D J P (n+1) where
  top : (1,n) ∈ P
  cover : ∀ i < n, ∀ v, ∃ g ∈ descendants J P i, D.d v g ≤ (J i).R

theorem seed_local (hr : Ready D J C l (n+1)) (ha : ∀ z, Placed D J (A z) n 0)
    (ca : ∀ p, IsClopen {z | p ∈ A z}) :
    Local D A (fun z => put D J (A z) n 1) (n+1) J := by
  have hs (z) : Scattered D J (A z) (n+1) :=
    ⟨fun p hp => Nat.lt_succ_of_lt ((ha z).bounds p hp).2,(ha z).far⟩
  refine ⟨fun z => put_scattered (hs z) (Nat.lt_succ_self _) 1,?_,
    ⟨3*span J (n+1),fun z p d => put_far hr (hs z) (Nat.lt_succ_self _) d⟩⟩
  intro p
  by_cases e : p = (1,n)
  · simp [e,put]; exact isClopen_univ
  by_cases a : Apart D J (1,n) p
  · simpa [put,e,a] using ca p
  · simp [put,e,a]; exact isClopen_empty

theorem restore (hr : Ready D J C l (n+1)) (hh : History D J F (n+1))
    (ha : ∀ z, Placed D J (A z) n 0) (h : Local D A B (n+1) J) {i : ℕ} (hi : i < n) :
    ∃ B', Local D A B' (n+1) J ∧ Keeps B B' i ∧
      ∀ z v, ∃ g ∈ descendants J (B' z) i, D.d v g ≤ (J i).R := by
  obtain ⟨r,e⟩ := h.change
  obtain ⟨B',hb',ke,far,c⟩ := fill_finite hr hh (Nat.lt_succ_of_lt hi) h e
    (D.finite 1 (r + span J (n+1) + (J i).R)) (fun _ hv => hv)
  refine ⟨B',⟨hb'.spaced,hb'.cl,⟨_,far⟩⟩,ke,fun z v => ?_⟩
  by_cases d : D.d 1 v ≤ r + span J (n+1) + (J i).R
  · exact c z v d
  obtain ⟨g,⟨p,hp,hg⟩,dv⟩ := (ha z).cover i (Nat.zero_le _) hi v
  have lt : p.2 < n+1 := Nat.lt_succ_of_lt ((ha z).bounds _ hp).2
  have near := near_desc hr lt hg
  have far : r < D.d 1 p.1 := by
    have := D.triangle 1 p.1 g
    have := D.triangle 1 g v
    rw [D.symm v g] at dv
    omega
  exact ⟨g,ke.preserves hr h.spaced z le_rfl ⟨p,(e z p far).mpr hp,hg⟩,dv⟩

theorem replant (hr : Ready D J C l (n+1)) (hh : History D J F (n+1))
    (ha : ∀ z, Placed D J (A z) n 0) (ca : ∀ p, IsClopen {z | p ∈ A z}) :
    ∃ V, (∀ z, Seeded D J (V z) n) ∧ (∀ p, IsClopen {z | p ∈ V z}) ∧
      ∃ r, Changed D A V r := by
  have all (m : ℕ) (hm : m ≤ n) :
      ∃ V, Local D A V (n+1) J ∧ (∀ z, (1,n) ∈ V z) ∧
        ∀ z, ∀ i, m ≤ i → i < n → ∀ v, ∃ g ∈ descendants J (V z) i, D.d v g ≤ (J i).R := by
    induction hm using Nat.decreasingInduction with
    | self => exact ⟨_,seed_local hr ha ca,fun z => .inl rfl,
        fun _ _ le lt => ((not_lt_of_ge le) lt).elim⟩
    | of_succ i hi ih =>
      obtain ⟨B,hb,top,cover⟩ := ih
      obtain ⟨V,hv,e,c⟩ := restore hr hh ha hb hi
      refine ⟨V,hv,fun z => e z _ (top z) hi.le,fun z j le lt v => ?_⟩
      rcases le.eq_or_lt with rfl|ij
      · exact c z v
      obtain ⟨g,hg,d⟩ := cover z j ij lt v
      exact ⟨g,e.preserves hr hb.spaced z ij.le hg,d⟩
  obtain ⟨V,hv,top,cover⟩ := all 0 (Nat.zero_le _)
  exact ⟨V,fun z => ⟨hv.spaced z,top z,fun i => cover z i (Nat.zero_le _)⟩,hv.cl,hv.change⟩

omit [TopologicalSpace Z] in
theorem scattered_good {m : ℕ} {P : Set (Mark G)} {η : ℝ}
    (hr : Ready D J C l m) (hs : Scattered D J P m)
    (hC : 0 ≤ C) (hp : 0 < l) (hl : l < C * η)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U) :
    Good S C (l - loss J m) (region J P) := by
  let layer (i : ℕ) := {B | ∃ g, (g,i) ∈ P ∧ B = hole J g i}
  have e : region J P = holes (⋃ i < m, layer i) := by
    ext x
    constructor
    · rintro ⟨p,hp,hx⟩
      exact ⟨_,Set.mem_iUnion₂.mpr ⟨_,hs.bounds p hp,p.1,hp,rfl⟩,hx⟩
    · rintro ⟨B,hB,hx⟩
      obtain ⟨i,hi,g,hg,rfl⟩ := Set.mem_iUnion₂.mp hB
      exact ⟨(g,i),hg,hx⟩
  rw [e]
  refine lemma14c D.toDistance hC hp hl hexp m layer (fun i => (J i).δ)
    (fun i => (J i).b) ?_ hr.pos ?_ ?_
  · rintro i hi B ⟨g,_,rfl⟩
    exact good_copy (hr.good _ hi) _
  · exact fun i hi => (div_le_iff₀' (hr.pos i hi)).mpr (hr.b_bound i hi)
  · rintro i j le hj A ⟨g,hg,rfl⟩ B ⟨h,hh,rfl⟩ ne x hx y hy
    have diff : (g,i) ≠ (h,j) :=
      fun e => ne (by rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2])
    have far := hs.far _ hg _ hh diff x hx y hy
    exact (hr.b_gap i (le.trans_lt hj)).trans_lt (by simpa [min_eq_left le] using far)

end Paper5.Reduction.Shapes
