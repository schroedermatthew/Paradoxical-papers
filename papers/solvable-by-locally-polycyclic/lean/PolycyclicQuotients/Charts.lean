import SolvableProof.Names

/-! # Names and charts

The charts of Section 3. A name on `J` with `q` values is a map from `J` to `Fin q`
(`Charts.Name`), and `J` acts on names by `(g • z) v = z (v * g)`. For subgroups `L ≤ K` and a
finite set `T` the term `Valid L K T z` says that `z` is constant on the cosets of `L`, and that it
differs at `v` and `s * v` for each `s` in `T` that moves the coset of `K` which contains `v`. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise
open SolvableHyperfinite.Charts (Name Valid)

/-- A chart for the names on `J` with the tests `T` (Section 3.2). For the type `i` it has `c i`
indices, the moves `P i` and the representatives `R i`. It serves the pairs `(L,K)` of subgroups in
`M`, and it serves a subgroup `K` if `(K,K)` belongs to `M`. All finite sets of the chart lie in the
subgroup `H`. -/
structure IsChart {J : Type} [Group J] {I : Type} (H : Subgroup J) (c : I → ℕ)
    (P R : I → Finset J) (M : Set (Subgroup J × Subgroup J)) (T : Finset J) : Prop where
  moves : ∀ i, ∀ g ∈ P i, g ∈ H
  reps : ∀ i, ∀ g ∈ R i, g ∈ H
  tests : ∀ g ∈ T, g ∈ H
  one : 1 ∈ T
  symm : ∀ t ∈ T, t⁻¹ ∈ T
  rule : ∀ q, T.card < q → ∃ (D : ∀ i, Fin (c i) → Set (Name J q))
    (r : ∀ i, Fin (c i) → Name J q → J), (∀ i j, ∀ z ∈ D i j, r i j z ∈ R i) ∧
    ((∀ z, ∃ i j, z ∈ D i j) ∧ ∃ W : Finset J, (∀ g ∈ W, g ∈ H) ∧
      ∀ y z : Name J q, (∀ w ∈ W, y w = z w) →
        ∀ i j, (y ∈ D i j ↔ z ∈ D i j) ∧ (y ∈ D i j → r i j y = r i j z)) ∧
    ∀ L K, (L,K) ∈ M → ∀ z, Valid L K T z → ∀ i, ∀ g ∈ P i, ∀ j, z ∈ D i j → g • z ∈ D i j →
      z (r i j z) = z (r i j (g • z) * g)

/-- A chart serves every smaller set of pairs. -/
theorem IsChart.sub {J : Type} [Group J] {I : Type} {H : Subgroup J} {c : I → ℕ}
    {P R : I → Finset J} {M M' : Set (Subgroup J × Subgroup J)} {T : Finset J}
    (h : IsChart H c P R M T) (s : M' ⊆ M) : IsChart H c P R M' T where
  moves := h.moves
  reps := h.reps
  tests := h.tests
  one := h.one
  symm := h.symm
  rule q hq := by
    obtain ⟨D,r,a,b,ok⟩ := h.rule q hq
    exact ⟨D,r,a,b,fun L K hK => ok L K (s hK)⟩

/-- The set of tests can be made larger. -/
theorem IsChart.more {J : Type} [Group J] {I : Type} {H : Subgroup J} {c : I → ℕ}
    {P R : I → Finset J} {M : Set (Subgroup J × Subgroup J)} {T T' : Finset J}
    (h : IsChart H c P R M T) (s : T ⊆ T') (hT : ∀ g ∈ T', g ∈ H) (symm : ∀ t ∈ T', t⁻¹ ∈ T') :
    IsChart H c P R M T' where
  moves := h.moves
  reps := h.reps
  tests := hT
  one := s h.one
  symm := symm
  rule q hq := by
    obtain ⟨D,r,a,b,ok⟩ := h.rule q ((Finset.card_le_card s).trans_lt hq)
    exact ⟨D,r,a,b,fun L K hK z hz => ok L K hK z ⟨hz.coset,fun _ ht => hz.detect (s ht)⟩⟩

/-- If the tests contain `w * g * v⁻¹`, then equal values at `v` and `w * g` imply that these two
elements lie in one coset of `K`. -/
theorem coset_of_eq {J : Type} [Group J] {q : ℕ} {L K : Subgroup J} {T : Finset J} {z : Name J q}
    (hz : Valid L K T z) {v w g : J} (h : w*g*v⁻¹ ∈ T) (e : z v = z (w*g)) : v⁻¹*(w*g) ∈ K := by
  have := hz.detect h v (by rwa [inv_mul_cancel_right])
  rwa [inv_mul_cancel_right] at this

/-- Charts in `H` with one type and `k` indices for all finite sets of moves in `H`. They serve the
pairs of subgroups in `M`. -/
def Charts {J : Type} [Group J] (H : Subgroup J) (k : ℕ) (M : Set (Subgroup J × Subgroup J)) :
    Prop :=
  ∀ P : Finset J, (∀ g ∈ P, g ∈ H) → ∃ R T : Finset J,
    IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) M T

theorem Charts.sub {J : Type} [Group J] {H : Subgroup J} {k : ℕ}
    {M M' : Set (Subgroup J × Subgroup J)} (h : Charts H k M) (s : M' ⊆ M) :
    Charts H k M' := fun P hP => by
  obtain ⟨R,T,c⟩ := h P hP
  exact ⟨R,T,c.sub s⟩

/-! ### Changes of a chart -/

/-- Types that have the moves `P₀` can be joined into one type, and empty sets can be added. -/
theorem IsChart.join {J I : Type} [Group J] [Fintype I] {H : Subgroup J} {c : I → ℕ}
    {P R : I → Finset J} {M : Set (Subgroup J × Subgroup J)} {T P₀ : Finset J}
    (h : IsChart H c P R M T) (hH : ∀ g ∈ P₀, g ∈ H) (hP : ∀ i, P₀ ⊆ P i) {k : ℕ}
    (hk : ∑ i, c i ≤ k) :
    IsChart H (fun _ : Unit => k) (fun _ => P₀) (fun _ => Finset.univ.biUnion R) M T where
  moves _ := hH
  reps _ g hg := by
    obtain ⟨i,-,hg⟩ := Finset.mem_biUnion.mp hg
    exact h.reps i g hg
  tests := h.tests
  one := h.one
  symm := h.symm
  rule q hq := by
    obtain ⟨D,r,mem,⟨cov,W,hW,win⟩,ok⟩ := h.rule q hq
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Σ i, Fin (c i)) ≤ Fintype.card (Fin k) by simpa using hk)
    let E (j : Fin k) : Set (Name J q) := {z | ∃ a : Σ i, Fin (c i), e a = j ∧ z ∈ D a.1 a.2}
    let s (j : Fin k) (z : Name J q) : J :=
      if h : ∃ a, e a = j then r h.choose.1 h.choose.2 z else 1
    have on (a : Σ i, Fin (c i)) (z : Name J q) : s (e a) z = r a.1 a.2 z := by
      have h : ∃ b, e b = e a := ⟨a,rfl⟩
      have eq := e.injective h.choose_spec
      simp only [s,dite_eq_left h]
      rw [eq]
    have inE (a : Σ i, Fin (c i)) (z : Name J q) : z ∈ E (e a) ↔ z ∈ D a.1 a.2 := by
      refine ⟨?_,fun hz => ⟨a,rfl,hz⟩⟩
      rintro ⟨b,hb,hz⟩
      obtain rfl := e.injective hb
      exact hz
    refine ⟨fun _ => E,fun _ => s,?_,⟨fun z => ?_,W,hW,fun y z eq _ j => ⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
    · rintro _ _ z ⟨a,rfl,hz⟩
      change s (e a) z ∈ _
      rw [on]
      exact Finset.mem_biUnion.mpr ⟨a.1,Finset.mem_univ _,mem _ _ _ hz⟩
    · obtain ⟨i,j,hz⟩ := cov z
      exact ⟨(),e ⟨i,j⟩,(inE ⟨i,j⟩ z).mpr hz⟩
    · rintro ⟨a,ha,hz⟩
      exact ⟨a,ha,(win y z eq a.1 a.2).1.mp hz⟩
    · rintro ⟨a,ha,hz⟩
      exact ⟨a,ha,(win y z eq a.1 a.2).1.mpr hz⟩
    · rintro ⟨a,rfl,hz⟩
      change s (e a) y = s (e a) z
      rw [on,on]
      exact (win y z eq a.1 a.2).2 hz
    · rintro L K hK z hz _ g hg _ ⟨a,rfl,hu⟩ v
      change z (s (e a) z) = z (s (e a) (g • z) * g)
      rw [on,on]
      exact ok L K hK z hz a.1 g (hP a.1 hg) a.2 hu ((inE a _).mp v)

/-- A chart for names on the group `H` gives a chart in `H` for names on `J`: restrict the names. -/
theorem IsChart.extend {J I : Type} [Group J] (H : Subgroup J) {c : I → ℕ} {P R : I → Finset H}
    {M : Set (Subgroup H × Subgroup H)} {T : Finset H} (h : IsChart (⊤ : Subgroup H) c P R M T) :
    IsChart H c (fun i => (P i).map (Function.Embedding.subtype _))
      (fun i => (R i).map (Function.Embedding.subtype _))
      {p | (p.1.subgroupOf H,p.2.subgroupOf H) ∈ M} (T.map (Function.Embedding.subtype _)) := by
  have inH (A : Finset H) : ∀ g ∈ A.map (Function.Embedding.subtype (· ∈ H)), g ∈ H := by
    intro g hg
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hg
    exact a.property
  refine ⟨fun _ => inH _,fun _ => inH _,inH _,Finset.mem_map.mpr ⟨1,h.one,rfl⟩,?_,fun q hq => ?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_map.mpr ⟨a⁻¹,h.symm a ha,rfl⟩
  obtain ⟨D,r,mem,⟨cov,W,-,win⟩,ok⟩ := h.rule q (by rwa [Finset.card_map] at hq)
  let cut (z : Name J q) : Name H q := ⟨fun v => z v.val⟩
  refine ⟨fun i j => {z | cut z ∈ D i j},fun i j z => (r i j (cut z)).val,
    fun i j z hz => Finset.mem_map.mpr ⟨_,mem i j _ hz,rfl⟩,⟨fun z => cov (cut z),
      W.map (Function.Embedding.subtype _),inH _,fun y z e i j => ?_⟩,?_⟩
  · obtain ⟨a,b⟩ := win (cut y) (cut z)
      (fun w hw => e w.val (Finset.mem_map.mpr ⟨w,hw,rfl⟩)) i j
    exact ⟨a,fun hy => congrArg Subtype.val (b hy)⟩
  · intro L K hK z hz i g hg j u v
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    have val : Valid (L.subgroupOf H) (K.subgroupOf H) T (cut z) :=
      ⟨fun v w m => hz.coset (show v.val⁻¹*w.val ∈ L from m),
        fun s hs v e => hz.detect (Finset.mem_map.mpr ⟨s,hs,rfl⟩) v.val e⟩
    exact ok _ _ hK (cut z) val i a ha j u v

end PolycyclicQuotients
