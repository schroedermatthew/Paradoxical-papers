import Paper5.ReductionBypass

/-! # From uniform short routes to the crossing condition, equation (35) -/

namespace Paper5.Reduction
open Classical Finset Cayley

variable {G : Type} [Group G] {S : Finset G} {P : Set G} {m p : ℕ}
  {C : ℤ} {f : G → G → ℤ}

/-- Choose one adjacent exterior vertex for each component of the holes.
A walk from this vertex into a hole shortens to at most m steps. -/
theorem Holes.retract (a : Ambient S) (b : Holes S P m) :
    ∃ τ : G → G, (∀ x, τ x ∉ P) ∧ (∀ x, Reach (Edge S) m x (τ x)) ∧
      (∀ x, x ∉ P → τ x = x) ∧ ∀ x y, Edge S x y → Reach (Edge S) (m+1) (τ x) (τ y) := by
  let R (u v : G) := Edge S u v ∧ v ∈ P
  let exits (x : G) := {y | y ∉ P ∧ ∃ n, Reach R n y x}
  have sub (x y : G) (hy : y ∈ P) (e : Edge S x y) : exits x ⊆ exits y := by
    rintro z ⟨out,n,h⟩
    exact ⟨out,n+1,h.next ⟨e,hy⟩⟩
  have ne (x : G) : (exits x).Nonempty := by
    obtain ⟨y,out,h⟩ := b.escape a x
    suffices go : ∀ n v, Reach (Edge S) n y v → (exits v).Nonempty from
      go _ _ (h.rev (edge_symm a.symm))
    intro n v t
    induction n generalizing v with
    | zero => exact (show y = v from t) ▸ (show (exits y).Nonempty from ⟨y,out,0,rfl⟩)
    | succ n ih =>
      rcases t with t|⟨u,t,e⟩
      · exact ih _ t
      by_cases hv : v ∈ P
      · exact (ih u t).mono (sub u v hv e)
      exact ⟨v,hv,0,rfl⟩
  have short (y : G) (n : ℕ) (x : G) (h : Reach R n y x) :
      x = y ∨ (x ∈ P ∧ ∃ U : Finset G, x ∈ U ∧ U ⊆ b.part x ∧
        ∀ v ∈ U, Reach (Edge S) U.card y v) := by
    induction n generalizing x with
    | zero => exact .inl (show y = x from h).symm
    | succ n ih =>
      rcases h with h|⟨z,h,e,hx⟩
      · exact ih _ h
      refine .inr ⟨hx,?_⟩
      rcases ih z h with rfl|⟨hz,U,mem,inc,d⟩
      · refine ⟨{x},mem_singleton_self _,singleton_subset_iff.mpr (b.mem _ hx),fun v hv => ?_⟩
        rw [mem_singleton.mp hv,card_singleton]
        exact (Reach.refl 0 _).next e
      rw [b.same z hz x hx e] at inc
      by_cases old : x ∈ U
      · exact ⟨U,old,inc,d⟩
      refine ⟨insert x U,mem_insert_self _ _,insert_subset (b.mem x hx) inc,fun v hv => ?_⟩
      rw [card_insert_of_notMem old]
      rcases mem_insert.mp hv with rfl|hv
      · exact (d _ mem).next e
      exact .inl (d _ hv)
  let pick (E : Set G) (h : E.Nonempty) := h.some
  let τ (x : G) := pick (exits x) (ne x)
  have info (x : G) : τ x ∈ exits x := (ne x).some_mem
  have near (x : G) : Reach (Edge S) m x (τ x) := by
    obtain ⟨n,h⟩ := (info x).2
    rcases short _ n _ h with e|⟨hx,U,mem,inc,d⟩
    · rw [← e]; exact Reach.refl _ _
    exact ((d x mem).mono ((card_le_card inc).trans (b.size _ hx))).rev (edge_symm a.symm)
  have ident (x : G) (hx : x ∉ P) : τ x = x := by
    obtain ⟨n,h⟩ := (info x).2
    exact ((short _ n _ h).resolve_right fun a => hx a.1).symm
  refine ⟨τ,fun x => (info x).1,near,ident,fun x y e => ?_⟩
  by_cases hx : x ∈ P
  · by_cases hy : y ∈ P
    · have eq : exits x = exits y := Set.Subset.antisymm (sub x y hy e)
        (sub y x hx (edge_symm a.symm _ _ e))
      have t : τ x = τ y := by unfold τ; congr 1
      rw [t]
      exact Reach.refl _ _
    rw [ident y hy]
    exact ((near x).rev (edge_symm a.symm)).next e
  rw [ident x hx]
  exact (((near y).rev (edge_symm a.symm)).next (edge_symm a.symm x y e)).rev (edge_symm a.symm)

theorem Short.crosses [Countable G] (a : Ambient S) (b : Holes S P m)
    (h : Short S C P f m p) : Crosses S C P f := by
  intro v U hu inf other fin
  obtain ⟨τ,out,near,ident,adj⟩ := b.retract a
  let V := {x | Connected S v x ∧ τ x ∈ U}
  have sub : U ⊆ V := fun x hx => ⟨(hu hx).1,by rw [ident _ (hu hx).2]; exact hx⟩
  have sub' : outside S P v \ U ⊆ outside S ∅ v \ V := by
    intro x hx
    refine ⟨⟨hx.1.1,Set.notMem_empty _⟩,fun h => hx.2 ?_⟩
    rw [← ident x hx.1.2]
    exact h.2
  have iv : V.Infinite := inf.mono sub
  have io := other.mono sub'
  have c := a.crosses (f := fun _ _ => 0) (C := 1) (fun _ _ _ => zero_lt_one) v V
    (fun _ t => ⟨t.1,Set.notMem_empty _⟩) iv io
  obtain ⟨D⟩ := metric S
  let n := p
  have small := (fin.image Prod.fst).biUnion (fun z _ => D.finite z (m+n))
  apply c
  apply (small.prod S.finite_toSet).subset
  rintro ⟨x,s⟩ ⟨hx,hs,hy,_⟩
  have path := h _ (out x) _ (out (x*s)) (adj _ _ ⟨s,hs,rfl⟩)
  have no : τ (x*s) ∉ U := fun z => hy.2 ⟨hy.1.1,z⟩
  obtain ⟨z,hz,t,ht,ac,lt,r⟩ := first_cross hu hx.2 no path
  have d : D.d z x ≤ m+n := by
    rw [D.symm]
    exact (D.triangle _ (τ x) _).trans
      (Nat.add_le_add (reach_close D.toDistance (near x)) (reach_close D.toDistance r))
  exact ⟨Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr
    ⟨⟨(z,t),⟨hz,ht,ac,lt⟩,rfl⟩,d⟩⟩,hs⟩

end Paper5.Reduction

