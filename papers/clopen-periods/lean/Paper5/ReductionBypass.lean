import Paper5.ReductionRoutes

namespace Paper5.Reduction
open Classical Finset Cayley
open scoped Pointwise

variable {G : Type} [Group G] {S : Finset G} {P : Set G} {m n p : ℕ}
  {C : ℤ} {f : G → G → ℤ}

theorem edge_symm (hs : ∀ s ∈ S, s⁻¹ ∈ S) (u v : G) (h : Edge S u v) : Edge S v u := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨_,hs _ t,mul_inv_cancel_right _ _⟩

theorem reach_close (D : Distance S) {x y : G} (h : Reach (Edge S) n x y) : D.d x y ≤ n := by
  induction n generalizing y with
  | zero =>
    rw [show y = x from (show x = y from h).symm,D.self]
  | succ n ih =>
    rcases h with h|⟨u,h,s,t,rfl⟩
    · exact Nat.le_succ_of_le (ih h)
    · exact (D.triangle _ u _).trans (Nat.add_le_add (ih h) (D.step _ _ t))

theorem connected_of_reach {x y : G} (h : Reach (Edge S) n x y) : Connected S x y := by
  induction n generalizing y with
  | zero => exact (show x = y from h) ▸ Relation.EqvGen.refl _
  | succ n ih =>
    rcases h with h|⟨u,h,t⟩
    · exact ih h
    · exact .trans _ _ _ (ih h) (.rel _ _ t)

theorem Holes.escape (a : Ambient S) (b : Holes S P m) (x : G) :
    ∃ y ∉ P, Reach (Edge S) m x y := by
  by_contra! no
  have inner {n} (le : n ≤ m) (y : G) (h : Reach (Edge S) n x y) : y ∈ P :=
    by_contra fun out => no y out (h.mono le)
  have hx := inner (Nat.zero_le m) x (Reach.refl 0 _)
  have grow (n : ℕ) (le : n ≤ m) : ∃ U : Finset G, U.card = n+1 ∧
      ∀ y ∈ U, Reach (Edge S) n x y ∧ b.part y = b.part x := by
    induction n with
    | zero => exact ⟨{x},by simp,fun y h => by rw [mem_singleton.mp h]; exact ⟨Reach.refl _ _,rfl⟩⟩
    | succ n ih =>
      obtain ⟨U,hu,u⟩ := ih (by omega)
      obtain ⟨y,hy,ne⟩ : ∃ y ∈ U * S, y ∉ U := by
        by_contra! neg
        have h := (a.right U).trans (card_le_card (show U * S ⊆ U from fun z => neg z))
        omega
      obtain ⟨z,hz,s,hs,rfl⟩ := mem_mul.mp hy
      refine ⟨insert (z*s) U,by rw [card_insert_of_notMem ne,hu],fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · have t : Edge S z (z*s) := ⟨s,hs,rfl⟩
        have h := (u z hz).1.next t
        exact ⟨h,(b.same z (inner (by omega) z (u z hz).1) _ (inner le _ h) t).symm.trans
          (u z hz).2⟩
      exact ⟨.inl (u y hy).1,(u y hy).2⟩
  obtain ⟨U,h,u⟩ := grow m le_rfl
  have sub : U ⊆ b.part x := by
    intro z hz
    rw [← (u z hz).2]
    exact b.mem z (inner le_rfl _ (u z hz).1)
  have t := (card_le_card sub).trans (b.size x hx)
  omega

theorem first_cross {x y v : G} {U : Set G} (hu : U ⊆ outside S P v)
    (hx : x ∈ U) (hy : y ∉ U) (h : Reach (FreeStep S C P f) n x y) :
    ∃ z ∈ U, ∃ s ∈ S, z*s ∈ outside S P v \ U ∧ f z s < C ∧ Reach (Edge S) n x z := by
  induction n generalizing y with
  | zero => exact (hy ((show x = y from h) ▸ hx)).elim
  | succ n ih =>
    have lift {u : G} (t : Reach (FreeStep S C P f) n x u) (o : u ∉ U) :
        ∃ z ∈ U, ∃ s ∈ S, z*s ∈ outside S P v \ U ∧ f z s < C ∧ Reach (Edge S) (n+1) x z := by
      obtain ⟨z,hz,s,hs,out,low,near⟩ := ih o t
      exact ⟨z,hz,s,hs,out,low,.inl near⟩
    rcases h with h|⟨z,h,_,out,s,hs,rfl,low⟩
    · exact lift h hy
    by_cases hz : z ∈ U
    · have conn : Connected S v (z*s) :=
        .trans _ _ _ (hu hz).1 (.rel _ _ ⟨s,hs,rfl⟩)
      refine ⟨z,hz,s,hs,⟨⟨conn,out⟩,hy⟩,low,.inl (h.map ?_)⟩
      rintro u w ⟨_,_,q,t,rfl,_⟩
      exact ⟨_,t,rfl⟩
    exact lift h hz

end Paper5.Reduction
