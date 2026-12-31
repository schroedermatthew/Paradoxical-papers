import Paper9.CutIter

/-! §2.3. Distinct iterates are disjoint because a positive iterate is matched while each starting point is unmatched. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

variable (p : Packing G A B (Fin m) (Fin m)) (u : X → G)
    {T : Finset G} {M : Match G A B} {q : ℕ}
    (good : ∀ i x, (p.step i x).1 ∈ T) (hc : M.Clean T q)
    (back : ∀ y, M.taken y → u y • y ∈ M.src ∧ M.f (u y • y) • u y • y = y)

include good hc back in
lemma reverse_step (i : Fin m) (x : X) (hx : x ∈ A \ M.src) (k : ℕ) (hk : k < q) :
    p.pos u (k+1) i x ∈ M.src ∧
    M.f (p.pos u (k+1) i x) • p.pos u (k+1) i x = p.dest u k i x := by
  obtain ⟨a,b⟩ := p.valid u good hc back i x hx k hk.le
  rw [Packing.succ]
  exact back _ (hc hk b ⟨_,good (p.row u k i x) (p.pos u k i x),rfl⟩ (p.into _ _ a))

include good hc back in
lemma walk_inj (i j : Fin m) (x y : X) (hx : x ∈ A \ M.src) (hy : y ∈ A \ M.src)
    (k l : ℕ) (hk : k ≤ q) (hl : l ≤ q)
    (e : p.row u k i x = p.row u l j y) (f : p.pos u k i x = p.pos u l j y) :
    k = l ∧ i = j ∧ x = y := by
  induction k generalizing l with
  | zero =>
    rw [Packing.zero] at f
    cases l with
    | zero => exact ⟨rfl,e,f.trans (p.zero _ _ _)⟩
    | succ l => exact (hx.2 (f.symm ▸ (reverse_step p u good hc back j y hy l hl).1)).elim
  | succ k ih =>
    cases l with
    | zero =>
      rw [Packing.zero] at f
      exact (hy.2 (f ▸ (reverse_step p u good hc back i x hx k hk).1)).elim
    | succ l =>
      have eq := (reverse_step p u good hc back i x hx k hk).2
      rw [f,(reverse_step p u good hc back j y hy l hl).2] at eq
      obtain ⟨a,b⟩ := p.inj (p.row u k i x) (p.row u l j y) _ _
        (p.valid u good hc back i x hx k (by omega)).1
        (p.valid u good hc back j y hy l (by omega)).1 e eq.symm
      obtain ⟨c,h⟩ := ih l (by omega) (by omega) a b
      exact ⟨congrArg Nat.succ c,h⟩

theorem lemma2 [ContinuousConstSMul G X] [CompactSpace X]
    (ha : IsClopen A) (hb : IsClopen B) (h : Fits G A B m m) (q : ℕ) :
    ∃ U ⊆ A, IsClopen U ∧ Fits G (A \ U) B 1 1 ∧ Fits G U A ((q+1)*m) m := by
  obtain ⟨k⟩ := h
  let T := (finite_iUnion fun i => ((k.lc i).comp Prod.fst).range_finite).toFinset
  have g (i x) : (k.step i x).1 ∈ T := by
    unfold T
    rw [Set.Finite.mem_toFinset]
    exact mem_iUnion.mpr ⟨i, mem_range_self x⟩
  obtain ⟨L,c⟩ := Match.avoid ha hb T q
  obtain ⟨v,l,b⟩ := L.inverse
  let U := A \ L.src
  refine ⟨U,sdiff_subset,(ha.inter L.op.compl),?_,?_⟩
  · have sub : A \ U ⊆ L.src := by
      intro x hx
      exact of_not_not fun t => hx.2 ⟨hx.1,t⟩
    refine ⟨⟨fun _ x => (L.f x,0),fun _ => L.lc.comp (fun t => (t,0)),
      fun _ x hx => L.into _ (sub hx),?_⟩⟩
    exact fun _ _ _ _ hx hy _ eq => ⟨Subsingleton.elim _ _,L.inj (sub hx) (sub hy) eq⟩
  have w : Nonempty (Packing G U A (Fin (q+1) × Fin m) (Fin m)) := by
    refine ⟨⟨fun t => k.walk v t.1.val t.2,
      fun t => k.walk_lc v l _ _,fun t x hx =>
      (k.valid v g c b t.2 x hx t.1.val (Nat.le_of_lt_succ t.1.isLt)).1,?_⟩⟩
    intro i j x y hx hy e f
    obtain ⟨a,s,t⟩ := walk_inj k v g c b i.2 j.2 x y hx hy i.1.val j.1.val
      (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ j.1.isLt) e f
    exact ⟨Prod.ext (Fin.ext a) s,t⟩
  exact ⟨w.some.relabel finProdFinEquiv.symm.toEmbedding (Function.Embedding.refl _)⟩

end Paper9.Cut
