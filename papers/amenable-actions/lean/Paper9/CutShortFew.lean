import Paper9.CutShortMatch

/-! §3.1. Quantitative form of Lemma 2. The matched part uses
one original label. On the unmatched part the packing consists
of the first q + 1 positions of the alternating walks. -/

open Set
open scoped Classical
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [CompactSpace X] {A B : Set X} {S : Set G} {L m : ℕ}

theorem short_few (ha : IsClopen A) (hb : IsClopen B) (k : Short G S L A B m m) (q : ℕ) :
    ∃ U ⊆ A, IsClopen U ∧ Short G S L (A \ U) B 1 1 ∧
      Short G S (q*(L+L)) U A ((q+1)*m) m := by
  obtain ⟨p,hp⟩ := k
  let T := (finite_iUnion fun i => ((p.lc i).comp Prod.fst).range_finite).toFinset
  have g (i x) : (p.step i x).1 ∈ T := by
    unfold T
    rw [Set.Finite.mem_toFinset]
    exact mem_iUnion.mpr ⟨i,mem_range_self x⟩
  have ht : ∀ t ∈ T, Words S L t := by
    intro t h
    unfold T at h
    rw [Set.Finite.mem_toFinset] at h
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp h
    exact hp i x
  obtain ⟨M,c,r⟩ := Match.avoid_within ha hb T q
  obtain ⟨v,l,s,b⟩ := M.inverse_within r ht
  let U := A \ M.src
  refine ⟨U,sdiff_subset,ha.inter M.op.compl,?_,?_⟩
  · have sub : A \ U ⊆ M.src := by
      intro x hx
      exact of_not_not fun t => hx.2 ⟨hx.1,t⟩
    let f : X → G := fun x => if x ∈ M.src then M.f x else 1
    have lc : IsLocallyConstant f :=
      (test M.op).comp₂ M.lc (fun a t => if a then t else 1)
    have eq (x) (hx : x ∈ A \ U) : f x = M.f x := ite_eq_left (sub hx)
    refine ⟨⟨fun _ x => (f x,0),fun _ => lc.comp (fun t => (t,0)),?_,?_⟩,?_⟩
    · intro i x hx
      change f x • x ∈ B
      rw [eq x hx]
      exact M.into _ (sub hx)
    · intro i j x y hx hy _ e
      change f x • x = f y • y at e
      rw [eq x hx,eq y hy] at e
      exact ⟨Subsingleton.elim _ _,M.inj (sub hx) (sub hy) e⟩
    · intro i x
      change Words S L (f x)
      unfold f
      split
      · exact ht _ (r x ‹_›)
      exact .one _
  let w : Packing G U A (Fin (q+1) × Fin m) (Fin m) :=
    ⟨fun t => p.walk v t.1.val t.2,fun _ => p.walk_lc v l _ _,
      fun t x hx => (p.valid v g c b t.2 x hx t.1.val (Nat.le_of_lt_succ t.1.isLt)).1,by
      intro i j x y hx hy e f
      obtain ⟨a,z,t⟩ := walk_inj p v g c b i.2 j.2 x y hx hy i.1.val j.1.val
        (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ j.1.isLt) e f
      exact ⟨Prod.ext (Fin.ext a) z,t⟩⟩
  refine ⟨w.relabel finProdFinEquiv.symm.toEmbedding (Function.Embedding.refl _),?_⟩
  intro i x
  let t : Fin (q+1) × Fin m := finProdFinEquiv.symm i
  exact (p.walk_words v hp s t.1.val t.2 x).mono
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ t.1.isLt))

end Paper9.Cut
