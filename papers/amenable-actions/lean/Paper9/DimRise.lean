import Paper9.DimSpread
import Paper9.DimAround

/-! The inductive step of Theorem 22. The number of final tiles
is the number of kernel tiles times the palette size. It does not
depend on the scale or the number of intermediate layers. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

variable [N.Normal] [M.Normal]

omit [N.Normal] in
lemma small_of_good (h : Good N X) : ∃ d : ℕ, Small N X d := by
  obtain ⟨d,e⟩ := h {1}
  refine ⟨d,fun A m => ?_⟩
  obtain ⟨v,a,b⟩ := e A m
  refine ⟨v,fun i g hg => a _ g ?_,b⟩
  exact Finset.mem_mul.mpr ⟨1,Finset.mem_singleton_self _,_,hg,one_mul _⟩

lemma clipped (n : Good N X) (D : Finset H) :
    ∃ l : ℕ, ∀ L, Over N D L →
      ∃ W : Fin l → Set X, (∀ i, IsClopen (W i)) ∧ (∀ i, Clip L N (W i)) ∧
        ∀ x, ∃ i, x ∈ W i := by
  obtain ⟨l,h⟩ := n D
  refine ⟨l,fun L o => ?_⟩
  obtain ⟨A,m,s⟩ := over_sub o
  obtain ⟨v,t,c⟩ := h A m
  exact ⟨fun i => (v i).U,fun i => (v i).cl,fun i g hg =>
    (v i).inside (t i) _ (s hg),c⟩

variable [ContinuousConstSMul H X]

omit [M.Normal] in
lemma assemble (le : N ≤ M) (n : Good N X) {d : ℕ} (sm : Small N X d)
    (b : 1 ∈ B) (bm : ∀ g ∈ B, g ∈ M) (sb : Sym B)
    (pack : Packed N B (B⁻¹ * around D * B) k) :
    ∃ p : Fin (d * (k+1)) → Tile M X, (∀ i, (p i).ok D) ∧ ∀ x, ∃ i, x ∈ (p i).U := by
  let E := B⁻¹ * around D * B
  obtain ⟨l,c⟩ := clipped n (E⁻¹*E)
  have sub : B ⊆ E := (region b D).1
  obtain ⟨L,o,h⟩ := stages sm b sb pack l sub (region b D).2 (fun g hg => ⟨g,hg,rfl⟩)
  obtain ⟨W,w,u,z⟩ := c L o
  obtain ⟨p,r,m⟩ := h W w u
  have i : B⁻¹ * D * B ⊆ E := by
    intro g hg
    obtain ⟨a,t,y,j,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨f,q,v,x,rfl⟩ := Finset.mem_mul.mp t
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,q,_,
      Finset.mem_insert_of_mem (Finset.mem_union_left _ x),rfl⟩,_,j,rfl⟩
  have safe (a) : (p a).safe B (B⁻¹*D*B) := fun g hg => r a _ (i hg)
  choose v hv cv using fun a j => spread le bm sb (p a) (safe a) j
  let e := (finProdFinEquiv (m := d) (n := k+1))
  refine ⟨fun j => v (e.symm j).1 (e.symm j).2,fun _ => hv _ _,fun x => ?_⟩
  obtain ⟨a,ha⟩ := z x
  obtain ⟨j,g,hg,ne⟩ := m a x ha
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp ne
  refine ⟨e (j,y),?_⟩
  simp only [e.symm_apply_apply]
  exact cv _ _ x ⟨g,hg,hy⟩

theorem rise (le : N ≤ M) (n : Good N X)
    (boxes : ∀ C : Finset H, ∃ k : ℕ, ∀ S : Finset H, (∀ s ∈ S, s ∈ M) →
      ∃ B : Finset H, 1 ∈ B ∧ (∀ b ∈ B, b ∈ M) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
        Packed N B (B⁻¹ * C * S * B) k) : Good M X := by
  intro C
  obtain ⟨k,t⟩ := boxes (around C)
  obtain ⟨d,sm⟩ := small_of_good n
  refine ⟨d*(k+1),fun S m => ?_⟩
  obtain ⟨A,a,i⟩ := enlarge C S m
  obtain ⟨B,b,q,s,p⟩ := t A a
  apply assemble le n sm b q s
  rw [mul_assoc B⁻¹ (around C) A] at p
  apply p.restrict
  intro g hg
  obtain ⟨e,j,y,u,rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨l,z,v,r,rfl⟩ := Finset.mem_mul.mp j
  exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,z,_,i r,rfl⟩,_,u,rfl⟩,rfl⟩

end Paper9.Dim
