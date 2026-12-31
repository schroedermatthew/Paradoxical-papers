import Paper9.AbsorbMatch

/-! §6.3. A clopen family of pairs of classes to interchange.
Points of two indexed classes cannot meet at the old level unless
both their sparse representatives and their sides agree. -/

open Set Filter Topology TopologicalSpace
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {A : Exhaustion R}
    {k : ℕ} {P : Finset (Clopens X)} {p : Profile A k P}

structure Packet (p : Profile A k P) where
  l : ℕ
  le : k ≤ l
  D : Set X
  cl : IsClopen D
  sp : Sparse (A.T l) D
  f : X → X
  cf : Continuous f
  mv : ∀ x, A.T l x (f x)
  align : ∀ x ∈ D, p.Same x (f x) ∧ ¬ A.T k x (f x)

namespace Packet
variable (B : Packet p)

def side (b : Bool) (x : X) := if b then B.f x else x
def cell (b : Bool) (g : X ≃ₜ X) (x : X) := g (B.side b x)
def Active (z : X) := ∃ x ∈ B.D, ∃ b, ∃ g ∈ p.F, B.cell b g x = z

lemma side_cont (b) : Continuous (B.side b) := by
  cases b
  · exact continuous_id
  · exact B.cf

lemma side_move (b x) : A.T B.l x (B.side b x) := by
  cases b
  · exact (A.tower _).equiv.refl _
  · exact B.mv x

lemma side_same (b) {x} (hx : x ∈ B.D) : p.Same (B.side b x) (B.side (!b) x) := by
  cases b
  · exact (B.align x hx).1
  · exact p.same_eqv.symm (B.align x hx).1

lemma cell_move (b) {g} (hg : g ∈ p.F) (x) : A.T B.l x (B.cell b g x) :=
  (A.tower _).equiv.trans (B.side_move b x) (A.mono B.le (p.move g hg _))

lemma unique {x y : X} (hx : x ∈ B.D) (hy : y ∈ B.D)
    {b c : Bool} {g h : X ≃ₜ X} (hg : g ∈ p.F) (hh : h ∈ p.F)
    (r : A.T k (B.cell b g x) (B.cell c h y)) : x = y ∧ b = c := by
  have t := (A.tower B.l).equiv
  have e := B.sp hx hy (t.trans (B.cell_move b hg x)
    (t.trans (A.mono B.le r) (t.symm (B.cell_move c hh y))))
  subst y
  have s := (A.tower k).equiv
  have rel : A.T k (B.side b x) (B.side c x) :=
    s.trans (p.move _ hg _) (s.trans r (s.symm (p.move _ hh _)))
  refine ⟨rfl,?_⟩
  cases b <;> cases c
  · rfl
  · exact ((B.align x hx).2 rel).elim
  · exact ((B.align x hx).2 (s.symm rel)).elim
  · rfl

lemma side_open (b) : IsOpenMap (B.side b) := by
  intro U o
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let t := A.tower B.l
  obtain ⟨h,he,m⟩ := t.moves _ _ (B.side_move b x)
  have eq := stable_eq t h.continuous (B.side_cont b)
    (fun z => t.equiv.trans (t.equiv.symm (m z)) (B.side_move b z)) he
  obtain ⟨V,sub,ov,vx⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) eq)
  apply mem_of_superset ((h.isOpenMap V ov).mem_nhds ⟨x,vx,he⟩)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,(sub hy).1,(show h y = B.side b y from (sub hy).2).symm⟩

lemma active_open : IsOpen {z | B.Active z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,b,g,hg,rfl⟩
  refine mem_of_superset ((g.isOpenMap.comp (B.side_open b)) _ B.cl.isOpen |>.mem_nhds
    (mem_image_of_mem _ hx)) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,hy,b,g,hg,rfl⟩

variable [CompactSpace X]

lemma active_closed : IsClosed {z | B.Active z} := by
  have e : {z | B.Active z} = ⋃ b, ⋃ g ∈ p.F, B.cell b g '' B.D := by
    ext z
    simp only [mem_ofPred,Active,mem_iUnion,mem_image]
    exact ⟨fun ⟨x,hx,b,g,hg,h⟩ => ⟨b,g,hg,x,hx,h⟩,
      fun ⟨b,g,hg,x,hx,h⟩ => ⟨x,hx,b,g,hg,h⟩⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun b => p.fin.isClosed_biUnion
    (fun g _ => (B.cl.isClosed.isCompact.image (g.continuous.comp (B.side_cont b))).isClosed)

end Packet
end Paper9.Absorb
