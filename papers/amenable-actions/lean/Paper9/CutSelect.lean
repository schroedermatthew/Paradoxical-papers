import Paper9.CutTransfer
import Paper9.CutThree

/-! Lemma 4 with the original move at every point. The alternatives
are selected on the symbolic model, before pulling the answer back. -/
open Set Paper8.Fiber.Selection
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [MulAction G X]
    {C : Set X → Prop} {A B : Set X}

theorem choose_three [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
    [ContinuousConstSMul G X] (h : Paper8.TopologicallyAmenable G X) (a : IsClopen A)
    (p : Packing G A B (Fin 3) (Fin 2)) :
    ∃ r : Packing G A B (Fin 1) (Fin 1), ∀ x, ∃ i, (r.step 0 x).1 = (p.step i x).1 := by
  let u : Fin 1 × Port ≃ Fin 3 := Fintype.equivOfCardEq (by simp [Port])
  let v : Fin 2 ≃ Fin 1 × Bool := Fintype.equivOfCardEq (by simp)
  let q := p.relabel u.toEmbedding v.toEmbedding
  obtain ⟨t,ht,inj⟩ := one_port h a q
  refine ⟨⟨fun k x => ((q.step (k,t k x) x).1,(q.step (k,t k x) x).2.1),?_,
    fun _ _ hx => q.into _ _ hx,inj⟩,fun x => ⟨u (0,t 0 x),rfl⟩⟩
  exact fun k => (branch (ht k) (f := fun w => q.step (k,w)) (fun _ => q.lc _)).comp
    (fun z => (z.1,z.2.1))

variable [Countable G]

theorem lemma4 (h : Amenable G) (c : Law G C) (a : C A) (b : C B)
    (p : Chart G C A B (Fin 3) (Fin 2)) :
    ∃ q : Chart G C A B (Fin 1) (Fin 1), ∀ x, ∃ i, (q.step 0 x).1 = (p.step i x).1 := by
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic c (p.read_code c a b)
  obtain ⟨V,W,v,_,l,r,t,e⟩ := p.lift f
  obtain ⟨s,pick⟩ := choose_three (h.action Z) v t
  obtain ⟨q,eq⟩ := f.pull_chart l r s
  refine ⟨q,fun x => ?_⟩
  obtain ⟨i,hi⟩ := pick (f.e x)
  exact ⟨i,by rw [eq,hi,e]⟩

theorem test32 (h : Amenable G) (c : Law G C) : Test32 G C := by
  intro A B a b i j p
  obtain ⟨p⟩ := p
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic c (p.read_code c a b)
  obtain ⟨V,W,v,w,l,r,t,_⟩ := p.lift f
  exact f.down l r (three_two (h.action Z) V W v w i j ⟨t⟩)

theorem comparison (h : Amenable G) (c : Law G C) : AlmostUnperforated G C :=
  c.proposition3 (test32 h c)

end Paper9.Cut
