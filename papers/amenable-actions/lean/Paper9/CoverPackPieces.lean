import Paper9.CoverPackDefs

/-! §3.2. One source sheet, one target sheet and the two row
numbers select a compact open bisection from an arrow packing. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    [CompactSpace X]

namespace ArrowPacking
variable (p : E.ArrowPacking A B m n)

def part (i : Fin m) (j : Fin n) (s t : I) : Set A :=
  {x | x.val.2 = s ∧ p.sheet i x = t ∧ p.row i x = j}

def piece (i : Fin m) (j : Fin n) (s t : I) : Set D :=
  p.arrow i '' p.part i j s t

omit [CompactSpace X] [Finite I] in
lemma part_clopen (i : Fin m) (j : Fin n) (s t : I) : IsClopen (p.part i j s t) :=
  ((isClopen_discrete {s}).preimage (continuous_snd.comp continuous_subtypeVal)).inter
    (((p.lc_sheet i).isClopen_fiber t).inter ((p.lc_row i).isClopen_fiber j))

lemma bisection (a : IsClopen A) (i : Fin m) (j : Fin n) (s t : I) :
    IsCompact (p.piece i j s t) ∧ IsOpen (p.piece i j s t) ∧
      InjOn E.src (p.piece i j s t) ∧ InjOn E.dst (p.piece i j s t) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp a.isClosed.isCompact
  have c := p.part_clopen i j s t
  refine ⟨c.isClosed.isCompact.image (p.cont i),isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,b,h⟩ := E.src_local (p.arrow i x)
    let U := p.part i j s t ∩ p.arrow i ⁻¹' u.source
    have o : IsOpen (Subtype.val '' U) :=
      a.isOpen.isOpenMap_subtypeVal _ (c.isOpen.inter (u.open_source.preimage (p.cont i)))
    have m : (E.src (p.arrow i x),s) ∈ Subtype.val '' U :=
      ⟨x,⟨hx,b⟩,Prod.ext (p.src i x).symm hx.1⟩
    have cp : Continuous (fun d => (E.src d,s)) := E.src_continuous.prodMk continuous_const
    filter_upwards [u.open_source.mem_nhds b,cp.continuousAt (o.mem_nhds m)] with d hd q
    obtain ⟨y,hy,e⟩ := q
    refine ⟨y,hy.1,u.injOn hy.2 hd ?_⟩
    rw [← h,p.src]
    exact congrArg Prod.fst e
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [p.src,p.src] at e
    exact congrArg (p.arrow i) (Subtype.ext (Prod.ext e (hx.1.trans hy.1.symm)))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  exact congrArg (p.arrow i) (p.inj i i x y (hx.2.2.trans hy.2.2.symm)
    (hx.2.1.trans hy.2.1.symm) e).2

end ArrowPacking
end Paper9.Cut.Etale
