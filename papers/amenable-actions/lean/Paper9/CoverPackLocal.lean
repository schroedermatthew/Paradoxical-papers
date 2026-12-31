import Paper9.CoverPackDefs

/-! §3.2. At a given source use a full bisection extending the
specified arrow, and a permutation sending the sheet to its target.
The same instruction works near that source. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

omit [TopologicalSpace X] in
lemma choose_near {Y J : Type} [TopologicalSpace Y] [CompactSpace Y]
    [ZeroDimensionalSpace Y] {U : Set Y} (u : IsClopen U)
    (P : U → J → Prop) (d : J) (h : ∀ x, ∃ j, ∀ᶠ y in 𝓝 x, P y j) :
    ∃ f : Y → J, IsLocallyConstant f ∧ ∀ x : U, P x (f x) := by
  have loc (x : U) : ∃ (j : J) (V : Set Y), IsClopen V ∧ x.val ∈ V ∧
      ∀ z : U, z.val ∈ V → P z j := by
    obtain ⟨j,hj⟩ := h x
    obtain ⟨W,sub,o,m⟩ := mem_nhds_iff.mp hj
    obtain ⟨V,c,a,b⟩ := exists_isClopen_mem_of_isOpen
      (u.isOpen.isOpenMap_subtypeVal W o) (mem_image_of_mem _ m)
    refine ⟨j,V,c,a,fun z hz => ?_⟩
    obtain ⟨w,hw,e⟩ := b hz
    exact Subtype.ext e ▸ sub hw
  choose j V c a s using loc
  obtain ⟨F,hF⟩ := u.isClosed.isCompact.elim_finite_subcover V (fun x => (c x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,a _⟩)
  let flags (y : Y) (i : F) := y ∈ V i.val
  let val (p : F → Prop) := if e : ∃ i, p i then j e.choose.val else d
  refine ⟨val ∘ flags,(vector flags (fun _ => test (c _))).comp val,fun x => ?_⟩
  obtain ⟨i,m,t⟩ := mem_iUnion₂.mp (hF x.property)
  have e : ∃ i, flags x.val i := ⟨⟨i,m⟩,t⟩
  simp only [Function.comp_apply,val,dite_eq_left e]
  exact s _ x e.choose_spec

variable [TopologicalSpace I] [DiscreteTopology I]
    [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

namespace ArrowPacking
variable (p : E.ArrowPacking A B m n)

def correct (i : Fin m) (x : A) (g : E.Deck I × Fin n) :=
  E.label (x.val.1,false) g.1.1 = p.arrow i x ∧ g.2 = p.row i x ∧
    g.1 • incl x.val = incl (E.dst (p.arrow i x),p.sheet i x)

lemma local_instruction (i : Fin m) (x : A) : ∃ g, ∀ᶠ y in 𝓝 x, p.correct i y g := by
  obtain ⟨f,e,m⟩ := E.cover (p.arrow i x) false false
  rw [p.src] at e m
  let u (y : A) := (y.val.1,false)
  have cu : Continuous u := (continuous_fst.comp continuous_subtypeVal).prodMk continuous_const
  have lab : ∀ᶠ y in 𝓝 x, E.label (u y) f = p.arrow i y :=
    E.local_label ((E.label_continuous f).comp cu).continuousAt (p.cont i).continuousAt
      (Eventually.of_forall fun y => by rw [E.source,p.src]) e
  have color : ∀ᶠ y in 𝓝 x, (f • u y).2 = false := by
    have t : (f • u x).2 = false := congrArg Prod.snd m
    exact (continuous_snd.comp ((continuous_const_smul f).comp cu)).continuousAt
      ((isOpen_discrete {false}).mem_nhds t)
  have sh : ∀ᶠ y : A in 𝓝 x, y.val.2 = x.val.2 :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt
      ((isOpen_discrete {x.val.2}).mem_nhds (mem_singleton _))
  refine ⟨((f,Equiv.swap x.val.2 (p.sheet i x)),p.row i x),?_⟩
  filter_upwards [lab,color,sh,(p.lc_sheet i).eventually_eq x,(p.lc_row i).eventually_eq x]
    with y l c s v r
  refine ⟨l,r.symm,Prod.ext (Prod.ext ?_ c) ?_⟩
  · change (f • u y).1 = E.dst (p.arrow i y)
    rw [← E.target,l]
  change Equiv.swap x.val.2 (p.sheet i x) y.val.2 = p.sheet i y
  rw [s,v,Equiv.swap_apply_left]

end ArrowPacking
end Paper9.Cut.Etale
