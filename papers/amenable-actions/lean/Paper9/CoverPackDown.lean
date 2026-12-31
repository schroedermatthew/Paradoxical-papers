import Paper9.CoverPackLocal

/-! §3.2. Restrict a full-bisection packing to the embedded
source. The target Boolean sheet is forced to be false. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

variable [TopologicalSpace I] [DiscreteTopology I]

/-- On the actual source the two descriptions agree on the arrow,
output row and endpoint, including the output sheet. -/
def Tracks (q : E.ArrowPacking A B m n)
    (p : Packing (E.Deck I) (embed A) (embed B) (Fin m) (Fin n)) : Prop :=
  ∀ i (x : A), q.correct i x (p.step i (incl x.val))

lemma track_down
    (p : Packing (E.Deck I) (embed A) (embed B) (Fin m) (Fin n)) :
    ∃ q : E.ArrowPacking A B m n, Tracks q p := by
  let u (x : A) := incl x.val
  have cu : Continuous u := incl_continuous.comp continuous_subtypeVal
  let r (i : Fin m) (x : A) := p.step i (u x)
  have lc (i) : IsLocallyConstant (r i) := (p.lc i).comp_continuous cu
  let a (i : Fin m) (x : A) := E.label (u x).1 (r i x).1.1
  let s (i : Fin m) (x : A) := (r i x).1.2 x.val.2
  have into (i x) : (r i x).1 • u x ∈ embed B := p.into i _ (incl_mem x.property)
  have out (i x) : (r i x).1 • u x = incl (E.dst (a i x),s i x) :=
    Prod.ext (Prod.ext (E.target _ _).symm (into i x).1) rfl
  refine ⟨⟨a,s,fun i x => (r i x).2,?_,?_,fun i => (lc i).comp Prod.snd,
    fun i x => E.source _ _,?_,?_⟩,fun i x => ⟨rfl,rfl,out i x⟩⟩
  · intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ((E.label_continuous (r i x).1.1).comp (continuous_fst.comp cu)).continuousAt.congr
    filter_upwards [(lc i).eventually_eq x] with y h
    simp only [Function.comp_apply,a,h]
  · intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ev : ∀ᶠ y : A in 𝓝 x, y.val.2 = x.val.2 :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt
        ((isOpen_discrete {x.val.2}).mem_nhds (mem_singleton _))
    filter_upwards [(lc i).eventually_eq x,ev] with y h e
    simp only [s,h,e]
  · intro i x
    have t := into i x
    rw [out] at t
    exact t.2
  intro i j x y row sh ar
  have q : (r i x).1 • u x = (r j y).1 • u y := by rw [out,out,sh,ar]
  obtain ⟨ij,xy⟩ := p.inj i j (u x) (u y) (incl_mem x.property) (incl_mem y.property) row q
  exact ⟨ij,Subtype.ext (incl_inj xy)⟩

lemma arrow_of_packing
    (p : Packing (E.Deck I) (embed A) (embed B) (Fin m) (Fin n)) :
    E.ArrowFits A B m n :=
  ⟨(track_down p).choose⟩

end Paper9.Cut.Etale
