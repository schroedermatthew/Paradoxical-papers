import Paper3.AssemblyTypes

/-!
# Paper 3, §7.1: Embeddings into `AssembledV`, side map, terminal cells, and Cantor property
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssembly

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-! #### Embeddings into `AssembledV` -/

variable {P : Type} [TopologicalSpace P]

def embT0 : ClopenEmb (SpT0 hd hm aT0 aT1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inl _ _).comp ((ClopenEmb.inl _ _).comp (ClopenEmb.inl _ _))

def embT1 : ClopenEmb (SpT1 hd hm aT0 aT1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inl _ _).comp ((ClopenEmb.inl _ _).comp (ClopenEmb.inr _ _))

def embU0 : ClopenEmb (SpU0 hd hm aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inl _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inl _ _))

def embU1 : ClopenEmb (SpU1 hd hm aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inl _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inr _ _))

def embR1 : ClopenEmb (Theta0 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inl _ _).comp ((ClopenEmb.inl _ _).comp (ClopenEmb.inl _ _)))

def embR0 : ClopenEmb (Theta1 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inl _ _).comp ((ClopenEmb.inl _ _).comp (ClopenEmb.inr _ _)))

def embJ0 : ClopenEmb (Theta0 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inl _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inl _ _)))

def embJ1 : ClopenEmb (Theta1 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inl _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inr _ _)))

def embQ0 : ClopenEmb P (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inl _ _))

def embQ1 : ClopenEmb P (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  (ClopenEmb.inr _ _).comp ((ClopenEmb.inr _ _).comp (ClopenEmb.inr _ _))

def embOld0 : ClopenEmb (Theta0 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  ClopenEmb.sum
    ((embT0 hd hm aT0 aT1 aU0 aU1 g).comp (ClopenEmb.subtype _ (isClopen_termSetT hd hm aT0 aT1 g false)))
    ((embU0 hd hm aT0 aT1 aU0 aU1 g).comp (ClopenEmb.subtype _ (isClopen_termSetU hd hm aU0 aU1 g false)))
    (Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h)

def embOld1 : ClopenEmb (Theta1 hd hm aT0 aT1 aU0 aU1 g) (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  ClopenEmb.sum
    ((embT1 hd hm aT0 aT1 aU0 aU1 g).comp (ClopenEmb.subtype _ (isClopen_termSetT hd hm aT0 aT1 g true)))
    ((embU1 hd hm aT0 aT1 aU0 aU1 g).comp (ClopenEmb.subtype _ (isClopen_termSetU hd hm aU0 aU1 g true)))
    (Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h)

/-- Side assignment on `AssembledV` (`false` = side 0, `true` = side 1). -/
def assembledSide : AssembledV hd hm aT0 aT1 aU0 aU1 g P → Bool
  | Sum.inl (Sum.inl (Sum.inl x)) => (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.side x
  | Sum.inl (Sum.inl (Sum.inr x)) => (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.side x
  | Sum.inl (Sum.inr (Sum.inl x)) => (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.side x
  | Sum.inl (Sum.inr (Sum.inr x)) => (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.side x
  | Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => true   -- R₁
  | Sum.inr (Sum.inl (Sum.inl (Sum.inr _))) => false  -- R₀
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => false  -- J₀
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => true   -- J₁
  | Sum.inr (Sum.inr (Sum.inl _)) => false            -- Q₀
  | Sum.inr (Sum.inr (Sum.inr _)) => true             -- Q₁

theorem assembledSide_lc : IsLocallyConstant (assembledSide hd hm aT0 aT1 aU0 aU1 g (P := P)) := by
  rw [IsLocallyConstant.iff_continuous]
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · change Continuous (fun x : (SpT0 hd hm aT0 aT1 g ⊕ SpT1 hd hm aT0 aT1 g) ⊕
      (SpU0 hd hm aU0 aU1 g ⊕ SpU1 hd hm aU0 aU1 g) => assembledSide hd hm aT0 aT1 aU0 aU1 g (P := P) (Sum.inl x))
    exact continuous_sum_dom.mpr
      ⟨continuous_sum_dom.mpr
        ⟨(IsLocallyConstant.iff_continuous _).mp (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.side_lc,
         (IsLocallyConstant.iff_continuous _).mp (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.side_lc⟩,
       continuous_sum_dom.mpr
        ⟨(IsLocallyConstant.iff_continuous _).mp (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.side_lc,
         (IsLocallyConstant.iff_continuous _).mp (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.side_lc⟩⟩
  · refine continuous_sum_dom.mpr ⟨?_, continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩
    change Continuous (fun x : (Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) ⊕
      (Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) =>
      assembledSide hd hm aT0 aT1 aU0 aU1 g (P := P) (Sum.inr (Sum.inl x)))
    exact continuous_sum_dom.mpr
      ⟨continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩,
       continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩

/-- Terminal root visible star of a point in `Theta0` or `Theta1`. -/
def theta0Star (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) :
    Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox aT0 aT1 g)) ⊕
    Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox aU0 aU1 g)) :=
  match t with
  | Sum.inl x => Sum.inl ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
  | Sum.inr x => Sum.inr ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))

def theta0Color (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) : Fin (d + 1) :=
  match t with
  | Sum.inl x => termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
  | Sum.inr x => termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))

def theta0Deficit (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) : GBox g :=
  match t with
  | Sum.inl x => termDeficit ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
  | Sum.inr x => termDeficit ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))

def theta1Color (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) : Fin (d + 1) :=
  match t with
  | Sum.inl x => termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
  | Sum.inr x => termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))

def theta1Deficit (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) : GBox g :=
  match t with
  | Sum.inl x => termDeficit ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
  | Sum.inr x => termDeficit ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))

theorem theta0Color_spec (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) :
    theta0Color hd hm aT0 aT1 aU0 aU1 g t ≠ cThree d hd ∧
    match t with
    | Sum.inl x => x.1 ∉ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active
        (theta0Color hd hm aT0 aT1 aU0 aU1 g t)
    | Sum.inr x => x.1 ∉ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active
        (theta0Color hd hm aT0 aT1 aU0 aU1 g t) := by
  cases t with
  | inl x =>
    have hst := x.1.2.1.2.2.2.2 RWord.nil x.1.2.1.1
    have hsp := termColor_spec hd hst x.2
    refine ⟨hsp.2, fun hact => ?_⟩
    have hmem := (Finset.mem_filter.mp hsp.1).2
    let c₀ := termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
    have hact' : (x.1.1.1 (RWord.single c₀)).1 = true := hact
    change (((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt x.1.1.1 RWord.nil).2 c₀).isRight = false at hmem
    simp [TreeSpec.bareStarAt, RWord.neighbor_nil, hact'] at hmem
  | inr x =>
    have hst := (x.1.2.1.2.2.2.2 RWord.nil x.1.2.1.1).1
    have hsp := termColor_spec hd hst x.2
    refine ⟨hsp.2, fun hact => ?_⟩
    have hmem := (Finset.mem_filter.mp hsp.1).2
    let c₀ := termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))
    have hact' : (x.1.1.1 (RWord.single c₀)).1 = true := hact
    change (((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt x.1.1.1 RWord.nil)).2 c₀).isRight = false at hmem
    simp [BlockTreeSpec.projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, hact'] at hmem

theorem theta1Color_spec (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) :
    theta1Color hd hm aT0 aT1 aU0 aU1 g t ≠ cThree d hd ∧
    match t with
    | Sum.inl x => x.1 ∉ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active
        (theta1Color hd hm aT0 aT1 aU0 aU1 g t)
    | Sum.inr x => x.1 ∉ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active
        (theta1Color hd hm aT0 aT1 aU0 aU1 g t) := by
  cases t with
  | inl x =>
    have hst := x.1.2.1.2.2.2.2 RWord.nil x.1.2.1.1
    have hsp := termColor_spec hd hst x.2
    refine ⟨hsp.2, fun hact => ?_⟩
    have hmem := (Finset.mem_filter.mp hsp.1).2
    let c₀ := termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt x.1.1.1 RWord.nil)
    have hact' : (x.1.1.1 (RWord.single c₀)).1 = true := hact
    change (((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt x.1.1.1 RWord.nil).2 c₀).isRight = false at hmem
    simp [TreeSpec.bareStarAt, RWord.neighbor_nil, hact'] at hmem
  | inr x =>
    have hst := (x.1.2.1.2.2.2.2 RWord.nil x.1.2.1.1).1
    have hsp := termColor_spec hd hst x.2
    refine ⟨hsp.2, fun hact => ?_⟩
    have hmem := (Finset.mem_filter.mp hsp.1).2
    let c₀ := termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt x.1.1.1 RWord.nil))
    have hact' : (x.1.1.1 (RWord.single c₀)).1 = true := hact
    change (((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
      ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt x.1.1.1 RWord.nil)).2 c₀).isRight = false at hmem
    simp [BlockTreeSpec.projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, hact'] at hmem

theorem continuous_theta0Color : Continuous (theta0Color hd hm aT0 aT1 aU0 aU1 g) :=
  continuous_sum_dom.mpr
    ⟨(continuous_of_discreteTopology (f := termColor d hd)).comp
        ((continuous_rootVisStarT hd hm aT0 aT1 g false).comp continuous_subtypeVal),
     (continuous_of_discreteTopology (f := termColor d hd)).comp
        ((continuous_rootVisStarU hd hm aU0 aU1 g false).comp continuous_subtypeVal)⟩

theorem continuous_theta0Deficit : Continuous (theta0Deficit hd hm aT0 aT1 aU0 aU1 g) :=
  continuous_sum_dom.mpr
    ⟨(continuous_of_discreteTopology (f := termDeficit)).comp
        ((continuous_rootVisStarT hd hm aT0 aT1 g false).comp continuous_subtypeVal),
     (continuous_of_discreteTopology (f := termDeficit)).comp
        ((continuous_rootVisStarU hd hm aU0 aU1 g false).comp continuous_subtypeVal)⟩

theorem continuous_theta1Color : Continuous (theta1Color hd hm aT0 aT1 aU0 aU1 g) :=
  continuous_sum_dom.mpr
    ⟨(continuous_of_discreteTopology (f := termColor d hd)).comp
        ((continuous_rootVisStarT hd hm aT0 aT1 g true).comp continuous_subtypeVal),
     (continuous_of_discreteTopology (f := termColor d hd)).comp
        ((continuous_rootVisStarU hd hm aU0 aU1 g true).comp continuous_subtypeVal)⟩

theorem continuous_theta1Deficit : Continuous (theta1Deficit hd hm aT0 aT1 aU0 aU1 g) :=
  continuous_sum_dom.mpr
    ⟨(continuous_of_discreteTopology (f := termDeficit)).comp
        ((continuous_rootVisStarT hd hm aT0 aT1 g true).comp continuous_subtypeVal),
     (continuous_of_discreteTopology (f := termDeficit)).comp
        ((continuous_rootVisStarU hd hm aU0 aU1 g true).comp continuous_subtypeVal)⟩

/-- Terminal cell `Θ₀(c, z)` as a clopen subset of `Theta0`. -/
def cell0 (c : ColClass d hd) (z : GBox g) : {S : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S} :=
  ⟨{t | theta0Color hd hm aT0 aT1 aU0 aU1 g t = c.1 ∧ theta0Deficit hd hm aT0 aT1 aU0 aU1 g t = z},
   ((isClopen_discrete ({c.1} : Set (Fin (d + 1)))).preimage (continuous_theta0Color hd hm aT0 aT1 aU0 aU1 g)).inter
     ((isClopen_discrete ({z} : Set (GBox g))).preimage (continuous_theta0Deficit hd hm aT0 aT1 aU0 aU1 g))⟩

/-- Terminal cell `Θ₁(c, z)` as a clopen subset of `Theta1`. -/
def cell1 (c : ColClass d hd) (z : GBox g) : {S : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S} :=
  ⟨{t | theta1Color hd hm aT0 aT1 aU0 aU1 g t = c.1 ∧ theta1Deficit hd hm aT0 aT1 aU0 aU1 g t = z},
   ((isClopen_discrete ({c.1} : Set (Fin (d + 1)))).preimage (continuous_theta1Color hd hm aT0 aT1 aU0 aU1 g)).inter
     ((isClopen_discrete ({z} : Set (GBox g))).preimage (continuous_theta1Deficit hd hm aT0 aT1 aU0 aU1 g))⟩

/-- Color slice `Θ₀(c)` (all deficits) as a clopen subset of `Theta0`. -/
def slice0 (c : ColClass d hd) : {S : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S} :=
  ⟨{t | theta0Color hd hm aT0 aT1 aU0 aU1 g t = c.1},
   (isClopen_discrete ({c.1} : Set (Fin (d + 1)))).preimage (continuous_theta0Color hd hm aT0 aT1 aU0 aU1 g)⟩

/-- Color slice `Θ₁(c)` (all deficits) as a clopen subset of `Theta1`. -/
def slice1 (c : ColClass d hd) : {S : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S} :=
  ⟨{t | theta1Color hd hm aT0 aT1 aU0 aU1 g t = c.1},
   (isClopen_discrete ({c.1} : Set (Fin (d + 1)))).preimage (continuous_theta1Color hd hm aT0 aT1 aU0 aU1 g)⟩

theorem cell0_nonempty (c : ColClass d hd) (z : GBox g) : (cell0 hd hm aT0 aT1 aU0 aU1 g c z).1.Nonempty := by
  obtain ⟨x, hx⟩ := termCellT_nonempty hd hm aT0 aT1 g false c.2 z
  exact ⟨Sum.inl ⟨x, hx.1⟩, hx.2.1, hx.2.2⟩

theorem cell1_nonempty (c : ColClass d hd) (z : GBox g) : (cell1 hd hm aT0 aT1 aU0 aU1 g c z).1.Nonempty := by
  obtain ⟨x, hx⟩ := termCellT_nonempty hd hm aT0 aT1 g true c.2 z
  exact ⟨Sum.inl ⟨x, hx.1⟩, hx.2.1, hx.2.2⟩

theorem isCantor_theta0 : IsCantor (Theta0 hd hm aT0 aT1 aU0 aU1 g) := by
  have hT : IsCantor {x : SpT0 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g false} :=
    isCantor_of_isClopen (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.isCantor_fullTree
      (isClopen_termSetT hd hm aT0 aT1 g false)
      (let ⟨x, hx⟩ := termCellT_nonempty hd hm aT0 aT1 g false (cStar_ne_cThree hd) (visBoxZero g); ⟨x, hx.1⟩)
  have hU : IsCantor {x : SpU0 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g false} :=
    isCantor_of_isClopen (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.isCantor_fullTree
      (isClopen_termSetU hd hm aU0 aU1 g false)
      (let ⟨x, hx⟩ := termCellU_nonempty hd hm aU0 aU1 g false (cStar_ne_cThree hd) (visBoxZero g); ⟨x, hx.1⟩)
  exact isCantor_sum hT hU

theorem isCantor_theta1 : IsCantor (Theta1 hd hm aT0 aT1 aU0 aU1 g) := by
  have hT : IsCantor {x : SpT1 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g true} :=
    isCantor_of_isClopen (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.isCantor_fullTree
      (isClopen_termSetT hd hm aT0 aT1 g true)
      (let ⟨x, hx⟩ := termCellT_nonempty hd hm aT0 aT1 g true (cStar_ne_cThree hd) (visBoxZero g); ⟨x, hx.1⟩)
  have hU : IsCantor {x : SpU1 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g true} :=
    isCantor_of_isClopen (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.isCantor_fullTree
      (isClopen_termSetU hd hm aU0 aU1 g true)
      (let ⟨x, hx⟩ := termCellU_nonempty hd hm aU0 aU1 g true (cStar_ne_cThree hd) (visBoxZero g); ⟨x, hx.1⟩)
  exact isCantor_sum hT hU

theorem isCantor_assembledV (hP : IsCantor P) : IsCantor (AssembledV hd hm aT0 aT1 aU0 aU1 g P) :=
  isCantor_sum
    (isCantor_sum
      (isCantor_sum (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.isCantor_fullTree
        (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.isCantor_fullTree)
      (isCantor_sum (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.isCantor_fullTree
        (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.isCantor_fullTree))
    (isCantor_sum
      (isCantor_sum (isCantor_sum (isCantor_theta0 hd hm aT0 aT1 aU0 aU1 g) (isCantor_theta1 hd hm aT0 aT1 aU0 aU1 g))
        (isCantor_sum (isCantor_theta0 hd hm aT0 aT1 aU0 aU1 g) (isCantor_theta1 hd hm aT0 aT1 aU0 aU1 g)))
      (isCantor_sum hP hP))


end ConcreteAssembly
end Assembly
end Paper3
