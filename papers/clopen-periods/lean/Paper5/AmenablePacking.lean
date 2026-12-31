import Paper5.TwoForestsPacking
import Paper5.AmenablePaths

/-!
# Packing and comparison

A packing of three copies into two determines a graph on the sources.
Each of the three ports at a source is labelled by its motion, target
and copy bit. Two ports compete if they reach the same target with
opposite bits. A total matching lets us forget the bits.
-/

noncomputable section
namespace Paper5.Amenable

open Classical Finset TopologicalSpace Arrows

variable {Γ X I L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X]

theorem fits_of_packing [Fintype I] [Fintype L] (p : Packing Γ X I L) :
    Fits Γ X (Fintype.card I) (Fintype.card L) := by
  let T := ⋃ i, Set.range (p.step i)
  let _ : Fintype T := (Set.finite_iUnion fun i => (p.lc i).range_finite).fintype
  let A (j : I × T) := {x | p.step j.1 x = j.2.val}
  let g (j : I × T) := j.2.val.1
  let B (j : I × T) := motion (g j) '' A j
  have ha (j) : IsClopen (A j) := (p.lc _).isClopen_fiber _
  have hb (j) : IsClopen (B j) := clopen_move (ha j) _
  let r (y : X) := ∑ j, stack (B j) 1 y
  have hr : IsLocallyConstant r :=
    (locallyConstant_pi fun j => stack_lc (hb j) 1).comp fun a => ∑ j, a j
  have bound (y : X) : r y ≤ Fintype.card L := by
    let J := univ.filter (fun j => y ∈ B j)
    have e : r y = Fintype.card J := by rw [Fintype.card_coe]; simp [r,J,stack,sum_boole]
    rw [e]
    refine Fintype.card_le_of_injective (fun j : J => j.val.2.val.2) ?_
    intro i j eq
    have hi : y ∈ B i.val := (mem_filter.mp i.property).2
    have hj : y ∈ B j.val := (mem_filter.mp j.property).2
    obtain ⟨x,hx,hx'⟩ := hi
    obtain ⟨z,hz,hz'⟩ := hj
    change p.step i.val.1 x = i.val.2.val at hx
    change p.step j.val.1 z = j.val.2.val at hz
    have hh := p.inj i.val.1 j.val.1 x z (by rw [hx,hz]; exact eq)
      (by rw [hx,hz]; exact hx'.trans hz'.symm)
    apply Subtype.ext
    refine Prod.ext hh.1 (Subtype.ext ?_)
    rw [← hx,← hz,hh.1,hh.2]
  have h : Moves Γ (height X (Fintype.card I)) r := by
    refine ⟨I × T,inferInstance,A,g,ha,fun x => ?_,fun _ => rfl⟩
    rw [Fintype.sum_prod_type]
    have one (i : I) : ∑ t, stack (A (i,t)) 1 x = 1 := by
      refine Eq.trans (count_split (fun t => A (i,t)) x Set.univ (fun _ _ => trivial) ?_)
        (by simp [stack])
      intro _
      have hx : p.step i x ∈ T := Set.mem_iUnion.mpr ⟨i,Set.mem_range_self x⟩
      exact ⟨⟨_,hx⟩,rfl,fun t ht => Subtype.ext (Eq.symm ht)⟩
    simp [one,height]
  let d := fun y => Fintype.card L - r y
  have hd : IsLocallyConstant d := hr.comp (fun t => Fintype.card L - t)
  refine ⟨d,hd,?_⟩
  have e : r + d = height X (Fintype.card L) := by
    ext y
    exact Nat.add_sub_of_le (bound y)
  exact e ▸ h.add (Moves.refl Γ hd)

abbrev Triple (Γ X I L : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] :=
  Packing Γ X (I × Port) (L × Bool)

omit [CompactSpace X] in
theorem triple_of_fits {a b : ℕ} (h : Fits Γ X (3*a) (2*b)) :
    Nonempty (Triple Γ X (Fin a) (Fin b)) := by
  have ec : Fintype.card (Fin a × Port) = 3*a := by simp [Port,Nat.mul_comm]
  rw [← ec] at h
  obtain ⟨p⟩ := packing_of_fits h
  let e : Fin (2*b) ≃ Fin b × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  exact ⟨fun i x => ((p.step i x).1,e (p.step i x).2),
    fun i => (p.lc i).comp fun t => (t.1,e t.2),
    fun i j x y he eq => p.inj i j x y (e.injective he) eq⟩

namespace Triple

variable [Fintype I] [TopologicalSpace I] [DiscreteTopology I] (p : Triple Γ X I L)

def label (v : I × X) (i : Port) := p.step (v.1,i) v.2

omit [ContinuousConstSMul Γ X] [CompactSpace X] [Fintype I] in
theorem locally (i) : IsLocallyConstant (fun v => label p v i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have a : IsLocallyConstant (Prod.fst : I × X → I) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_fst
  filter_upwards [a.eventually_eq v, ((p.lc (v.1,i)).comp_continuous continuous_snd).eventually_eq v]
    with w hw ht
  change w.1 = v.1 at hw
  unfold label
  rw [hw]
  exact ht

def link (v : I × X) (i : Port) (w : I × X) (j : Port) :=
  (label p v i).2.1 = (label p w j).2.1 ∧
  (label p v i).2.2 ≠ (label p w j).2.2 ∧
  (label p v i).1 • v.2 = (label p w j).1 • w.2

omit [ContinuousConstSMul Γ X] [CompactSpace X] [Fintype I] [TopologicalSpace I] [DiscreteTopology I] in
theorem uniq {v i w j z k} (e : link p v i w j) (d : link p v i z k) :
    w = z ∧ j = k := by
  have hc : (label p w j).2.2 = (label p z k).2.2 := by
    have h₁ := e.2.1
    have h₂ := d.2.1
    revert h₁ h₂
    cases (label p v i).2.2 <;> cases (label p w j).2.2 <;> cases (label p z k).2.2 <;> decide
  have h := p.inj (w.1,j) (z.1,k) w.2 z.2 (Prod.ext (e.1.symm.trans d.1) hc)
    (e.2.2.symm.trans d.2.2)
  exact ⟨Prod.ext (congrArg (Prod.fst : I × Port → I) h.1) h.2,congrArg (Prod.snd : I × Port → Port) h.1⟩


def supported : Finset Γ :=
  univ.biUnion fun i => ((locally p i).comp Prod.fst).range_finite.toFinset

def steps : Finset Γ := (supported p).biUnion fun t => (supported p).image fun s => t⁻¹ * s

def jump (v : I × X) (i : Port) (w : I × X) (j : Port) :=
  (label p w j).1⁻¹ * (label p v i).1

omit [ContinuousConstSMul Γ X] in
theorem mem_steps (v i w j) : jump p v i w j ∈ steps p := by
  have mem (u k) : (label p u k).1 ∈ supported p := by
    refine mem_biUnion.mpr ⟨k,mem_univ _,?_⟩
    simp only [Set.Finite.mem_toFinset]
    exact ⟨u,rfl⟩
  exact mem_biUnion.mpr ⟨_,mem w j,mem_image.mpr ⟨_,mem v i,rfl⟩⟩

omit [ContinuousConstSMul Γ X] [CompactSpace X] [Fintype I] [TopologicalSpace I] [DiscreteTopology I] in
theorem reaches {v i w j} (h : link p v i w j) : jump p v i w j • v.2 = w.2 := by
  rw [jump,mul_smul,h.2.2,inv_smul_smul]

def paired (l r : Γ × L × Bool) (g : Γ) : Prop :=
  l.2.1 = r.2.1 ∧ l.2.2 ≠ r.2.2 ∧ r.1⁻¹ * l.1 = g

omit [ContinuousConstSMul Γ X] [CompactSpace X] [Fintype I] [TopologicalSpace I] [DiscreteTopology I] in
theorem linked {v i w j g} (e : paired (label p v i) (label p w j) g) (h : g • v.2 = w.2) :
    link p v i w j := by
  refine ⟨e.1,e.2.1,?_⟩
  rw [← h,← e.2.2,mul_smul,smul_inv_smul]

theorem test (i) (f : I × X → Port → Prop) (h : ∀ j, IsLocallyConstant (fun v => f v j)) :
    IsLocallyConstant (fun v => ∃ w j, link p v i w j ∧ f w j) := by
  let next := fun (g : steps p) (a : I) (v : I × X) => (a,g.val • v.2)
  have cn (g a) : Continuous (next g a) := continuous_const.prodMk
    ((continuous_const_smul _).comp continuous_snd)
  let B := fun (v : I × X) (g : steps p) (a : I) (j : Port) =>
    paired (label p v i) (label p (next g a v) j) g.val ∧ f (next g a v) j
  have eq : (fun v => ∃ w j, link p v i w j ∧ f w j) =
      (fun v => ∃ g a j, B v g a j) := by
    ext v
    constructor
    · rintro ⟨w,j,e,hf⟩
      let g : steps p := ⟨_,mem_steps p v i w j⟩
      have he : next g w.1 v = w := Prod.ext rfl (reaches p e)
      refine ⟨g,w.1,j,?_⟩
      unfold B
      rw [he]
      exact ⟨⟨e.1,e.2.1,rfl⟩,hf⟩
    · rintro ⟨g,a,j,e,hf⟩
      exact ⟨_,j,linked p e rfl,hf⟩
  rw [eq]
  refine lcExists _ fun g => lcExists _ fun a => lcExists _ fun j => ?_
  exact ((locally p i).comp₂ ((locally p j).comp_continuous (cn g a)) fun l r =>
      paired l r g.val).comp₂ ((h j).comp_continuous (cn g a)) And

def graph : Graph (I × X) where
  link := link p
  symm := fun h => ⟨h.1.symm,Ne.symm h.2.1,h.2.2.symm⟩
  unique := uniq p
  side := fun v i => (label p v i).2.2
  different := fun h => h.2.1
  color := fun i => (locally p i).comp (fun l => l.2.2)
  test := test p

theorem pack (u : I × X → Port) (hu : IsLocallyConstant u)
    (safe : ∀ v w, ¬(graph p).link v (u v) w (u w)) :
    Nonempty (Packing Γ X I L) := by
  let m (a : I) (x : X) := label p (a,x) (u (a,x))
  have hm (a) : IsLocallyConstant (m a) :=
    (hu.comp₂ (locallyConstant_pi (locally p)) fun i f => f i).comp_continuous
      (continuous_const.prodMk continuous_id)
  refine ⟨fun a x => ((m a x).1,(m a x).2.1),fun a => (hm a).comp (fun l => (l.1,l.2.1)),?_⟩
  intro a b x y he hs
  have ee : (m a x).2.2 = (m b y).2.2 := by_contra fun h =>
    safe (a,x) (b,y) ⟨he,h,hs⟩
  have hh := p.inj (a,u (a,x)) (b,u (b,y)) x y (Prod.ext he ee) hs
  exact ⟨congrArg (Prod.fst : I × Port → I) hh.1,hh.2⟩

end Triple
end Paper5.Amenable
