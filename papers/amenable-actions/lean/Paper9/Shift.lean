import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper9.ShiftLocal
import Paper9.ShiftConfigs

/-! Section 5.2, Lemma 10. On the compact fixed point space inside the
field, Baire category supplies a point with exact stabilizer H and moves
outside every finite collection of left H-cosets. -/

open Set Filter Topology
noncomputable section
namespace Paper9

variable {G : Type} [Group G] {R : (G → Bool) → (G → Bool) → Prop}

namespace Shift

variable {H : Subgroup G}

def space (R : (G → Bool) → (G → Bool) → Prop) (H : Subgroup G) : Set (G → Bool) :=
  {x | R x x ∧ Fixed H x}

lemma field_clopen (hR : FiniteClopen binaryShift R) : IsClopen {x | R x x} := by
  simpa only [binaryShift_one] using hR.clopen 1

lemma compact_space (hR : FiniteClopen binaryShift R) (H : Subgroup G) :
    IsCompact (space R H) :=
  ((field_clopen hR).isClosed.inter (closed_fixed H)).isCompact

/-- The cylinder also ensures membership in the field, even when R is
a partial equivalence relation. -/
lemma local_cylinder (hR : FiniteClopen binaryShift R) {U : Set (space R H)}
    (hU : IsOpen U) {x : space R H} (hx : x ∈ U) :
    ∃ A : Finset G, ∀ y : G → Bool, Fixed H y → (∀ a ∈ A, y a = x.val a) →
      ∃ hy : y ∈ space R H, (⟨y,hy⟩ : space R H) ∈ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨A,hA⟩ := cylinder (hV.inter (field_clopen hR).isOpen)
    (x := x.val) ⟨hx,x.property.1⟩
  exact ⟨A,fun y hy he => ⟨⟨(hA y he).2,hy⟩,(hA y he).1⟩⟩

def moves (R : (G → Bool) → (G → Bool) → Prop) (H : Subgroup G) (g : G) :
    Set (space R H) := {x | g ∉ H → binaryShift g x.val ≠ x.val}

theorem moves_open (R : (G → Bool) → (G → Bool) → Prop) (H : Subgroup G) (g : G) :
    IsOpen (moves R H g) := by
  by_cases hg : g ∈ H
  · simp [moves,hg]
  · simp only [moves,hg,not_false_eq_true,true_implies]
    exact isOpen_ne_fun ((continuous_binaryShift g).comp
        (continuous_subtypeVal (p := fun x => x ∈ space R H))) continuous_subtypeVal

theorem moves_dense (hR : FiniteClopen binaryShift R) (lf : LocallyFiniteGroup G)
    (h : Avoid H) (g : G) : Dense (moves R H g) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  by_cases hg : g ∈ H
  · exact ⟨x,hx,fun e => False.elim (e hg)⟩
  obtain ⟨A,hA⟩ := local_cylinder hR hU hx
  obtain ⟨y,hy,he,hn⟩ := separate lf h x.property.2 hg A
  obtain ⟨hm,hu⟩ := hA y hy he
  exact ⟨⟨y,hm⟩,hu,fun _ => hn⟩

def escapes (R : (G → Bool) → (G → Bool) → Prop) (H : Subgroup G) (B : Finset G) :
    Set (space R H) :=
  {x | ∃ g, (∀ b ∈ B, b⁻¹*g ∉ H) ∧ R x.val (binaryShift g x.val)}

theorem escapes_open (hR : FiniteClopen binaryShift R) (H : Subgroup G) (B : Finset G) :
    IsOpen (escapes R H B) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨g,hg,he⟩
  have h : IsOpen {y : space R H | R y.val (binaryShift g y.val)} :=
    (hR.clopen g).isOpen.preimage continuous_subtypeVal
  exact mem_of_superset (h.mem_nhds he) fun y hy => ⟨g,hg,hy⟩

theorem escapes_dense (hR : FiniteClopen binaryShift R) (h : Avoid H) (B : Finset G) :
    Dense (escapes R H B) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  obtain ⟨A,hA⟩ := local_cylinder hR hU hx
  obtain ⟨y,hy,he,g,hg,hfix⟩ := enlarge h x.property.2 A B
  obtain ⟨hm,hu⟩ := hA y hy he
  exact ⟨⟨y,hm⟩,hu,g,hg,show R y (binaryShift g y) by rw [hfix]; exact hm.1⟩

/-- Intersect the two countable families of dense open sets. -/
theorem generic_point [Countable G] (hR : FiniteClopen binaryShift R)
    (hr : R (ones G) (ones G)) (lf : LocallyFiniteGroup G) (h : Avoid H) :
    ∃ x : space R H, (∀ g : G, binaryShift g x.val = x.val → g ∈ H) ∧
      ∀ B : Finset G, x ∈ escapes R H B := by
  let : CompactSpace (space R H) := isCompact_iff_compactSpace.mp (compact_space hR H)
  let : Nonempty (space R H) := ⟨⟨ones G,hr,fun _ _ _ => rfl⟩⟩
  let U (p : G × Finset G) := moves R H p.1 ∩ escapes R H p.2
  have ho (p) : IsOpen (U p) := (moves_open R H _).inter (escapes_open hR H _)
  have hd (p) : Dense (U p) :=
    (moves_dense hR lf h _).inter_of_isOpen_left (escapes_dense hR h _) (moves_open R H _)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨x,fun g e => ?_,fun B => (mem_iInter.mp hx (1,B)).2⟩
  by_contra hg
  exact (mem_iInter.mp hx (g,∅)).1 hg e

theorem condition [Countable G] (hR : FiniteClopen binaryShift R)
    (hr : R (ones G) (ones G)) (lf : LocallyFiniteGroup G) : ConditionI G := by
  apply condition_of_no_avoid
  intro H h
  obtain ⟨x,stab,esc⟩ := generic_point hR hr lf h
  let C := {y | R x.val y}
  let : Fintype C := (hR.finite x.val).fintype
  choose w hw using fun y : C => hR.orbit y.property
  have fin := Set.finite_range w
  obtain ⟨g,hg,hmove⟩ := esc fin.toFinset
  let y : C := ⟨binaryShift g x.val,hmove⟩
  apply hg (w y) (fin.mem_toFinset.mpr ⟨y,rfl⟩)
  apply stab
  have eq : binaryShift (w y) x.val = binaryShift g x.val := hw y
  rw [binaryShift_mul,← eq,← binaryShift_mul,inv_mul_cancel,binaryShift_one]

end Shift

/-- Lemma 10. One finite-class partial G-clopen equivalence relation
whose field contains the all-one configuration suffices. -/
theorem lemma10 [Countable G] (R : (G → Bool) → (G → Bool) → Prop)
    (hR : FiniteClopen binaryShift R) (hr : R (ones G) (ones G)) :
    LocallyFiniteGroup G ∧ ConditionI G := by
  have lf := Shift.locally_finite hR hr
  exact ⟨lf,Shift.condition hR hr lf⟩

end Paper9
