import FiniteDeadlines.Net
import Mathlib.Topology.Baire.CompleteMetrizable

/-! §3.1. The free part of the binary shift and its finite cylinders. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines.Binary
variable {G : Type*} [Group G]

def shift (g : G) (x : G → Bool) (a : G) := x (g⁻¹*a)

theorem mul (g h : G) (x : G → Bool) : shift (g*h) x = shift g (shift h x) := by
  ext
  simp [shift,mul_assoc]

theorem cont (g : G) : Continuous (shift g) := continuous_pi fun _ => continuous_apply _

def part (G : Type*) [Group G] := {x : G → Bool | Function.Injective fun g => shift g x}

instance : MulAction G (part G) where
  smul g x := ⟨shift g x.val,by
    intro u v h
    apply mul_right_cancel (b := g)
    apply x.prop
    simpa only [mul] using h⟩
  one_smul x := Subtype.ext (by change shift 1 x.val = _; ext; simp [shift])
  mul_smul g h x := Subtype.ext (mul g h _)

instance : ContinuousConstSMul G (part G) :=
  ⟨fun g => ((cont g).comp continuous_subtypeVal).subtype_mk _⟩

theorem free : Free G (part G) :=
  fun x _ _ e => x.prop (congrArg Subtype.val e)

omit [Group G] in
theorem cylinder {U : Set (G → Bool)} (op : IsOpen U) {x} (hx : x ∈ U) :
    ∃ D : Finset G, ∀ y : G → Bool, (∀ i ∈ D, y i = x i) → y ∈ U := by
  obtain ⟨D,u,h,sub⟩ := isOpen_pi_iff.mp op x hx
  exact ⟨D,fun y eq => sub fun i hi => (eq i hi).symm ▸ (h i hi).2⟩

theorem sub_cylinder {U : Set (part G)} (op : IsOpen U) {x} (hx : x ∈ U) :
    ∃ D : Finset G, ∀ y : part G, (∀ i ∈ D, y.val i = x.val i) → y ∈ U := by
  obtain ⟨S,o,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨D,h⟩ := cylinder o (show x.val ∈ S from hx)
  exact ⟨D,fun y => h y.val⟩

def diff (u v : G) := {x : G → Bool | shift u x ≠ shift v x}

theorem open_diff (u v : G) : IsOpen (diff u v) := (isClosed_eq (cont u) (cont v)).isOpen_compl

theorem dense_diff [Infinite G] (u v : G) (ne : u ≠ v) : Dense (diff u v) := by
  rw [dense_iff_inter_open]
  rintro U o ⟨x,hx⟩
  obtain ⟨D,hD⟩ := cylinder o hx
  obtain ⟨a,out⟩ := ((D.finite_toSet.image (u * ·)).union
    (D.finite_toSet.image (v * ·))).exists_notMem
  let y (i : G) := if i = u⁻¹*a then true else if i = v⁻¹*a then false else x i
  have neq : v⁻¹*a ≠ u⁻¹*a := fun h => ne (inv_injective (mul_right_cancel h)).symm
  refine ⟨y,hD y (fun i hi => ?_),fun e => ?_⟩
  · have h : i ≠ u⁻¹*a := fun e => out (.inl ⟨i,hi,by simp [e]⟩)
    have k : i ≠ v⁻¹*a := fun e => out (.inr ⟨i,hi,by simp [e]⟩)
    simp [y,h,k]
  have bad := congrFun e a
  simp [shift,y,neq] at bad

theorem part_eq (G : Type*) [Group G] :
    part G = ⋂ i : {p : G × G // p.1 ≠ p.2}, diff i.val.1 i.val.2 := by
  ext x
  rw [mem_iInter]
  exact ⟨fun h i e => i.prop (h e),fun h _ _ e => Classical.byContradiction fun ne => h ⟨(_, _),ne⟩ e⟩

variable [Countable G]
theorem gdelta : IsGδ (part G) := by
  rw [part_eq]
  exact IsGδ.iInter_of_isOpen fun _ => open_diff _ _

instance : PolishSpace (part G) := by
  have : PolishSpace (G → Bool) := by
    constructor
  exact gdelta.polishSpace

theorem dense_part [Infinite G] : Dense (part G) := by
  rw [part_eq]
  exact dense_iInter_of_isOpen (fun _ => open_diff _ _) fun i => dense_diff _ _ i.prop

/-- Any prescription on finitely many coordinates occurs in the free part. -/
theorem prescribe [Infinite G] (D : Finset G) (f : G → Bool) :
    ∃ x : part G, ∀ a ∈ D, x.val a = f a := by
  let U := (D : Set G).pi (fun i => {f i})
  have o : IsOpen U := isOpen_set_pi D.finite_toSet (fun _ _ => isOpen_discrete _)
  obtain ⟨x,hx,e⟩ := dense_part.exists_mem_open o ⟨f,fun _ _ => rfl⟩
  exact ⟨⟨x,hx⟩,e⟩

instance [Infinite G] : Nonempty (part G) := dense_part.nonempty.to_subtype
end FiniteDeadlines.Binary
