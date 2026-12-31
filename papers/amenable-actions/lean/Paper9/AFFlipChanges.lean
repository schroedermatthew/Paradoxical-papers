import Paper9.AFFlipLocal
import Paper9.EmbedDimension
import Mathlib.Dynamics.Minimal

/-! The subgroup of independent finite changes is countable and
free. Its orbits agree with those of every intermediate subgroup. -/

open Set Topology Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip
open Skew

def changes : Subgroup Skew where
  carrier := {g | ∀ a b, g.mask a = g.mask b}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh a b
    rw [mask_mul,mask_mul,hg (h.shift*a) (h.shift*b),hh a b]
  inv_mem' := by
    intro g hg a b
    rw [mask_inv,mask_inv,hg (g.shift⁻¹*a) (g.shift⁻¹*b)]

def change (s t : A) (hs : Thin s) (ht : Thin t) : Skew :=
  ⟨s,fun _ => t,hs,fun _ => ht,continuous_const⟩

theorem thin_count : {a : A | Thin a}.Countable := by
  let f (F : Finset ℕ) (v : ↥F → K) (i : ℕ) := if h : i ∈ F then v ⟨i,h⟩ else 1
  apply (countable_iUnion (fun F => countable_range (f F))).mono
  intro a ha
  have s : {i | a i ≠ 1}.Finite := ha
  refine mem_iUnion.mpr ⟨s.toFinset,fun i => a i.val,?_⟩
  funext i
  unfold f
  split
  · rfl
  next h => exact (not_ne_iff.mp (fun e => h (s.mem_toFinset.mpr e))).symm

theorem changes_count : (changes : Set Skew).Countable := by
  let F := {a : A | Thin a}
  have : Countable (↥F) := thin_count.to_subtype
  let f (v : ↥F × ↥F) := change v.1.val v.2.val v.1.property v.2.property
  apply (countable_range f).mono
  intro g hg
  exact ⟨(⟨_,g.support⟩,⟨_,g.thin 1⟩),Skew.ext rfl (funext fun x => hg 1 x)⟩

def generated (g : Skew) := Subgroup.closure (insert g (changes : Set Skew))

instance (g : Skew) : Countable (generated g) := generated_countable _ (changes_count.insert g)

theorem changes_le (g : Skew) : changes ≤ generated g :=
  fun _ h => Subgroup.subset_closure (.inr h)

theorem hit (x : A) {U : Set A} (o : IsOpen U) (ne : U.Nonempty) :
    ∃ t, Thin t ∧ t*x ∈ U := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨F,u,hf,s⟩ := isOpen_pi_iff.mp o y hy
  let t (i : ℕ) := if i ∈ F then y i * (x i)⁻¹ else 1
  refine ⟨t,F.finite_toSet.subset ?_,s ?_⟩
  · intro i hi
    by_contra e
    exact hi (ite_eq_right e)
  · intro i hi
    have e : (t*x) i = y i := by simp [t,show i ∈ F from hi]
    rw [e]
    exact (hf i hi).2

theorem minimal (g : Skew) : MulAction.IsMinimal (generated g) X := by
  refine ⟨fun x => dense_iff_inter_open.mpr ?_⟩
  intro U o ne
  obtain ⟨⟨a,b⟩,h⟩ := ne
  obtain ⟨V,W,v,w,i,j,c⟩ := isOpen_prod_iff.mp o a b h
  obtain ⟨s,hs,sm⟩ := hit x.1 v ⟨_,i⟩
  obtain ⟨t,ht,tm⟩ := hit x.2 w ⟨_,j⟩
  let k : generated g := ⟨change s t hs ht,changes_le g (fun _ _ => rfl)⟩
  exact ⟨k • x,c ⟨sm,tm⟩,k,rfl⟩

theorem same_free (g : Skew) :
    ∃ H : Subgroup (generated g), Embed.Free H X ∧
      Embed.Orbit H (X := X) = Embed.Orbit (generated g) := by
  let H := changes.subgroupOf (generated g)
  refine ⟨H,?_,?_⟩
  · apply Embed.Free.of_fixed
    intro h x e
    let t := h.val.val
    change t • x = x at e
    rw [act] at e
    have a : t.shift = 1 := mul_right_cancel ((congrArg Prod.fst e).trans (one_mul x.1).symm)
    have b : t.mask x.1 = 1 := mul_right_cancel ((congrArg Prod.snd e).trans (one_mul x.2).symm)
    exact Subtype.ext (Subtype.ext (Skew.ext a (funext fun y =>
      (show t.mask y = t.mask x.1 from h.property _ _).trans b)))
  · funext x y
    apply propext
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,rfl⟩
    rintro ⟨u,rfl⟩
    let s := change u.val.shift (u.val.mask x.1) u.val.support (u.val.thin x.1)
    have m : s ∈ changes := fun _ _ => rfl
    exact ⟨⟨⟨s,changes_le g m⟩,m⟩,rfl⟩

end Paper9.AFFlip
