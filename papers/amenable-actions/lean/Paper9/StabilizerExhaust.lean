import Paper9.StabilizerProduct
import Paper9.PrimaryDefs
import Mathlib.GroupTheory.Finiteness

/-! The subgroup exhaustion in Lemma 25. The only fixed-point
obstruction in the first factor is torsion. When the second factor
is trivial the first coordinate must actually be the identity. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed

def Ready (B L : Type) [Group B] : Prop :=
  ∀ K : Subgroup B, IsMulFG K →
    ∃ N : Subgroup K, ∃ _ : N.Normal, Finite N ∧
      (Subsingleton L ∨ ∀ g, IsOfFinOrder g → g ∈ N) ∧ FreeDimension (K ⧸ N)

variable {B L Y : Type} [Group B] [Group L]

def chain (G : Type) [Group G] [Countable G] (n : ℕ) : Subgroup G :=
  Subgroup.closure (↑(seg (S := G) n) : Set G)

theorem chain_mono (G : Type) [Group G] [Countable G] : Monotone (chain G) :=
  fun _ _ e => Subgroup.closure_mono fun _ h => mem_seg.mpr (lt_of_lt_of_le (mem_seg.mp h) e)

theorem chain_mem (G : Type) [Group G] [Countable G] (x : G) (n : ℕ) (h : idx x < n) :
    x ∈ chain G n := Subgroup.subset_closure (mem_seg.mpr h)

theorem chain_fg (G : Type) [Group G] [Countable G] (n : ℕ) :
    IsMulFG (chain G n) := Subgroup.isMulFG_iff.mpr ⟨seg n,rfl⟩

variable [MulAction (B × L) Y]

theorem first_fixed (h : FreeFirst B L Y) {g : B × L} {x : Y}
    (e : g • x = x) (k : ℕ) (hk : g.2 ^ k = 1) : g.1 ^ k = 1 := by
  have a : (g.1 ^ k,g.2 ^ k) • x = x := by
    clear hk
    induction k with
    | zero => rw [pow_zero,pow_zero]; exact one_smul (B × L) x
    | succ k ih =>
      rw [pow_succ,pow_succ,show (g.1^k*g.1,g.2^k*g.2) = (g.1^k,g.2^k)*g from rfl,
        mul_smul,e,ih]
  rw [hk] at a
  exact h _ x a

variable [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
  [SecondCountableTopology Y] [ContinuousConstSMul (B × L) Y]

theorem Ready.stage (ready : Ready B L) (lf : LocallyFiniteGroup L) (free : FreeFirst B L Y)
    (K : Subgroup B) (fg : IsMulFG K) (T : Subgroup L) [Finite T] :
    ∃ b, DimRows (B × L) Y (K.prod T) b := by
  obtain ⟨N,nor,fin,tors,dim⟩ := ready K fg
  let ρ := (QuotientGroup.mk' N).comp
    ((MonoidHom.fst K T).comp (K.prodEquiv T).toMonoidHom)
  have rho (g : K.prod T) : ρ g = (QuotientGroup.mk' N) ⟨g.val.1,g.property.1⟩ := rfl
  have sur : Function.Surjective ρ := by
    intro a
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective N a
    exact ⟨⟨(k.val,1),k.property,T.one_mem⟩,rfl⟩
  have ker (g : K.prod T) : ρ g = 1 ↔ (⟨g.val.1,g.property.1⟩ : K) ∈ N :=
    QuotientGroup.eq_one_iff _
  have : Finite ρ.ker := by
    let f : ρ.ker → N × T := fun g =>
      (⟨_,(ker _).mp g.property⟩,⟨_,g.val.property.2⟩)
    exact Finite.of_injective f fun a b e => Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun z => z.1.val.val) e) (congrArg (fun z => z.2.val) e)))
  refine dim_finite_quotient (K.prod T) ρ sur ?_ dim
  intro g y e
  apply (ker _).mpr
  rcases tors with subs|tors
  · have h := first_fixed free e 1 (Subsingleton.elim ..)
    rw [pow_one] at h
    exact (show (⟨g.val.1,g.property.1⟩ : K) = 1 from Subtype.ext h) ▸ N.one_mem
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (lf.torsion g.val.2)
  exact tors _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext (first_fixed free e k he)⟩)

theorem Ready.propertyQ [Countable B] [Countable L] (h : Ready B L) (lf : LocallyFiniteGroup L)
    (free : FreeFirst B L Y) : PropertyQ (B × L) Y := by
  let D (n : ℕ) := (chain B n).prod (chain L n)
  refine proposition23_rows D (fun _ _ e => Subgroup.prod_mono (chain_mono _ e) (chain_mono _ e))
    (fun g => ⟨idx g.1 + idx g.2 + 1,chain_mem _ _ _ (by omega),chain_mem _ _ _ (by omega)⟩) ?_
  intro n
  have : Finite (chain L n) := (lf (seg n)).to_subtype
  exact h.stage lf free _ (chain_fg B n) (chain L n)

theorem works [Countable B] [Countable L] (lf : LocallyFiniteGroup L)
    (U : Subgroup B) [U.FiniteIndex] (ready : Ready U L) : Works B L :=
  ⟨U,inferInstance,fun _ _ _ _ _ _ _ h => ready.propertyQ lf h⟩

end Paper9.Embed
