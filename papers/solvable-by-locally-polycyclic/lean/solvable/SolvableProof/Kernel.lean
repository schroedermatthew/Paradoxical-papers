import SolvableProof.Sections

/-! # Kernels

What the proof uses of the kernel `A` of a quotient map, as a class. Abelian groups have these
properties. This file is an addition to the original proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise
open PaletteWord PaletteBox PaletteScale Packing
universe u
variable {G : Type u} [Group G]

/-- A palette of `p` colors for the moves in `T`. If a move preserves the color, then a correction
in a fixed finite subset of `A` explains the move on any prescribed window. -/
def Colors (A : Subgroup G) (T : Finset G) (p : ℕ) : Prop :=
  ∃ E : Finset G, (∀ e ∈ E, e ∈ A) ∧
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (W : Finset G),
    ∃ q : X → Fin p, Reads G f q ∧
      ∀ x : X, ∀ g ∈ T, q x = q (g • x) → ∃ e ∈ E, ∀ a ∈ W, f (a • g • x) = f (a • e • x)

theorem Colors.sub {A : Subgroup G} {T T' : Finset G} {p : ℕ} (h : Colors A T p)
    (s : T' ⊆ T) : Colors A T' p := by
  obtain ⟨E,hE,h⟩ := h
  refine ⟨E,hE,?_⟩
  intro X _ Y _ f W
  obtain ⟨q,hq,k⟩ := h X Y f W
  exact ⟨q,hq,fun x g hg => k x g (s hg)⟩

/-- For the subgroup `D` of the kernel `A` a number `k` of auxiliary families suffices, whatever
the finite sets `F` and `S` of moves are. -/
def Suffices (A D : Subgroup G) (k : ℕ) : Prop :=
  ∀ F S : Finset G, (∀ g ∈ F, g ∈ D) →
    ∃ L₀ L₁ : Finset G, (∀ g ∈ L₀, g ∈ D) ∧ (∀ g ∈ L₁, g ∈ A) ∧
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
        Nonempty (Grid.Rule f F S L₀ L₁ k)

/-- The two properties of the kernel `A`: representatives for its finitely generated subgroups, with
a number of auxiliary families that is known before the moves, and palettes whose size is known
before the moves. -/
class Kernel (A : Subgroup G) : Prop where
  grid : ∀ D : Subgroup G, D ≤ A → D.FG → ∃ k, Suffices A D k
  palette : ∀ (L : ProperIntegerLength G) (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) → ∀ b c : ℕ,
    ∃ p r, c*(localRadius b p+1) ≤ r ∧
      ∀ M : Finset G, (∀ a ∈ M, a ∈ band A L r) → Colors A (M*S*M) p

/-- The least number of auxiliary families for `D`. -/
def Kernel.size (A D : Subgroup G) : ℕ := sInf {k | Suffices A D k}

theorem Kernel.rule {A : Subgroup G} [Kernel A] (D : Subgroup G) (h : D ≤ A) (fg : D.FG) :
    Suffices A D (Kernel.size A D) := by
  obtain ⟨k,hk⟩ := Kernel.grid D h fg
  exact Nat.sInf_mem (s := {k | Suffices A D k}) ⟨k,hk⟩

theorem Kernel.size_le {A D : Subgroup G} {k : ℕ} (h : Suffices A D k) : Kernel.size A D ≤ k :=
  Nat.sInf_le h

instance Kernel.of_comm [Countable G] (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    Kernel A where
  grid _ hDA hD := ⟨_,fun F S hF => Grid.grid hDA hD F S hF⟩
  palette := by
    intro L S hS b c
    let step := 1+2*S.sup L.len
    obtain ⟨K,_,hK⟩ := generators_card A L
    let f (R : ℕ) := c*(R+1)
    let M (R : ℕ) := PaletteScale.palette K step S.card (f R)
    let a := slope K step S.card
    have hM (R : ℕ) : M R ≤ tripleExp ((a*(c+1))*(R+1)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [mul_assoc]
      change a * (c*(R+1)+1) ≤ a * _
      apply Nat.mul_le_mul_left
      rw [add_mul c 1,one_mul]
      omega
    obtain ⟨R,hR⟩ := exists_radius_for_triple_exp b (a*(c+1)) 0 M hM
    rw [zero_add] at hR
    refine ⟨M R,f R,Nat.mul_le_mul_left c (Nat.add_le_add_right hR 1),?_⟩
    intro V hV
    have aux (a : V) : ∃ k, a.val ∈ ambient A L (f R) k := by
      obtain ⟨k,hw⟩ := hV a.val a.property
      exact ⟨k,word_into_ambient _ _ hw⟩
    obtain ⟨m,h⟩ := Sys.Home.finite_bound (p := fun a : V => fun k =>
      a.val ∈ ambient A L (f R) k) aux (fun _ _ _ h le => ambient_mono _ _ le h)
    have col : HasColor.{u,u,0} A L S (f R) m (M R) := by
      apply hasColor_bounded _ _ _ hS K step _ _ hK
      · unfold step
        omega
      · intro s hs
        have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
        change 2 * L.len s ≤ 1 + 2 * S.sup L.len
        exact h.trans (Nat.le_add_left _ _)
    refine Colors.sub (T := moves A L S (f R) m) col ?_
    intro g hg
    obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨y,hy,s,hs,rfl⟩ := Finset.mem_mul.mp ht
    exact (moves_mem _ _ _).mpr ⟨z,y,s,h ⟨z,hz⟩,h ⟨y,hy⟩,hs,rfl⟩

end SolvableHyperfinite.Charts
