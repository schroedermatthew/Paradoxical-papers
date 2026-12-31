import Paper9.DimDefs
import Paper9.DimRepresentatives

/-! §8. Finite packing for a normal abelian layer. Color a point
by its right translate and coarsened coordinates in a chosen lift.
Equal colors make the right translates cancel. -/
open Set
open scoped Classical Pointwise
namespace Paper9.Dim
variable {H : Type} [Group H] {N M : Subgroup H} [N.Normal]

theorem boxes [M.Normal] (_le : N ≤ M) (fg : IsMulFG M)
    (comm : ∀ g ∈ M, ∀ h ∈ M, ((g*h : H) : H ⧸ N) = ((h*g : H) : H ⧸ N))
    (C : Finset H) : ∃ k : ℕ, ∀ S : Finset H, (∀ s ∈ S, s ∈ M) →
      ∃ B : Finset H, 1 ∈ B ∧ (∀ b ∈ B, b ∈ M) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
        Packed N B (B⁻¹ * C * S * B) k := by
  obtain ⟨I,fi,⟨d⟩⟩ := grid fg comm
  obtain ⟨k,hk⟩ := d.footprint C
  let P := {x : I → ℤ | Cube k x}
  let : Fintype P := (Cube.finite k).fintype
  let J := Option (C × P)
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,?_⟩
  intro S hs
  obtain ⟨r,B,pos,one,b,inv,cover,h⟩ := hk S hs
  let D := B⁻¹ * C * S * B
  choose c hc x px eq using fun u : D => h u u.property
  let pair (u : D) : C × P :=
    (⟨c u,hc u⟩,⟨fun i => x u i / r,bins pos (px u)⟩)
  let col (u : H) : Fin (Fintype.card J) :=
    e (if a : u ∈ D then some (pair ⟨u,a⟩) else none)
  refine ⟨B,one,b,inv,col,?_⟩
  intro u hu v hv same
  let t : D := ⟨u,hu⟩
  let w : D := ⟨v,hv⟩
  have z : pair t = pair w := by
    have q := e.injective same
    simp only [dite_eq_left (show u ∈ D from hu),dite_eq_left (show v ∈ D from hv)] at q
    exact Option.some.inj q
  have cc : c t = c w := congrArg (fun p : C × P => p.1.val) z
  have xx := bin_width (x := x t) (y := x w) pos (congrArg (fun p : C × P => p.2.val) z)
  obtain ⟨g,hg,eg⟩ := cover _ xx
  refine ⟨g,hg,?_⟩
  let π := QuotientGroup.mk' N
  have eu : π u = _ := eq t
  have ev : π v = _ := eq w
  change π (u*v⁻¹) = _
  rw [map_mul,map_inv,eu,ev,cc,eg,d.add,d.neg,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel_right]

end Paper9.Dim
