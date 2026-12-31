import Paper7.StoneClaims

/-! # A clopen graph of conflicts between three choices at each vertex

A linked port has exactly one partner. Unlinked ports represent a vacant
second copy of the target. The bits distinguish the two copies.
-/
open Function Set
namespace Paper7.Stone

structure Ports (V : Type) [TopologicalSpace V] where
  dst : V → Fin 3 → V
  rev : V → Fin 3 → Fin 3
  link : V → Fin 3 → Bool
  bit : V → Fin 3 → Bool
  cdst : ∀ i, Continuous (fun x => dst x i)
  crev : ∀ i, IsLocallyConstant (fun x => rev x i)
  clink : ∀ i, IsLocallyConstant (fun x => link x i)
  cbit : ∀ i, IsLocallyConstant (fun x => bit x i)
  back : ∀ x i, link x i = true → dst (dst x i) (rev x i) = x
  flip : ∀ x i, link x i = true → rev (dst x i) (rev x i) = i
  linked : ∀ x i, link x i = true → link (dst x i) (rev x i) = true
  diff : ∀ x i, link x i = true → bit (dst x i) (rev x i) ≠ bit x i

namespace Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)

def Core (x : V) : Prop :=
  ∃ S : Finset V, x ∈ S ∧ ∀ y ∈ S, ∃ i j : Fin 3, i ≠ j ∧
    P.link y i = true ∧ P.dst y i ∈ S ∧ P.link y j = true ∧ P.dst y j ∈ S

def Valid (s : V → Option (Fin 3)) : Prop :=
  ∀ x i, s x = some i → P.link x i = true → s (P.dst x i) ≠ some (P.rev x i)

structure Labels (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  pt : V → X
  cpt : Continuous pt
  bound : ℕ
  idx : V → Fin bound
  inj : ∀ x y, pt x = pt y → idx x = idx y → x = y
  step : V → Fin 3 → G
  cstep : ∀ i, IsLocallyConstant (fun x => step x i)
  move : ∀ x i, P.link x i = true → pt (P.dst x i) = step x i • pt x
  inverse : ∀ x i, P.link x i = true → step (P.dst x i) (P.rev x i) = (step x i)⁻¹

end Ports
end Paper7.Stone
