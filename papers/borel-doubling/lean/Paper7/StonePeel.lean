import Paper7.StonePeelDelete

/-!
# Paper 7, §2.3. A uniform bound on peeling

For fixed anchor z, each label g in D gives at most L.bound possible
vertices. A descending sequence of live subsets of that slice has a
stationary step. Projecting its surviving vertices gives a finite
witness to membership in the core.
-/

noncomputable section
open Function Set Classical Filter Topology
namespace Paper7.Stone.Ports

variable {V G X : Type} [TopologicalSpace V] [Group G] [TopologicalSpace X] [MulAction G X]
  (P : Ports V) (L : P.Labels G X) (D : Finset G)

namespace Peeling

private theorem stops {Y : Type} [Fintype Y] (A : ℕ → Finset Y)
    (dec : ∀ k, A (k+1) ⊆ A k) (N : ℕ) (bound : Fintype.card Y ≤ N) :
    ∃ k ≤ N, A k ⊆ A (k+1) := by
  by_contra! h
  have loss (l : ℕ) (hl : l ≤ N+1) : (A l).card + l ≤ N := by
    induction l with
    | zero => exact (Finset.card_le_univ _).trans bound
    | succ l ih =>
      have lt := Finset.card_lt_card (show A (l+1) ⊂ A l from ⟨dec _,h l (by omega)⟩)
      specialize ih (by omega)
      omega
  have := loss (N+1) le_rfl
  omega

theorem core {x : V} {g : G} (alive : live P L D (D.card * L.bound) x g) : P.Core x := by
  let z := g⁻¹ • L.pt x
  let Y := {a : V × G // a.2 ∈ D ∧ L.pt a.1 = a.2 • z}
  let code : Y → (↥D × Fin L.bound) := fun a => (⟨a.val.2,a.property.1⟩,L.idx a.val.1)
  have inj : Injective code := by
    intro a b e
    have hg : a.val.2 = b.val.2 := congrArg Subtype.val (congrArg Prod.fst e)
    have hp : L.pt a.val.1 = L.pt b.val.1 := by rw [a.property.2,b.property.2,hg]
    exact Subtype.ext (Prod.ext (L.inj _ _ hp (congrArg Prod.snd e)) hg)
  let : Fintype Y := Fintype.ofInjective code inj
  have bound : Fintype.card Y ≤ D.card * L.bound := by
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective code inj
  let A := fun k => Finset.univ.filter fun a : Y => live P L D k a.val.1 a.val.2
  have dec (k) : A (k+1) ⊆ A k := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
  obtain ⟨k,hk,stable⟩ := stops A dec _ bound
  let S := (A k).image (fun a : Y => a.val.1)
  have mem {u : V} {q : G} (h : live P L D k u q) (e : L.pt u = q • z) : u ∈ S := by
    have hq : q ∈ D := decreasing P L D u q (Nat.zero_le k) h
    exact Finset.mem_image.mpr ⟨⟨(u,q),hq,e⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  refine ⟨S,mem (decreasing P L D x g hk alive) (by simp [z]),?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,j,ne,hi,hj⟩ := (Finset.mem_filter.mp (stable ha)).2.2
  have dest (b : Fin 3) (h : neighbors P L (live P L D k) a.val.1 a.val.2 b) :
      P.dst a.val.1 b ∈ S := by
    apply mem h.2
    rw [L.move _ _ h.1,a.property.2,mul_smul]
  exact ⟨i,j,ne,hi.1,dest _ hi,hj.1,dest _ hj⟩

end Peeling

open Peeling

/-- All edges between unflagged vertices are excluded at one end
whenever their two labels belong to D. The flag is locally constant
and implies membership in the finite core. -/
theorem peel : ∃ (b : V → G → Option (Fin 3)) (bad : V → Bool),
    (∀ g, IsLocallyConstant (fun x => b x g)) ∧ IsLocallyConstant bad ∧
    (∀ x, bad x = true → P.Core x) ∧
    ∀ x i, P.link x i = true → bad x = false → bad (P.dst x i) = false →
      ∀ g ∈ D, L.step x i * g ∈ D →
        b x g = some i ∨ b (P.dst x i) (L.step x i * g) = some (P.rev x i) := by
  let N := D.card * L.bound
  refine ⟨ban P L D N,bad P L D N,ban_constant P L D N,bad_constant P L D N,?_,?_⟩
  · intro x hx
    obtain ⟨g,_,h⟩ := of_decide_eq_true hx
    exact core P L D h
  · intro x i hi hx _ g hg hq
    have dead : ¬ live P L D N x g := fun h =>
      Bool.false_ne_true (hx.symm.trans (decide_eq_true ⟨g,hg,h⟩))
    have e := covered P L D (x := x) (y := P.dst x i) (i := i) (j := P.rev x i)
      hg hq (fun k h => ⟨hi,h⟩) (fun k h => ⟨P.linked _ _ hi,by
        rw [P.back _ _ hi,L.inverse _ _ hi,inv_mul_cancel_left]; exact h⟩)
      N (fun h => dead h.1)
    exact e.imp And.right And.right

end Paper7.Stone.Ports
