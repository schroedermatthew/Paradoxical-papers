import AmenableToasts.Toast
import AmenableToasts.Partitions
import AmenableToasts.Amenable
import Weiss.Vary
import Weiss.Alphabet
import Weiss.Fixed
import Weiss.Moving
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Every uniformly Borel amenable action of a countable group has a toast

The partitions of Proposition 9 are used at the even stages and at the odd stages separately.
The finite set of stage `n+2` is large compared with the partitions of stage `n`. We keep the points
at which a partition is good. For one parity and one number of the partitions this gives families as
in the merging lemma. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves Amenable)
open Weiss (RowSupply ManySupply)
open Filter

variable {G X : Type*} [Group G] [MulAction G X] [Countable G] [MeasurableSpace X]
  [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x)
include hm

/-- **Theorem 7**, due to RayjunWang for actions of amenable groups. Let the action be uniformly
Borel amenable. There is a width `w` such that for every `n` and every finite symmetric set `S`
there is a bound `M` with the following property. For every length `L` there is a row of width `w`
for `n` and `S` with the bound `M` and the length `L`. -/
theorem theorem7 (h : UniformlyAmenable G X) : ∃ w, 1 ≤ w ∧ ∀ (n : ℕ) (S : Finset G), SymmMoves S →
    ∃ M : ℕ, ∀ L : ℕ, Nonempty (Weiss.Row S X w n M L) := by
  have ha := h.centers hm
  have many : ManySupply G X 160 :=
    Weiss.manySupply_of_varyPick 160 3840 (100^3840) fun S d Q m k hs hd hc =>
      Weiss.polynomial_vary_pick hm ha S d hs hd hc Q m k
  obtain ⟨w,fixed⟩ := Weiss.fixedRows_of_manySupply many hm ha
  exact ⟨w+1,Nat.succ_pos _,Weiss.row_supply hm ha fixed⟩

/-- **Proposition 9.** Let the action be uniformly Borel amenable, and let `μ` assign to any two
finite sets of group elements a finite set of group elements. Then there are a finite set `I`,
finite symmetric sets `S n` that exhaust the group, finite sets `E n` with `μ (S n) (E n) ⊆ S (n+2)`,
and Borel equivalence relations `P n i` bounded by `E n` such that for every point `x` there are
infinitely many `n` for which `S n` applied to `x` lies in one class of some `P n i`. -/
theorem proposition9 (h : UniformlyAmenable G X) (μ : Finset G → Finset G → Finset G) :
    ∃ (I : Type) (_ : Finite I) (S E : ℕ → Finset G) (P : ℕ → I → X → X → Prop),
      Monotone S ∧ (∀ n, SymmMoves (S n)) ∧ (∀ g : G, ∃ n, g ∈ S n) ∧
      (∀ n, 1 ∈ E n) ∧ (∀ n, μ (S n) (E n) ⊆ S (n+2)) ∧
      (∀ n i, Equivalence (P n i)) ∧ (∀ n i, Bounded (E n) (P n i)) ∧
      ∀ x N, ∃ n ≥ N, ∃ i, ∀ y, Adj (S n) x y → P n i x y := by
  obtain ⟨w,-,rows⟩ := theorem7 hm h
  exact ⟨Weiss.PhaseIndex × Fin w,inferInstance,partitions rows μ⟩

/-- **Theorem 1.** Let the countable group `G` act by Borel automorphisms on a standard Borel space.
If the action is uniformly Borel amenable, then it has a toast that captures all orbits. -/
theorem theorem1 (h : UniformlyAmenable G X) :
    ∃ K : ℕ → X → X → Prop, Toast G K ∧ ∀ x : X, Captures G K x := by
  obtain ⟨I,_,S,E,P,mono,symm,exh,one,gap,equiv,bdd,pad⟩ :=
    proposition9 hm h fun A E => (A*E*A*A*(A*E*A))^4
  -- the points at which a partition is good
  let Pad (n : ℕ) (i : I) (x : X) := ∀ y, Adj (S n) x y → P n i x y
  have borel (n : ℕ) (i : I) : MeasurableSet {x | Pad n i x} := by
    have e : {x | Pad n i x} = ⋂ g ∈ S n, {x | P n i x (g • x)} := by
      ext x
      simp only [Pad,Adj,Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h g hg => h _ ⟨g,hg,rfl⟩,fun h y ⟨g,hg,e⟩ => e ▸ h g hg⟩
    rw [e]
    exact (S n).measurableSet_biInter fun g _ =>
      (bdd n i).borel.preimage (measurable_id.prodMk (hm g))
  let J := I × Fin 2
  let date (j : J) (k : ℕ) := 2*k+j.2.val
  let Φ (j : J) (k : ℕ) (x y : X) :=
    P (date j k) j.1 x y ∧ Pad (date j k) j.1 x ∧ Pad (date j k) j.1 y
  have toasts (j : J) := lemma5 hm (A := fun k => S (date j k)) (E := fun k => E (date j k))
    (fun k => symm _) (fun k => one _)
    (fun g => by
      obtain ⟨n,hn⟩ := exh g
      exact ⟨n,mono (by change n ≤ 2*n+j.2.val; omega) hn⟩)
    (fun k => by
      change _ ⊆ S (2*(k+1)+j.2.val)
      rw [show 2*(k+1)+j.2.val = date j k+2 by change _ = 2*k+j.2.val+2; omega]
      exact gap _)
    (Φ := Φ j)
    (fun k =>
      { borel := (bdd _ _).borel.inter (((borel _ _).preimage measurable_fst).inter
          ((borel _ _).preimage measurable_snd))
        symm := fun x y h => ⟨(equiv _ _).symm h.1,h.2.2,h.2.1⟩
        trans := fun x y z h h' => ⟨(equiv _ _).trans h.1 h'.1,h.2.1,h'.2.2⟩ })
    (fun k x y h => (bdd _ _).near x y h.1)
    (fun k x y h h' e => ⟨h.2.1 y e,h.2.1,h'.2.1⟩)
  choose K hK hc using toasts
  refine lemma6 hm hK fun x => ?_
  -- one parity and one partition number occur infinitely often
  have often : ∃ᶠ k in atTop, ∃ j : J, Φ j k x x := by
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨n,hn,i,h⟩ := pad x (2*N)
    have e : date (i,⟨n%2,by omega⟩) (n/2) = n := by change 2*(n/2)+n%2 = n; omega
    refine ⟨n/2,by omega,(i,⟨n%2,by omega⟩),?_⟩
    have p : Pad (date (i,⟨n%2,by omega⟩) (n/2)) i x := by rw [e]; exact h
    exact ⟨(equiv _ _).refl x,p,p⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp often
  exact ⟨j,hc j x fun N => frequently_atTop.mp hj N⟩

/-- **Theorem 1 for amenable groups.** Every Borel action of a countable amenable group has a toast.
The group is amenable if for every finite set `S` and every `k` there is a nonempty finite set `F`
such that right translation by an element of `S` moves at most `|F|/k` elements of `F` out of `F`.
-/
theorem theorem1_group (ha : ∀ S : Finset G, ∀ k : ℕ, ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ S, k * ((F.image (· * g)) \ F).card ≤ F.card) :
    ∃ K : ℕ → X → X → Prop, Toast G K ∧ ∀ x : X, Captures G K x :=
  theorem1 hm (uniformly_amenable hm ha)

end AmenableToasts
