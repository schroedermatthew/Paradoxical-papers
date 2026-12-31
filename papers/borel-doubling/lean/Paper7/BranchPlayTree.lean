import Paper7.BranchColorBase
import Paper7.BranchPlayPlug

/-! # Paper 7, §13.2. A causal response on a finite tree of words

A color leading to at least one requested word receives a recursive
answer. Every other color receives the original distance strategy.
Prefix freeness puts all forward edges of a requested leaf outside
the tree, so equality gives a witness one step from that leaf.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set
namespace Paper7.TreeGame.Garden

namespace Branch

variable {n : ℕ} [NeZero n]

def below (U : Set (List (Fin (2*n)))) (j : Fin (2*n)) := {v | j::v ∈ U}

omit [NeZero n] in
theorem below_leaves {U : Set (List (Fin (2*n)))} (pref : Leaves U)
    (j : Fin (2*n)) : Leaves (below U j) := by
  rintro u hu v hv ⟨t,ht⟩
  have he := pref (j::u) hu (j::v) hv ⟨t,by rw [List.cons_append,ht]⟩
  exact (List.cons.inj he).2

def Demand (P : Coloring n) (d : X n → ℕ) (K l : ℕ)
    (c : Palette n) (U : Set (List (Fin (2*n)))) (z : X n) : Prop :=
  ∀ u ∈ U, P.Legal z l c u ∧ d (P.walk z l u) ≤ K+1

def Next (P : Coloring n) (d : X n → ℕ) (K l : ℕ)
    (U : Set (List (Fin (2*n)))) (i : Palette n) (y : X n) : Prop :=
  ∀ j, P.paint l j = i → ([] ∈ U → d y ≤ K) ∧ Demand P d K (l+1) i (below U j) y

theorem collect (P : Coloring n) (d : X n → ℕ) (hg : GraphDistance turn d)
    {K l : ℕ} {c : Palette n} {U : Set (List (Fin (2*n)))} {r : Bool} {x : X n}
    (hc : c ∉ range (P.paint l)) (hs : star x = P.starAt l c r)
    (side : ∀ i, i ≠ c → (P.starAt l c r).has i → Next P d K l U i (turn i x)) :
    Demand P d K l c U x := by
  have children (j : Fin (2*n)) :=
    side (P.paint l j) (fun e => hc ⟨j,e⟩)
      ((P.list l c r hc _).mpr (.inr (mem_range_self _))) j rfl
  intro u hu
  cases u with
  | nil =>
    have near := (children 0).1 hu
    exact ⟨⟨r,hs⟩,(hg.upper (P.paint l 0) x).trans (Nat.succ_le_succ near)⟩
  | cons j v =>
    obtain ⟨leg,near⟩ := (children j).2 v hu
    exact ⟨⟨⟨r,hs⟩,leg⟩,near⟩

theorem tree (P : Coloring n) (p : EdgeField n) (hd : ∀ x, 0 ≤ div p x)
    (d : X n → ℕ) (hg : GraphDistance turn d) (K : ℕ)
    (gate : ∀ i r, ∃ f : Stream → Stream, Causal f ∧ ∀ a, let x := atEnd i r a (f a)
      value p i r x ≤ 0 ∧ (value p i r x = 0 → d (turn i x) ≤ K))
    (D : ℕ) (l : ℕ) (c : Palette n) (r : Bool) (hc : c ∉ range (P.paint l))
    (U : Set (List (Fin (2*n)))) (pref : Leaves U) (bound : ∀ u ∈ U, u.length ≤ D) :
    ∃ f, Reply p c r (Demand P d K l c U) f := by
  classical
  induction D using Nat.strong_induction_on generalizing l c r U with
  | ind D ih =>
    let s := P.starAt l c r
    have sol (i) (hi : i ≠ c) (ha : s.has i) :
        ∃ f, Facing p i (s.role i) (Next P d K l U i) f := by
      obtain ⟨j,rfl⟩ := ((P.list l c r hc i).mp ha).resolve_left hi
      by_cases hn : (below U j).Nonempty
      · obtain ⟨v,hv⟩ := hn
        have hd' := bound (j::v) hv
        rw [List.length_cons] at hd'
        have hnext : P.paint l j ∉ range (P.paint (l+1)) := by
          rintro ⟨a,he⟩
          exact P.sep l j a he.symm
        have small (u) (hu : u ∈ below U j) : u.length ≤ D-1 := by
          have h := bound (j::u) hu
          rw [List.length_cons] at h
          omega
        obtain ⟨f,hf⟩ := ih (D-1) (by omega) (l+1) (P.paint l j) (!(s.role (P.paint l j)))
          hnext (below U j) (below_leaves pref j) small
        refine ⟨f,Facing.weaken hf.reverse ?_⟩
        intro y hy j' e
        have he := P.inj l e
        subst j'
        refine ⟨fun h0 => ?_,hy⟩
        have empty := pref [] h0 (j::v) hv ⟨j::v,rfl⟩
        contradiction
      · obtain ⟨f,hf⟩ := gate (P.paint l j) (s.role (P.paint l j))
        have face : Facing p (P.paint l j) (s.role (P.paint l j)) (fun y => d y ≤ K) f := hf
        refine ⟨f,face.weaken ?_⟩
        intro y hy j' e
        have he := P.inj l e
        subst j'
        exact ⟨fun _ => hy,fun u hu => (hn ⟨u,hu⟩).elim⟩
    obtain ⟨f,hf⟩ := attach hd s (P.has l c r hc) (Next P d K l U) sol
    have he : s.role c = r := P.role l c r hc
    rw [he] at hf
    exact ⟨f,hf.1,fun a => ⟨(hf.2 a).1,fun eq => by
      obtain ⟨hs,side⟩ := (hf.2 a).2 eq
      exact collect P d hg hc hs side⟩⟩

end Branch
end Paper7.TreeGame.Garden
