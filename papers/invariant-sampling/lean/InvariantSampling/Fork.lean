import InvariantSampling.Crowded
import Mathlib.Topology.MetricSpace.Polish

/-! A binary splitting construction for a countable list of homeomorphisms.
All prefixes use the same new right factor, so tail agreement survives at the limit. -/
noncomputable section
open Filter Set Topology
namespace InvariantSampling.Fusion

abbrev Bits := ℕ → Bool

variable {X : Type} [MetricSpace X] {E : Setoid X} {z : X}

structure Action (E : Setoid X) (z : X) where
  T : ℕ → X ≃ₜ X
  first : ∀ x, T 0 x = x
  inv : ∀ i, Function.Involutive (T i)
  covers : ∀ x y, E.r x y ↔ ∃ i, T i x = y
  many : ∀ s ∈ 𝓝 z, ∀ b : Set X, b.Finite → ∃ y ∈ s, E.r z y ∧ y ∉ b

structure Stage (E : Setoid X) (z : X) where
  W : Bits → X ≃ₜ X
  fin : (range W).Finite
  cont : ∀ x : X, Continuous (fun a => W a x)
  moves : ∀ a x, E.r x (W a x)
  K : Set X
  near : K ∈ 𝓝 z
  closed : IsClosed K

def turn (g : X ≃ₜ X) (b : Bool) : X ≃ₜ X := if b then g else Homeomorph.refl X

def Next (A : Action E z) (n : ℕ) (s t : Stage E z) : Prop :=
  (∃ g : X ≃ₜ X, ∀ a x, t.W a x = s.W a (turn g (a n) x)) ∧
  (∀ a, t.W a '' t.K ⊆ s.W a '' s.K) ∧
  (∀ a, ∀ x ∈ t.W a '' t.K, ∀ y ∈ t.W a '' t.K, dist x y < 1 / ((n : ℝ)+1)) ∧
  (∀ a b : Bits, a n = false → b n = true →
    ∀ x ∈ t.W a '' t.K, ∀ y ∈ t.W b '' t.K, ∀ i, i ≤ n → A.T i x ≠ y)

variable (A : Action E z)

/-- Exclude the finitely many graph collisions across all previous prefixes.
The fresh element still sends the center into the old neighborhood. -/
theorem chooseTurn (n : ℕ) (s : Stage E z) :
    ∃ g : X ≃ₜ X, g z ∈ interior s.K ∧ (∀ x, E.r x (g x)) ∧
    ∀ v w : range s.W, ∀ i : Fin (n+1), A.T i (v.val z) ≠ w.val (g z) := by
  have : Finite (range s.W) := s.fin.to_subtype
  let bad (d : range s.W × range s.W × Fin (n+1)) :=
    d.2.1.val.symm (A.T d.2.2 (d.1.val z))
  obtain ⟨y,hy,e,out⟩ := A.many _ (interior_mem_nhds.mpr s.near) _ (finite_range bad)
  obtain ⟨j,rfl⟩ := (A.covers _ _).mp e
  refine ⟨A.T j,hy,fun x => (A.covers _ _).mpr ⟨j,rfl⟩,fun v w i eq => ?_⟩
  apply out
  exact ⟨(v,w,i),(congrArg w.val.symm eq).trans (w.val.symm_apply_apply _)⟩

theorem shrink (n : ℕ) (s : Stage E z) (g : X ≃ₜ X) (inside : g z ∈ interior s.K)
    (sep : ∀ v w : range s.W, ∀ i : Fin (n+1), A.T i (v.val z) ≠ w.val (g z)) :
    ∃ K ∈ 𝓝 z, IsClosed K ∧
    (∀ b, ∀ x ∈ K, turn g b x ∈ s.K) ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ v : range s.W, ∀ b,
      dist (v.val (turn g b x)) (v.val (turn g b y)) < 1 / ((n : ℝ)+1)) ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ v w : range s.W, ∀ i : Fin (n+1),
      A.T i (v.val x) ≠ w.val (g y)) := by
  have : Finite (range s.W) := s.fin.to_subtype
  have stay : ∀ᶠ x in 𝓝 z, ∀ b, turn g b x ∈ s.K := by
    apply eventually_all.mpr
    rintro (_|_)
    · exact s.near
    · exact g.continuous.continuousAt (mem_interior_iff_mem_nhds.mp inside)
  have small : ∀ᶠ p in 𝓝 (z,z), ∀ v : range s.W, ∀ b,
      dist (v.val (turn g b p.1)) (v.val (turn g b p.2)) < 1 / ((n : ℝ)+1) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun b => ?_
    have c := v.val.continuous.comp (turn g b).continuous
    apply ((c.comp continuous_fst).dist (c.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds _)
    simp only [Function.comp_apply,dist_self]
    positivity
  have apart : ∀ᶠ p in 𝓝 (z,z), ∀ v w : range s.W, ∀ i : Fin (n+1),
      A.T i (v.val p.1) ≠ w.val (g p.2) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => eventually_all.mpr fun i => ?_
    exact (isClosed_eq ((A.T i).continuous.comp (v.val.continuous.comp continuous_fst))
      (w.val.continuous.comp (g.continuous.comp continuous_snd))).isOpen_compl.mem_nhds
        (sep v w i)
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp (small.and apart)
  obtain ⟨K,k,c,h⟩ := exists_mem_nhds_isClosed_subset (inter_mem stay (inter_mem u v))
  refine ⟨K,k,c,fun b x hx => (h hx).1 b,fun x hx y hy => ?_,fun x hx y hy => ?_⟩
  · exact (sub (a := (x,y)) ⟨(h hx).2.1,(h hy).2.2⟩).1
  · exact (sub (a := (x,y)) ⟨(h hx).2.1,(h hy).2.2⟩).2

end InvariantSampling.Fusion
