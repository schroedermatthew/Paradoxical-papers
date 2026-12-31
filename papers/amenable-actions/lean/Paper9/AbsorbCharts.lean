import Paper9.AbsorbTree
import Mathlib.Data.Set.Card

/-! §6. A finite tower admits finitely many ambient homeomorphisms
whose graphs cover it. The union over all levels gives countably
many charts for the AF relation. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] {R : X → X → Prop}

lemma charts (t : AFTower R) :
    ∃ F : Set (X ≃ₜ X), F.Finite ∧ (∀ h ∈ F, ∀ x, R x (h x)) ∧
      ∀ x y, R x y → ∃ h ∈ F, h x = y := by
  let K := {p : X × X | R p.1 p.2}
  choose f e m using fun p : K => t.moves _ _ p.property
  choose V hv vx sep using t.separated
  let U (p : K) := ((f p) ⁻¹' V p.val.2) ×ˢ V p.val.2
  have o (p) : IsOpen (U p) :=
    ((hv _).preimage (f p).continuous).prod (hv _)
  have cov : K ⊆ ⋃ p, U p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,show f ⟨p,hp⟩ p.1 ∈ V p.2 from
      (e ⟨p,hp⟩).symm ▸ vx p.2,vx _⟩
  obtain ⟨I,hI⟩ := t.closed.isCompact.elim_finite_subcover U o cov
  refine ⟨f '' (I : Set K),I.finite_toSet.image f,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact m p
  · intro x y r
    obtain ⟨p,hp,hx,hy⟩ := mem_iUnion₂.mp (hI (show (x,y) ∈ K from r))
    exact ⟨f p,⟨p,hp,rfl⟩,sep p.val.2 _ hx _ hy (t.equiv.trans (t.equiv.symm (m p x)) r)⟩

lemma class_bound (t : AFTower R) :
    ∃ N : ℕ, ∀ x, {y | R x y}.Finite ∧ {y | R x y}.ncard ≤ N := by
  obtain ⟨F,fin,_,cover⟩ := charts t
  refine ⟨F.ncard,fun x => ?_⟩
  have sub : {y | R x y} ⊆ (fun h : X ≃ₜ X => h x) '' F := fun y h => cover x y h
  exact ⟨(fin.image _).subset sub,(ncard_le_ncard sub (fin.image _)).trans (ncard_image_le (hs := fin))⟩

lemma countable_charts (A : Exhaustion R) :
    ∃ F : Set (X ≃ₜ X), F.Countable ∧
      (∀ h ∈ F, ∃ k, ∀ x, A.T k x (h x)) ∧
      ∀ x y, R x y → ∃ h ∈ F, h x = y := by
  choose F fin m cov using fun k => charts (A.tower k)
  refine ⟨⋃ k, F k,countable_iUnion fun k => (fin k).countable,?_,?_⟩
  · intro h hh
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    exact ⟨k,m k h hk⟩
  · intro x y r
    obtain ⟨k,hk⟩ := (A.union _ _).mp r
    obtain ⟨h,hh,e⟩ := cov k x y hk
    exact ⟨h,mem_iUnion.mpr ⟨k,hh⟩,e⟩

end Paper9.Absorb
