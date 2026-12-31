import Mathlib.Data.Set.Finite.Lattice
import Paper5.ShapeMarks

/-!
# Selecting the required marks at one scale (§12.2)

The selected set is finite by properness. Lemma 14(b) controls
the new points. The coverage assertion is stronger than (31) by the
sum of the earlier allowances, enough to survive all later enlargements.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset
variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n i : ℕ} {C l η l₀ : ℝ}

theorem selected (D : Proper S) (J : ℕ → Shape G) (M : ℕ → Set G)
    (A : Finset G) (i : ℕ) :
    ∃ P : Finset G, ∀ g, g ∈ P ↔ g ∈ M i ∧ ∃ u ∈ A, D.d g u ≤ width J i := by
  have h : {g | g ∈ M i ∧ ∃ u ∈ A, D.d g u ≤ width J i}.Finite := by
    refine (A.finite_toSet.biUnion fun u _ => D.finite u (width J i)).subset ?_
    rintro g ⟨_,u,hu,he⟩
    exact Set.mem_iUnion₂.mpr ⟨u,hu,by change D.d u g ≤ _; rwa [D.symm]⟩
  exact ⟨h.toFinset,fun _ => Set.Finite.mem_toFinset _⟩

theorem enlarge_one (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hC : 0 ≤ C) (hl : l₀ < C * η)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U)
    (hr : Ready D J C l n) (hm : Marked D J M n)
    (hi : i < n) (hd : (J i).δ < l₀) (A : Finset G) (ha : Good S C l₀ A) :
    ∃ (R P : Finset G), A ⊆ R ∧ Good S C (l₀ - (J i).δ) R ∧
      (∀ g, g ∈ P ↔ g ∈ M i ∧ ∃ u ∈ A, D.d g u ≤ width J i) ∧
      (∀ g ∈ P, hole J g i ⊆ R) ∧
      (∀ x ∈ R, ∃ u ∈ A, D.d x u ≤ (J i).q) ∧
      ∀ v x, x ∈ R → D.d v x ≤ T (J i) + Q J i → ∃ g ∈ P, D.d v g ≤ (J i).R := by
  obtain ⟨P,hp⟩ := selected D J M A i
  have hmem (g) (hg : g ∈ P) := ((hp g).mp hg).1
  obtain ⟨R,hsub,good,near⟩ := enlarge_good hsym D.toDistance hC hl (hr.pos i hi) hd
    hexp ha P (fun g => hole J g i) (fun g _ => (hole_card J g i).le) (hr.a_bound i hi)
    (fun g hg h hh ne => hm.separated hr hi (hmem _ hg) (hmem _ hh) ne)
  refine ⟨R,P,subset_union_left.trans hsub,good,hp,fun g hg x hx =>
    hsub (mem_union_right _ (mem_biUnion.mpr ⟨g,hg,hx⟩)),?_,?_⟩
  · intro x hx
    by_cases e : x ∈ A
    · exact ⟨x,e,by simp [D.self]⟩
    obtain ⟨g,hg,y,hy,hy'⟩ := near x (mem_sdiff.mpr ⟨hx,e⟩)
    obtain ⟨u,hu,hu'⟩ := ((hp g).mp hg).2
    have hxy := D.triangle x y g
    have hgu := D.triangle x g u
    have he := hr.radius_hole hi hy
    rw [D.symm y g] at hxy
    exact ⟨u,hu,by rw [hr.size i hi]; omega⟩
  · intro v x hx h
    by_cases e : x ∈ A
    · obtain ⟨g,hg,he⟩ := hm.cover i hi v
      have h' := D.triangle g v x
      rw [D.symm g v] at h'
      exact ⟨g,(hp _).mpr ⟨hg,x,e,by unfold width; omega⟩,he⟩
    obtain ⟨g,hg,y,hy,hy'⟩ := near x (mem_sdiff.mpr ⟨hx,e⟩)
    have hv := D.triangle v x y
    have hu := D.triangle v y g
    rw [D.symm y g] at hu
    have he := hr.radius_hole hi hy
    have hR := hr.radius i hi
    exact ⟨g,hg,by omega⟩

end Paper5.Reduction.Shapes
