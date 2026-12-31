import Paper5.ShapeMarks

/-! # Keeping all descendants of selected marks -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n : ℕ} {C l : ℝ}

def branch (J : ℕ → Shape G) (n : ℕ) (g : G) : Finset (Mark G) :=
  insert (g,n) ((J n).inner.image (fun p => (g*p.1,p.2)))

theorem branch_mem {g u : G} {i : ℕ} :
    (u,i) ∈ branch J n g ↔ (u = g ∧ i = n) ∨ ∃ h, (h,i) ∈ (J n).inner ∧ g*h = u := by
  simp [branch]

def addMarks (J : ℕ → Shape G) (n : ℕ) (P : Finset G) (L : Finset (Mark G)) :=
  L ∪ P.biUnion (branch J n)

/-- Inclusion of a newly chosen mark, its descendants and all previously
retained marks gives the transitive list required in (M1). -/
theorem add_ok (hr : Ready D J C l (n+1)) (hm : Marked D J M (n+1))
    {B P : Finset G} {L : Finset (Mark G)}
    (hL : ListOK J n B L) (hW : ∀ g i, (g,i) ∈ L → g ∈ M i)
    (hp : ∀ g ∈ P, g ∈ M n) (hb : ∀ g ∈ P, hole J g n ⊆ B) :
    ListOK J (n+1) B (addMarks J n P L) ∧
    ∀ g i, (g,i) ∈ addMarks J n P L → g ∈ M i := by
  have ins (g : G) (hg : g ∈ P) (u : G) (i : ℕ) (e : (u,i) ∈ (J n).inner) :
      (g*u,i) ∈ addMarks J n P L :=
    mem_union_right _ (mem_biUnion.mpr ⟨g,hg,branch_mem.mpr (.inr ⟨u,e,rfl⟩)⟩)
  constructor
  · intro u i h
    rcases mem_union.mp h with e|e
    · obtain ⟨hi,he,hd⟩ := hL u i e
      exact ⟨by omega,he,fun _ _ h => mem_union_left _ (hd _ _ h)⟩
    obtain ⟨g,hg,e⟩ := mem_biUnion.mp e
    rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨w,hw,rfl⟩
    · exact ⟨Nat.lt_succ_self _,hb _ hg,ins _ hg⟩
    obtain ⟨hi,he,hd⟩ := hr.inner n (Nat.lt_succ_self _) _ _ hw
    refine ⟨by omega,(copy_subset J he).trans (hb _ hg),fun v j hj => ?_⟩
    rw [mul_assoc]
    exact ins g hg _ j (hd _ _ hj)
  · intro u i h
    rcases mem_union.mp h with e|e
    · exact hW u i e
    obtain ⟨g,hg,e⟩ := mem_biUnion.mp e
    rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨w,hw,rfl⟩
    · exact hp _ hg
    · exact hm.nested _ (Nat.lt_succ_self _) _ (hp _ hg) _ _ hw

end Paper5.Reduction.Shapes
