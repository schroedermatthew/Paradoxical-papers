import Paper5.ShapeExtend
import Paper5.ShapeSpacing

/-! # Recovering the full marking from its outermost holes -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (F : ℕ → Space S k H)
  (P : Set (Mark G)) (n m : ℕ)

/-- The witness in the old space and the buffer (31) at each scale. -/
structure History : Prop where
  covers : ∀ i < n, Covered D J i (J i).B (J i).inner
  witness : ∀ i < n, ∃ p : Marks G, admissible D J F i (F i,p) ∧
    ∀ h j, (h,j) ∈ (J i).inner → h ∈ markedAt p j

def descendants (i : ℕ) : Set G := {v | ∃ p ∈ P, (v,i) ∈ branch J p.2 p.1}

def Apart (p q : Mark G) : Prop :=
  ∀ x ∈ hole J p.1 p.2, ∀ y ∈ hole J q.1 q.2, (J (min p.2 q.2)).L < D.d x y

/-- Outer centers at scales in [m,n), with all those scales covered. -/
structure Placed : Prop where
  bounds : ∀ p ∈ P, m ≤ p.2 ∧ p.2 < n
  far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Apart D J p q
  cover : ∀ i, m ≤ i → i < n → ∀ v, ∃ g ∈ descendants J P i, D.d v g ≤ (J i).R

variable {D J F P m n} {C l : ℝ}

theorem Apart.symm {p q : Mark G} (h : Apart D J p q) : Apart D J q p := by
  intro x hx y hy
  rw [min_comm,D.symm]
  exact h y hy x hx

theorem member_desc {g : G} {i : ℕ} (hp : (g,i) ∈ P) : g ∈ descendants J P i :=
  ⟨(g,i),hp,mem_insert_self _ _⟩

theorem Placed.marked (hp : Placed D J P n 0) (hr : Ready D J C l n)
    (hh : History D J F n) : Marked D J (descendants J P) n := by
  constructor
  · rintro i _ g ⟨⟨a,r⟩,ha,he⟩ u j hu
    refine ⟨(a,r),ha,branch_mem.mpr (.inr ?_)⟩
    rcases branch_mem.mp he with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨u,hu,rfl⟩
    · exact ⟨v*u,(hr.inner r (hp.bounds _ ha).2 _ _ hv).2.2 u j hu,(mul_assoc _ _ _).symm⟩
  · rintro i j hij _ g ⟨p,hp',he⟩ h ⟨q,hq,he'⟩ ne out
    have hrp := (hp.bounds p hp').2
    by_cases e : p = q
    · subst q
      obtain ⟨a,hm,hw⟩ := hh.witness _ hrp
      exact branch_internal (hr.prefix hrp) hm.1 hw he he' hij ne out
    exact branch_far hr hrp (hp.bounds q hq).2 (hp.far p hp' q hq e) he he' hij
  · exact fun i hi => hp.cover i (Nat.zero_le _) hi

/-- It suffices to prescribe the new flow at the outermost holes. -/
theorem Placed.admissible (hp : Placed D J P n 0) (hr : Ready D J C l n)
    (hh : History D J F n) {f : Space S k H}
    {m : Marks G} (me : markedAt m = descendants J P)
    (hf : ∀ p ∈ P, ∀ v ∈ (J p.2).B, f.val (p.1*v) = (F p.2).val v) :
    admissible D J F n (f,m) := by
  change Marked D J (markedAt m) n ∧ Copies J F n f m
  refine ⟨?_,?_⟩
  · rw [me]
    exact hp.marked hr hh
  intro i hi g hg u hu
  rw [me] at hg
  obtain ⟨⟨a,r⟩,ha,h⟩ := hg
  rcases branch_mem.mp h with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
  · exact hf _ ha _ hu
  have hlt := (hp.bounds _ ha).2
  obtain ⟨w,hm,hw⟩ := hh.witness r hlt
  have mem := (hr.inner r hlt _ _ hv).2.1 ((mem_hole J v i _).mpr ⟨u,hu,rfl⟩)
  rw [mul_assoc]
  exact (hf _ ha _ mem).trans (hm.2 _ (hr.inner _ hlt _ _ hv).1 _ (hw _ _ hv) _ hu)

/-- Project the marked flow onto its first coordinate. -/
theorem Placed.mem_stage (hp : Placed D J P n 0) (hr : Ready D J C l n)
    (hh : History D J F n) {f : Space S k H}
    (hf : ∀ p ∈ P, ∀ v ∈ (J p.2).B, f.val (p.1*v) = (F p.2).val v) :
    f ∈ (stage D J F n : Set (Space S k H)) := by
  let m : Marks G := fun i g => decide (g ∈ descendants J P i)
  have me : markedAt m = descendants J P := by ext; simp [markedAt,m]
  exact ⟨m,hp.admissible hr hh me hf⟩

end Paper5.Reduction.Shapes
