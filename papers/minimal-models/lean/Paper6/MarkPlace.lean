import Paper6.MarkBase
import Paper5.ShapeGreedy

/-!
# Centers and their descendant lists, §6.3

The sites for a color pass are restricted to those in E and outside
the covering balls of the marks already present at that scale.
-/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [MulAction Γ B] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {P : Set (Mark Γ)} {n m i j : ℕ} {b : B}

/-- The facts about earlier steps used for the choice of marks. -/
structure ListData (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) : Prop where
  cov : ∀ j < n, ∀ b ∈ E j, ListCovers D J (sites Γ E b) j (J j).B (J j).inner
  child : ∀ j < n, ∀ b ∈ E j, ∀ v i, (v,i) ∈ (J j).inner → v ∈ sites Γ E b i
  witness : ∀ j < n, ∃ M, Separated D J M j ∧ ∀ v i, (v,i) ∈ (J j).inner → v ∈ M i

/-- The marks inserted at their own scale are held in P. Each is
accompanied by its entire branch of smaller marks. -/
structure Centers (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (b : B) (P : Set (Mark Γ)) (n m : ℕ) : Prop where
  valid : ∀ p ∈ P, m ≤ p.2 ∧ p.2 < n ∧ p.1 ∈ sites Γ E b p.2
  far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Apart D J p q
  cover : ∀ i, m ≤ i → i < n → ∀ v ∈ sites Γ E b i,
    ∃ g ∈ descendants J P i, D.d v g ≤ (J i).R

theorem Geometry.branch (hr : Geometry D J n) {g h : Γ} (hj : j < n)
    (e : (g,i) ∈ Shapes.branch J j h) : i ≤ j ∧ hole J g i ⊆ hole J h j := by
  rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨(hr.inner j hj _ _ hu).1.le,copy_subset J (hr.inner j hj _ _ hu).2.1⟩

/-- A new center conflicts with an older one only if it was covered
already, by (15) for unequal scales and the radius bound for equal scales. -/
theorem center_apart (hr : Geometry D J n) (hL : ListData D J E n)
    {v g : Γ} (hv : v ∈ sites Γ E b i) (hg : g ∈ sites Γ E b j)
    (hj : j < n) (le : i ≤ j)
    (uncovered : ∀ u, (u,i) ∈ branch J j g → (J i).R < D.d v u) :
    Apart D J (v,i) (g,j) := by
  change ∀ x ∈ hole J v i, ∀ y ∈ hole J g j, (J (min i j)).L < D.d x y
  rw [min_eq_left le]
  intro x hx y hy
  by_contra! d
  have near : D.d v y ≤ T (J i) := by
    have := hr.rad (le.trans_lt hj) hx
    have := D.triangle v x y
    unfold T
    omega
  rcases le.eq_or_lt with rfl|lt
  · have far := uncovered g (mem_insert_self _ _)
    have rad := hr.rad hj hy
    have tri := D.triangle v y g
    rw [D.symm y g] at tri
    have := hr.radius _ hj
    omega
  obtain ⟨u,hu,h⟩ := translated15 (hL.cov j hj) lt hg hv hy near
  exact (not_lt_of_ge h) (uncovered _ (branch_mem.mpr (.inr ⟨u,hu,rfl⟩)))

theorem Centers.add (hp : Centers D J E b P n (i+1)) (hr : Geometry D J n)
    (hL : ListData D J E n) (hi : i < n) {N : Set Γ}
    (sub : N ⊆ sites Γ E b i ∩ fresh D J P i)
    (sep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → (J i).R < D.d x y)
    (cov : ∀ x ∈ sites Γ E b i ∩ fresh D J P i, ∃ y ∈ N, D.d x y ≤ (J i).R) :
    Centers D J E b (P ∪ {p | p.2 = i ∧ p.1 ∈ N}) n i := by
  have apart (x) (hx : x ∈ N) (p) (h : p ∈ P) : Apart D J (x,i) p :=
    center_apart hr hL (sub hx).1 (hp.valid p h).2.2 (hp.valid p h).2.1
      (Nat.le_of_succ_le (hp.valid p h).1) (fun u hu => (sub hx).2 _ ⟨p,h,hu⟩)
  constructor
  · rintro p (h|⟨e,h⟩)
    · exact ⟨Nat.le_of_succ_le (hp.valid p h).1,(hp.valid p h).2⟩
    rw [e]
    exact ⟨le_rfl,hi,(sub h).1⟩
  · rintro ⟨x,j⟩ (h|⟨e,h⟩) ⟨y,r⟩ (k|⟨f,k⟩) ne
    · exact hp.far _ h _ k ne
    · change r = i at f
      subst r
      exact (apart y k _ h).symm
    · change j = i at e
      subst j
      exact apart x h _ k
    · change j = i at e
      change r = i at f
      subst j r
      apply center_apart hr hL (sub h).1 (sub k).1 hi le_rfl
      intro u hu
      rcases branch_mem.mp hu with ⟨rfl,_⟩|⟨v,hv,_⟩
      · exact sep x h _ k (fun a => ne (by rw [a]))
      exact ((lt_irrefl i) (hr.inner _ hi _ _ hv).1).elim
  · intro j le lt v hv
    have inc (u) (h : u ∈ descendants J P j) :
        u ∈ descendants J (P ∪ {p | p.2 = i ∧ p.1 ∈ N}) j := by
      obtain ⟨p,hp,e⟩ := h
      exact ⟨p,.inl hp,e⟩
    rcases le.eq_or_lt with rfl|hij
    · by_cases h : v ∈ fresh D J P i
      · obtain ⟨u,hu,d⟩ := cov v ⟨hv,h⟩
        exact ⟨u,member_desc (.inr ⟨rfl,hu⟩),d⟩
      obtain ⟨u,hu,d⟩ := not_not.mp (mt fresh_iff.mpr h)
      exact ⟨u,inc u hu,d⟩
    obtain ⟨u,hu,d⟩ := hp.cover _ hij lt v hv
    exact ⟨u,inc u hu,d⟩

/-- Recover (M1) for marks and the full separation (M2) from the centers. -/
theorem Centers.complete (hp : Centers D J E b P n 0) (hr : Geometry D J n)
    (hL : ListData D J E n) :
    (∀ i < n, descendants J P i ⊆ sites Γ E b i) ∧ Nested J (descendants J P) n ∧
    Separated D J (descendants J P) n ∧ Covers D J (descendants J P) (sites Γ E b) n := by
  refine ⟨?_,?_,?_,fun i hi => hp.cover i (Nat.zero_le _) hi⟩
  · rintro i _ g ⟨⟨a,r⟩,ha,hg⟩
    obtain ⟨_,lt,ad⟩ := hp.valid (a,r) ha
    rcases branch_mem.mp hg with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
    · exact ad
    change (a*u)⁻¹ • b ∈ E i
    rw [mul_inv_rev,mul_smul]
    exact hL.child r lt _ ad _ _ hu
  · rintro i _ g ⟨⟨a,r⟩,ha,hg⟩ u j hu
    refine ⟨(a,r),ha,branch_mem.mpr (.inr ?_)⟩
    rcases branch_mem.mp hg with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨u,hu,rfl⟩
    exact ⟨v*u,(hr.inner r (hp.valid _ ha).2.1 _ _ hv).2.2 u j hu,(mul_assoc _ _ _).symm⟩
  · rintro i j hij _ g ⟨p,hp',ei⟩ h ⟨q,hq,ej⟩ ne outside
    have lt := (hp.valid p hp').2.1
    by_cases eq : p = q
    · subst q
      obtain ⟨M,sep,wit⟩ := hL.witness _ lt
      rcases branch_mem.mp ej with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
      · rcases branch_mem.mp ei with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
        · exact (ne rfl).elim
        · exact (outside (by simpa)).elim
      have hj := (hr.inner _ lt _ _ hv).1
      rcases branch_mem.mp ei with ⟨_,e⟩|⟨u,hu,rfl⟩
      · omega
      intro x hx y hy
      obtain ⟨w,hw,rfl⟩ := (mem_hole J _ _ _).mp hx
      obtain ⟨z,hz,rfl⟩ := (mem_hole J _ _ _).mp hy
      rw [mul_assoc,mul_assoc,D.left]
      exact sep _ _ hij hj _ (wit _ _ hu) _ (wit _ _ hv)
        (fun e => ne (by rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]))
        (by simpa [mul_assoc] using outside)
        _ ((mem_hole J _ _ _).mpr ⟨_,hw,rfl⟩) _ ((mem_hole J _ _ _).mpr ⟨_,hz,rfl⟩)
    obtain ⟨ip,si⟩ := hr.branch lt ei
    obtain ⟨jq,sj⟩ := hr.branch (hp.valid q hq).2.1 ej
    have le := hr.mono i (min p.2 q.2) (le_min ip (hij.trans jq)) ((min_le_left _ _).trans_lt lt)
    exact fun x hx y hy => le.trans_lt (hp.far p hp' q hq eq x (si hx) y (sj hy))

end Paper6
