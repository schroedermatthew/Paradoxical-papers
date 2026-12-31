import Mathlib.Analysis.SpecificLimits.Basic
import Paper6.MarkOuter
import Paper6.MarkBuffer
import Paper5.ShapeGrow
import Paper5.ShapeLists

/-! # The descending construction and its covering property (15), §6.2 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ : Type} [Group Γ] {S : Finset Γ} {D : Proper S} {G : EdgeCounts D}
  {J : ℕ → Shape Γ} {M E : ℕ → Set Γ} {n i Δ : ℕ} {l η : ℝ}

/-- (M3) requires coverage only on the admissible sites E. -/
def Covers (D : Proper S) (J : ℕ → Shape Γ) (M E : ℕ → Set Γ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ v ∈ E i, ∃ g ∈ M i, D.d v g ≤ (J i).R

/-- The list covers admissible sites near the shape, at every previous scale. -/
def ListCovers (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set Γ)
    (n : ℕ) (B : Finset Γ) (L : Finset (Mark Γ)) : Prop :=
  ∀ i < n, ∀ v ∈ E i, ∀ x ∈ B, D.d v x ≤ T (J i) → ∃ g, (g,i) ∈ L ∧ D.d v g ≤ (J i).R

structure Budgets (J : ℕ → Shape Γ) (Δ n : ℕ) : Prop where
  pos : ∀ i < n, 0 < (J i).δ
  bound : ∀ i < n, (Δ : ℝ) * (J i).B.card ≤ (J i).δ * (J i).a
  spread : ∀ i < n, 2*(J i).a ≤ (J i).L
  size : ∀ i < n, (J i).q = width J i + (J i).diam + (J i).a

/-- Select a single scale. The extra Q term allows for all later enlargements. -/
theorem growScale (hd : G.Bounded Δ) (he : G.Expands η)
    (hr : Geometry D J n) (hb : Budgets J Δ n) (hs : Separated D J M n)
    (hc : Covers D J M E n) (hi : i < n) (hl : l < η) (ht : (J i).δ < l)
    (A : Finset Γ) (ha : G.Good l A) :
    ∃ R P : Finset Γ, A ⊆ R ∧ G.Good (l-(J i).δ) R ∧
      (∀ g, g ∈ P ↔ g ∈ M i ∧ ∃ u ∈ A, D.d g u ≤ width J i) ∧
      (∀ g ∈ P, hole J g i ⊆ R) ∧
      (∀ x ∈ R, ∃ u ∈ A, D.d x u ≤ (J i).q) ∧
      ∀ v ∈ E i, ∀ x ∈ R, D.d v x ≤ T (J i) + Q J i → ∃ g ∈ P, D.d v g ≤ (J i).R := by
  obtain ⟨P,hp⟩ := selected D J M A i
  have sep (g : Γ) (hg : g ∈ P) (u : Γ) (hu : u ∈ P) (ne : g ≠ u) :
      ∀ x ∈ hole J g i, ∀ y ∈ hole J u i, 2*(J i).a < D.d x y := by
    intro x hx y hy
    exact (hb.spread i hi).trans_lt (hs i i le_rfl hi _ ((hp g).mp hg).1 _
      ((hp u).mp hu).1 (fun e => ne (Prod.mk.inj e).1)
      (fun e => (lt_irrefl i) (hr.inner i hi _ _ e).1) _ hx _ hy)
  obtain ⟨R,sub,good,near⟩ := lemma1b hd he ((hb.pos i hi).trans ht) hl ha
    (hb.pos i hi) ht P (fun g => hole J g i) (fun g _ => (hole_card J g i).le)
    (hb.bound i hi) sep
  refine ⟨R,P,subset_union_left.trans sub,good,hp,fun g hg x hx =>
    sub (mem_union_right _ (mem_biUnion.mpr ⟨g,hg,hx⟩)),?_,?_⟩
  · intro x hx
    by_cases e : x ∈ A
    · exact ⟨x,e,by simp [D.self]⟩
    obtain ⟨g,hg,y,hy,hy'⟩ := near x (mem_sdiff.mpr ⟨hx,e⟩)
    obtain ⟨u,hu,hu'⟩ := ((hp g).mp hg).2
    have hxy := D.triangle x y g
    have hgu := D.triangle x g u
    have he' := hr.rad hi hy
    rw [D.symm y g] at hxy
    exact ⟨u,hu,by rw [hb.size i hi]; omega⟩
  · intro v hv x hx h
    by_cases e : x ∈ A
    · obtain ⟨g,hg,d⟩ := hc i hi v hv
      have h' := D.triangle g v x
      rw [D.symm g v] at h'
      exact ⟨g,(hp _).mpr ⟨hg,x,e,by unfold width; omega⟩,d⟩
    obtain ⟨g,hg,y,hy,d⟩ := near x (mem_sdiff.mpr ⟨hx,e⟩)
    have hv' := D.triangle v x y
    have hu := D.triangle v y g
    rw [D.symm y g] at hu
    have he' := hr.rad hi hy
    have hR := hr.radius i hi
    exact ⟨g,hg,by omega⟩


/-- Carry complete transitive lists through the lower scales.
All witness centers in the seed are selected, as needed in (16). -/
theorem descend (hd : G.Bounded Δ) (he : G.Expands η)
    (hr : Geometry D J n) (hb : Budgets J Δ n) (hs : Separated D J M n)
    (hn : Nested J M n) (hc : Covers D J M E n) {t : ℕ}
    (ht : t ≤ n) (hl : l < η) (hd' : loss J t < l)
    (A : Finset Γ) (ha : G.Good l A) :
    ∃ (B : Finset Γ) (L : Finset (Mark Γ)), A ⊆ B ∧ G.Good (l-loss J t) B ∧
      (∀ x ∈ B, ∃ u ∈ A, D.d x u ≤ Q J t) ∧
      ListOK J t B L ∧ (∀ g i, (g,i) ∈ L → g ∈ M i) ∧
      (∀ i < t, ∀ g ∈ A, g ∈ M i → (g,i) ∈ L) ∧ ListCovers D J E t B L := by
  induction t generalizing A l with
  | zero =>
    exact ⟨A,∅,le_rfl,by simpa [loss],fun x hx => ⟨x,hx,by simp [Q,D.self]⟩,
      by simp [ListOK],by simp,by simp,by simp [ListCovers]⟩
  | succ t ih =>
    have hi : t < n := ht
    have eq : loss J (t+1) = loss J t + (J t).δ := sum_range_succ _ _
    rw [eq] at hd' ⊢
    have pos : 0 ≤ loss J t := sum_nonneg fun j hj =>
      (hb.pos j ((mem_range.mp hj).trans hi)).le
    have hδ := hb.pos t hi
    obtain ⟨R,P,hA,hR,hP,hg,hclose,hcover⟩ :=
      growScale hd he hr hb hs hc hi hl (by linarith) A ha
    obtain ⟨B,L,hB,good,near,ok,mem,seed,cov⟩ := ih hi.le
      (by linarith : l - (J t).δ < η) (by linarith) R hR
    have center (g : Γ) (e : g ∈ P) : (g,t) ∈ addMarks J t P L :=
      mem_union_right _ (mem_biUnion.mpr ⟨g,e,mem_insert_self _ _⟩)
    have ins (g : Γ) (e : g ∈ P) (u : Γ) (j : ℕ) (hu : (u,j) ∈ (J t).inner) :
        (g*u,j) ∈ addMarks J t P L :=
      mem_union_right _ (mem_biUnion.mpr ⟨g,e,branch_mem.mpr (.inr ⟨u,hu,rfl⟩)⟩)
    refine ⟨B,addMarks J t P L,hA.trans hB,?_,?_,?_,?_,?_,?_⟩
    · rw [show l - (loss J t + (J t).δ) = l - (J t).δ - loss J t by ring]
      exact good
    · intro x hx
      obtain ⟨u,hu,hu'⟩ := near x hx
      obtain ⟨v,hv,hv'⟩ := hclose u hu
      refine ⟨v,hv,?_⟩
      rw [Q,sum_range_succ]
      exact (D.triangle _ u _).trans (Nat.add_le_add hu' hv')
    · intro u i h
      rcases mem_union.mp h with e|e
      · obtain ⟨hj,he,hy⟩ := ok u i e
        exact ⟨by omega,he,fun _ _ h => mem_union_left _ (hy _ _ h)⟩
      obtain ⟨g,hp,e⟩ := mem_biUnion.mp e
      rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨w,hw,rfl⟩
      · exact ⟨Nat.lt_succ_self _,(hg _ hp).trans hB,ins _ hp⟩
      obtain ⟨hj,he,hy⟩ := hr.inner t hi _ _ hw
      refine ⟨by omega,(copy_subset J he).trans ((hg _ hp).trans hB),fun v j hv => ?_⟩
      rw [mul_assoc]
      exact ins g hp _ j (hy _ _ hv)
    · intro u i h
      rcases mem_union.mp h with e|e
      · exact mem u i e
      obtain ⟨g,hp,e⟩ := mem_biUnion.mp e
      rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨w,hw,rfl⟩
      · exact ((hP _).mp hp).1
      · exact hn t hi g ((hP _).mp hp).1 _ _ hw
    · intro j hj g he hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact mem_union_left _ (seed j lt g (hA he) hm)
      exact center g ((hP g).mpr ⟨hm,g,he,by simp [D.self]⟩)
    · intro j hj v hv x hx h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · obtain ⟨g,e,e'⟩ := cov j lt v hv x hx h
        exact ⟨g,mem_union_left _ e,e'⟩
      obtain ⟨u,hu,e⟩ := near x hx
      obtain ⟨g,hp,d⟩ := hcover v hv u hu ((D.triangle _ x _).trans (Nat.add_le_add h e))
      exact ⟨g,center g hp,d⟩


/-- The losses δ₁, δ₂, … sum to one quarter. -/
theorem total_loss : HasSum (fun i : ℕ => (1/2 : ℝ)^(i+3)) (1/4 : ℝ) := by
  simp only [pow_add]
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right ((1/2:ℝ)^3) using 1
  norm_num

omit [Group Γ] in
/-- The finite losses are smaller than one. -/
theorem losses (hδ : ∀ i < n, (J i).δ = (1/2 : ℝ)^(i+3)) : loss J n < 1 := by
  have e : loss J n = (1 - (1/2 : ℝ)^n) / 4 := by
    induction n with
    | zero => simp [loss]
    | succ n ih =>
      rw [show loss J (n+1) = loss J n + (J n).δ from sum_range_succ _ _,
        ih (fun i hi => hδ i (by omega)),hδ n (by omega),pow_add,pow_succ]
      ring
  rw [e]
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]

/-- (15) at the witness, with the entire seed and all its lower-scale
marks retained. -/
theorem shape15 (hd : G.Bounded Δ) (he : G.Expands η) (hη : 6 < η)
    (hr : Geometry D J n) (hb : Budgets J Δ n) (hs : Separated D J M n)
    (hn : Nested J M n) (hc : Covers D J M E n)
    (hδ : ∀ i < n, (J i).δ = (1/2 : ℝ)^(i+3)) (N : Finset Γ) :
    ∃ (B : Finset Γ) (L : Finset (Mark Γ)), 1 ∈ B ∧ N ⊆ B ∧ G.Good (η-2) B ∧
      ListOK J n B L ∧ (∀ g i, (g,i) ∈ L → g ∈ M i) ∧
      (∀ i < n, ∀ g ∈ N, g ∈ M i → (g,i) ∈ L) ∧ ListCovers D J E n B L := by
  obtain ⟨A,hA,hg⟩ := lemma1a hd he (l := η-1) (by linarith) (by linarith) (insert 1 N)
  have loss' := losses hδ
  obtain ⟨B,L,sub,good,_,ok,wit,seed,cov⟩ :=
    descend hd he hr hb hs hn hc (le_refl n) (by linarith : η-1 < η) (by linarith) A hg
  exact ⟨B,L,sub (hA (mem_insert_self _ _)),fun _ h => sub (hA (mem_insert_of_mem h)),
    good.weaken (by linarith),ok,wit,fun i hi g h => seed i hi g (hA (mem_insert_of_mem h)),cov⟩

end Paper6
