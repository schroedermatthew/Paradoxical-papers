import SubexponentialRanks.Count
import SubexponentialRanks.Gap

/-! # §6.3. The graph construction, conditional on the two base transformations -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace SubexponentialRanks.Subdivision

variable {X : Type} (T : Bool → X ≃ X) (K : ℕ)

abbrev V (X : Type) := X × Bool × ℕ

def node (x : X) (b : Bool) (i : ℕ) : V X :=
  (x,if i = 0 then false else b,i)

def move (x : X) (b : Bool) (i : ℕ) : V X :=
  if i+1 = K then node (T b x) b 0 else node x b (i+1)

def edge (u v : V X) := u.2.2 < K ∧ ∃ b : Bool,
  (if u.2.2 = 0 then u.2.1 = false else u.2.1 = b) ∧ v = move T K u.1 b u.2.2

theorem test [MeasurableSpace X] [StandardBorelSpace X] (h : ∀ b, Measurable (T b)) :
    Measurable fun p : V X × V X => edge T K p.1 p.2 := by
  have nodeTest (b : Bool) : Measurable fun z : X × ℕ => node z.1 b z.2 :=
    measurable_fst.prodMk ((measurable_of_countable (fun i : ℕ => if i = 0 then false else b)
      |>.comp measurable_snd).prodMk measurable_snd)
  refine Measurable.and ?_ (Measurable.exists fun b : Bool => Measurable.and ?_ ?_)
  · exact (measurable_of_countable fun j : ℕ => j < K).comp measurable_fst.snd.snd
  · exact (measurable_of_countable fun z : Bool × ℕ =>
      if z.2 = 0 then z.1 = false else z.1 = b).comp measurable_fst.snd
  · have mv : Measurable fun z : X × ℕ => move T K z.1 b z.2 := by
      exact Measurable.ite ((measurable_of_countable fun j : ℕ => j+1 = K).comp measurable_snd).setOf
        ((nodeTest b).comp (((h b).comp measurable_fst).prodMk measurable_const))
        ((nodeTest b).comp (measurable_fst.prodMk ((measurable_of_countable Nat.succ).comp measurable_snd)))
    exact measurable_snd.eq (mv.comp (measurable_fst.fst.prodMk measurable_fst.snd.snd))

def pred (v : V X) (b : Bool) :=
  if v.2.2 = 0 then node ((T b).symm v.1) b (K-1) else node v.1 b (v.2.2-1)

theorem backward (u v : V X) (e : edge T K u v) :
    ∃ b, u = pred T K v b ∧ (0 < v.2.2 → v.2.1 = b) := by
  rcases u with ⟨x,c,i⟩
  obtain ⟨a,b,h,rfl⟩ := e
  change i < K at a
  change if i = 0 then c = false else c = b at h
  refine ⟨b,?_⟩
  by_cases j : i+1 = K
  · subst K
    cases i <;> simp [pred,move,node] at h ⊢ <;> exact h
  · cases i <;> simp [pred,move,node,j] at h ⊢ <;> exact h

theorem size {S : Set (V X)} (f : Bool → V X) (h : ∀ v ∈ S, ∃ b, v = f b) :
    S.Finite ∧ S.ncard ≤ 2 := by
  have sub : S ⊆ f '' univ := fun v a => by
    obtain ⟨b,hb⟩ := h v a
    exact ⟨b,mem_univ _,hb.symm⟩
  have s := (Set.finite_univ (α := Bool)).image f
  exact ⟨s.subset sub,(Set.ncard_le_ncard sub s).trans
    ((Set.ncard_image_le Set.finite_univ).trans (by simp))⟩

theorem outgoing (u : V X) : {v | edge T K u v}.Finite ∧ {v | edge T K u v}.ncard ≤ 2 := by
  apply size (fun b => move T K u.1 b u.2.2)
  intro v e
  obtain ⟨_,b,_,h⟩ := e
  exact ⟨b,h⟩

theorem incoming (v : V X) : {u | edge T K u v}.Finite ∧ {u | edge T K u v}.ncard ≤ 2 := by
  apply size (pred T K v)
  intro u e
  obtain ⟨b,h,_⟩ := backward T K u v e
  exact ⟨b,h⟩

def forward : Delays (edge T K) K where
  delay u := if u.2.2 = 0 then 0 else K - u.2.2
  finite u := (outgoing T K u).1
  binary u := (outgoing T K u).2
  forced u h := by
    apply (Set.ncard_le_one (outgoing T K u).1).mpr
    intro v e w g
    obtain ⟨_,b,a,rfl⟩ := e
    obtain ⟨_,c,d,rfl⟩ := g
    have ne : u.2.2 ≠ 0 := by split at h <;> omega
    rw [ite_eq_right ne] at a d
    rw [← a,← d]
  step u v e := by
    obtain ⟨_,b,_,rfl⟩ := e
    by_cases c : u.2.2 + 1 = K
    · simp [move,node,c]
      split <;> omega
    · simp [move,node,c]
      split <;> omega
  restart u v e h := by
    obtain ⟨p,b,_,rfl⟩ := e
    have a : u.2.2 = 0 := by split at h <;> omega
    simp [move,node,a]
    split <;> simp_all
    omega

def reverse : Delays (flip (edge T K)) K where
  delay u := u.2.2
  finite v := (incoming T K v).1
  binary v := (incoming T K v).2
  forced v h := by
    apply (Set.ncard_le_one (incoming T K v).1).mpr
    intro u e w g
    obtain ⟨b,rfl,a⟩ := backward T K _ _ e
    obtain ⟨c,rfl,d⟩ := backward T K _ _ g
    rw [← a h,← d h]
  step v u e := by
    obtain ⟨_,b,_,rfl⟩ := e
    simp [move,node]
    split <;> simp
  restart v u e h := by
    obtain ⟨_,b,_,rfl⟩ := e
    simp [move,node] at h
    split at h <;> simp_all

theorem obstruction [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : ∀ b, MeasurePreserving (T b) μ μ) (gap : Gap μ (fun b => T b)) (pos : 0 < K) :
    ¬ ∃ u, Ranks (edge T K) u := by
  apply no_ranks_subdivision (T := fun b => T b) h gap (a := fun x => (x,false,0))
    (measurable_id.prodMk measurable_const) pos
  intro x b
  let z (i : ℕ) := if i = K then node (T b x) b 0 else node x b i
  refine ⟨z,by simp [z,Ne.symm pos.ne',node],by simp [z,node],?_⟩
  intro i hi
  simp only [z,ite_eq_right hi.ne]
  exact ⟨hi,b,by by_cases e : i=0 <;> simp [node,e],rfl⟩

def base (x y : X) := ∃ b, y = T b x

theorem contracts {u v : V X} (p : Relation.TransGen (edge T K) u v) :
    Relation.TransGen (base T) u.1 v.1 ∨ (u.1 = v.1 ∧ u.2.2 < v.2.2) := by
  have single {x y : V X} (e : edge T K x y) :
      Relation.TransGen (base T) x.1 y.1 ∨ (x.1 = y.1 ∧ x.2.2 < y.2.2) := by
    obtain ⟨_,b,_,rfl⟩ := e
    unfold move
    split
    · exact .inl (.single ⟨b,rfl⟩)
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  induction p with
  | single e => exact single e
  | tail _ e ih =>
    rcases ih with a|⟨a,h⟩ <;> rcases single e with b|⟨b,k⟩
    · exact .inl (a.trans b)
    · exact .inl (b ▸ a)
    · exact .inl (by rw [a]; exact b)
    · exact .inr ⟨a.trans b,h.trans k⟩

theorem acyclic (a : ∀ x, ¬ Relation.TransGen (base T) x x) (v : V X) :
    ¬ Relation.TransGen (edge T K) v v :=
  fun p => (contracts T K p).elim (a _) fun h => (lt_irrefl _) h.2

theorem counts (pos : 0 < K) (n : ℕ) (x : V X) :
    (walks (edge T K) n x).ncard ≤ 2^((n+K-1)/K) ∧
    (walks (flip (edge T K)) n x).ncard ≤ 2^((n+K-1)/K) :=
  ⟨equation3 (forward T K) pos n x,equation3 (reverse T K) pos n x⟩

#print axioms counts
#print axioms acyclic
#print axioms obstruction

end SubexponentialRanks.Subdivision
