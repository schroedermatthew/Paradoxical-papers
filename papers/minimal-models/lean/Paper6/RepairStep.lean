import Paper6.RepairSeed
import Paper6.MarkActualGreedyPrefix
import Paper6.MarkActualGreedyValid

/-! # The Case I prefix and a single insertion (§§9.3–9.4) -/

noncomputable section
namespace Paper6.Repair.Data
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Flow Flow.Graph Board MarkSetup

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  (a : Data Γ B) (hf : IsFreeAction Γ B)
  {J K : ℕ → Shape Γ} {E U : ℕ → Set B} {w v : ℕ → a.rules.space}
  {n k p : ℕ} {d : ℕ+} {t : ℕ → Test Γ B}

abbrev old (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) :=
  Greedy.marks a.D hf J E n

abbrev single (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) :=
  Greedy.single a.D hf J E n

def Stage (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → a.rules.space) (n : ℕ) :=
  ∀ k < n, ∀ d : ℕ+, d.val ∣ k+1 → a.Ready J w (a.old hf J E n) n k d

omit [Group Γ] in
theorem size_eq (h : ∀ j < n, (K j).B = (J j).B) : size K n = size J n := by
  unfold size
  congr 1
  exact Finset.sup_congr rfl fun j hj => congrArg Finset.card (h j (mem_range.mp hj))

theorem holes_eq (h : ∀ j < n, (K j).B = (J j).B) (M : ℕ → Set Γ) :
    protectedAt K M k n = protectedAt J M k n := by
  ext x
  unfold protectedAt
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi =>
    exists_congr fun g => and_congr_right fun _ => by rw [hole,hole,h i hi]

omit [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] in
theorem sol_transfer (h : ∀ j < n, (K j).B = (J j).B) (l : ∀ j < n, v j = w j)
    {M : B → ℕ → Set Γ} {f : a.map d} (ok : a.Sol J w M n k d f) :
    a.Sol K v M n k d f := by
  intro z
  obtain ⟨valid,loops,div,fit⟩ := ok z
  refine ⟨valid,loops,div,?_⟩
  intro i ki hi g hg e ht
  have t' : (a.net z.1).Touch J g i e := by
    unfold Network.Touch hole at ht ⊢
    rwa [h i hi] at ht
  have eq : a.copy v k i g e = a.copy w k i g e := by
    unfold copy copyI
    rw [l i hi]
  exact (fit _ ki hi g hg e t').trans eq.symm

theorem transfer (h : ∀ j < n, K j = J j) (r : ∀ j < n, U j = E j)
    (l : ∀ j < n, v j = w j) (st : a.Stage hf J E w n) : a.Stage hf K U v n := by
  have sub (i) (hi : i < n) := congrArg Shape.B (h i hi)
  intro k hk d hd
  obtain ⟨f,p,ef,ok,path⟩ := st k hk d hd
  unfold old
  rw [Greedy.marks_eq a.D hf h r]
  refine ⟨f,p,ef,a.sol_transfer sub l ok,fun z => ?_⟩
  rw [holes_eq sub,size_eq sub]
  exact path z

theorem at_step (st : a.Stage hf J E w n) (hk : k < n+1) (hd : d.val ∣ k+1) :
    a.Ready J w (a.old hf J E n) n k d := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|e
  · exact st _ h _ hd
  subst k
  exact a.enter J w _ n _ hd

def enlarged (J : ℕ → Shape Γ) (n p : ℕ) := p * (size J (n+1) + 1)

/-- (21) changes the distance threshold to the one for the next stage. -/
theorem longer (hist : a.setup.History J E w t n)
    {f : a.map d} (path : a.Paths J (a.old hf J E n) n k d f p) :
    ∀ z, (a.net z.1).short (a.init.C k) (protectedAt J (a.old hf J E n z.1) k n)
      (f z) (size J (n+1)) (enlarged J n p) := by
  intro z
  have sep := (Greedy.marks_valid hf hist.data.geo hist.data.lists z.1).2.2.1
  have sm := Network.small_marks hist.data.geo sep
    (a.A.length_le a.one.symm a.H a.inc a.stay a.D z.1) k
  have esc := a.A.escapes a.S a.one.symm a.H a.inc a.stay z.1
    (by have := a.big; omega)
  have one := a.A.oneEnd a.S a.one.symm a.H a.inc a.stay z.1 a.one a.gen
  exact ((a.net z.1).equation21 _ _ _ _ _ sm esc one (path z)).2 _

local notation "older" => a.old hf J E n
local notation "singleM" => a.single hf J E n

theorem repair [Countable Γ] (hist : a.setup.History J E w t (n+1))
    (f : a.map d) (ok : a.Sol J w older n k d f) (path : a.Paths J older n k d f p) :
    let Q := fun z : a.test d => protectedAt J (singleM z.1) k (n+1)
    ∃ (u : a.map d) (r : ℕ),
      (∀ z, z.1 ∈ E n → (a.net z.1).Solution J (singleM z.1) (n+1)
        k (a.copy w k) (a.init.C k) ((k:ℤ)+1) (u z)) ∧
      (∀ z, z.1 ∈ E n → ∀ x, r < a.D.d x 1 → (a.net z.1).agree
        (protectedAt J (older z.1) k n) (Q z) (f z) (u z) x) ∧
      ∀ ρ p' m : ℕ, ∃ l, ∀ z, z.1 ∈ E n → ∀ x ∉ Q z,
        a.D.d x 1 ≤ ρ + p' + (m+1) → ∀ y ∉ Q z, Reach (a.net z.1).adj (m+1) x y →
          Reach ((a.net z.1).free (a.init.C k) (Q z) (u z)) l x y := by
  let pre := (hist.restrict (Nat.le_succ n)).data
  let F := (a.D.finite 1 (Greedy.spread a.D J n)).toFinset
  exact a.A.singleI a.one.symm a.H a.inc a.stay a.D a.init.C hist a.one a.gen
    a.margin (a.init.cap k) ⟨Prod.fst,continuous_fst⟩ (M := older) (N := singleM) (F := F)
    (fun b => (Greedy.marks_valid hf pre.geo pre.lists b).2.2.1)
    (fun b => Greedy.marks_empty hf pre.geo E b _ le_rfl)
    (fun _ hb => (Greedy.single_valid hf hist.data.geo hist.data.lists hb).1)
    (fun _ hb => (Greedy.single_valid hf hist.data.geo hist.data.lists hb).2.2.1)
    (Greedy.single_clopen hf hist.data.geo hist.data.clopen)
    (fun b _ i _ g hg => (Greedy.single_far hf hist.data.geo E b g
      (lt_of_not_ge fun le => hg ((Set.Finite.mem_toFinset _).mpr le)) i).symm)
    f ok path

end Paper6.Repair.Data
