import Paper6.RepairStep
import Paper6.InsertActualSimultaneous

/-! # All divisors at all finite stages (§9.4)

For each pair first obtain a threshold for the separation. Every larger
choice still works. Their finite maximum determines the common last
radius, and hence every row uses exactly the same new marks. -/

noncomputable section
namespace Paper6.Repair.Data
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Flow Flow.Graph Board MarkSetup

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  (a : Data Γ B) (hf : IsFreeAction Γ B)
  {J K : ℕ → Shape Γ} {E U : ℕ → Set B} {w v : ℕ → a.rules.space}
  {n k p : ℕ} {d : ℕ+} {t : ℕ → Test Γ B}

local notation "before" => a.old hf J E n
local notation "afterOne" => a.single hf J E n

omit [Group Γ] in
theorem same_shape (J : ℕ → Shape Γ) (n s : ℕ) (i : ℕ) (hi : i < n+1) :
    (widen J n s i).B = (J i).B := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · rw [widen_old _ _ _ _ h]
  rw [widen_eq]

theorem one_pair [Countable Γ] (hist : a.setup.History J E w t (n+1))
    (st : a.Ready J w before n k d) :
    ∃ r : ℕ, ∀ s ≥ r, a.Ready (widen J n s) w (a.old hf (widen J n s) E (n+1)) (n+1) k d := by
  obtain ⟨f,p,ef,ok,path⟩ := st
  obtain ⟨u,r,good,away,near⟩ := a.repair hf hist f ok path
  let ρ := max r (Greedy.spread a.D J n)
  let m := size J (n+1)
  let l := enlarged J n p
  obtain ⟨l',short⟩ := near ρ l m
  let extra := max (J n).L (2 * (range n).sup fun j => (J j).R)
  refine ⟨2*ρ + max extra (l+l'+2*(m+1)) + 1,?_⟩
  intro s hs
  let K := widen J n s
  have sub : ∀ i < n+1, (K i).B = (J i).B := same_shape J n s
  have pre : ∀ i < n, (K i).B = (J i).B := fun i hi => sub _ (Nat.lt_succ_of_lt hi)
  have sz : size K (n+1) = m := size_eq sub
  have lo : Greedy.spread a.D K n ≤ ρ := by
    rw [Greedy.spread_widen]
    exact le_max_right _ _
  have sep : 2*ρ + l + l' + 2*(m+1) ≤ (K n).R :=
    le_trans (by omega) (widen_bound J n s)
  let pr : C(a.test d,B) := ⟨Prod.fst,continuous_fst⟩
  have om : a.old hf K E n = before := Greedy.marks_widen a.D hf J E n s
  have sm : a.single hf K E n = afterOne := Greedy.single_widen a.D hf J E n s
  have prev := hist.restrict (Nat.le_succ n)
  have empty (b : B) : a.old hf K E n b n = ∅ := by
    rw [om]
    exact Greedy.marks_empty hf prev.data.geo E b n le_rfl
  have old : a.Sol K w (a.old hf K E n) n k d f := by
    rw [om]
    exact a.sol_transfer pre (fun _ _ => rfl) ok
  have one (z : a.test d) (hz : z.1 ∈ E n) :
      (a.net z.1).Solution K (a.single hf K E n z.1) (n+1) k
        (a.copy w k) (a.init.C k) ((k:ℤ)+1) (u z) := by
    rw [sm]
    obtain ⟨valid,loops,div,fit⟩ := good z hz
    refine ⟨valid,loops,div,?_⟩
    intro i hk hi g hg e he
    apply fit _ hk hi g hg e
    unfold Network.Touch hole at he ⊢
    rwa [sub i hi] at he
  have eh := (hist.widen s).data
  have oldP (z : a.test d) : (a.net z.1).short (a.init.C k)
      (protectedAt K (a.old hf K E n z.1) k n) (f z) m l := by
    rw [om,holes_eq pre]
    exact a.longer hf prev path z
  have eM := Greedy.marks_widen a.D hf J E n s
  have eN := Greedy.single_widen a.D hf J E n s
  obtain ⟨g,eg,valid,bound⟩ := a.A.pasteI a.one.symm a.H a.inc a.stay a.D a.init.C hf
    (ws := w) (k := k) (Y := E) eh.geo (eh.clopen n (Nat.lt_succ_self _)) lo sep
    pr (fun _ _ => rfl) f u empty ef old oldP one (by
      intro z hz x hx
      rw [eM,eN,holes_eq pre,holes_eq sub]
      exact away z hz x (lt_of_le_of_lt (le_max_left _ _) hx)) (by
      intro z hz
      rw [eN,holes_eq sub]
      exact short z hz)
  refine ⟨g,max l l',eg,valid,fun z => ?_⟩
  rw [sz]
  exact bound z

end Paper6.Repair.Data
