import SparseErrors.Trial
import SparseErrors.Lift

/-! # §2. Fix site labels one color at a time -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Experiment
open Accounting
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] {b : ℕ}
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- A test restricted to a Borel set of centers. -/
def masked (A : Set X) (F : X → (X → P) → Prop) (x : X) (v : X → P) := x ∈ A ∧ F x v

theorem one_color {R : Finset G} (one : 1 ∈ R) {A : Set X} (ma : MeasurableSet A)
    {u : X → Fin b} (mu : Measurable u)
    (uniq : ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x)
    {F : X → (X → P) → Prop} (mf : ∀ v, Measurable v → Measurable fun x => F x v)
    (loc : ∀ x ∈ A, ∀ v w, (∀ g ∈ R, v (g • x) = w (g • x)) → (F x v ↔ F x w))
    (n : ℕ) (hn : n < b) {v : X → P} (mv : Measurable v) :
    ∃ w : X → P, Measurable w ∧ ∃ W : Approximation X (R⁻¹ * R), ∀ x,
      total W (rate (masked A F) u (n+1) w) x ≤ total W (rate (masked A F) u n v) x := by
  have mt : Measurable fun z => (u z).val :=
    (measurable_of_countable (fun i : Fin b => i.val)).comp mu
  have unique (x) (a b : ↥R) (e : (u (a.val • x)).val = (u (b.val • x)).val) :
      a.val • x = b.val • x := uniq x a b (Fin.ext e)
  let W := Priority.classes R one A ma _ mt unique n
  let q (p : P) := rate (masked A F) u (n+1) (update u n v (fun _ => p))
  have good (p) : Good (q p) := rate_good (fun l ml => ma.mem.and (mf l ml))
    mu _ (measurable_update mu _ mv measurable_const)
  obtain ⟨c,mc,same,dec⟩ := minimize W _ q good (average (masked A F) u n hn v)
  obtain ⟨l,ml,reads⟩ := at_sites R one A ma _ mt unique n c mc same
  refine ⟨update u n v l,measurable_update mu _ mv ml,W,?_⟩
  have eq : rate (masked A F) u (n+1) (update u n v l) = fun x => q (c x) x := by
    funext x
    apply congrArg mean
    funext s
    apply congrArg bit
    apply propext
    apply and_congr_right
    intro hx
    apply loc x hx
    intro g hg
    by_cases col : (u (g • x)).val = n
    · simp [mix,update,col,reads x hx g hg col]
    simp [mix,update,col]
  rw [eq]
  exact dec

/-- The current labeling and every earlier load are retained. The induction
is over colors and never conditions on a random labeling of the entire space. -/
theorem successive {R : Finset G} (one : 1 ∈ R) {A : Set X} (ma : MeasurableSet A)
    {u : X → Fin b} (mu : Measurable u)
    (uniq : ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x)
    {F : X → (X → P) → Prop} (mf : ∀ v, Measurable v → Measurable fun x => F x v)
    (loc : ∀ x ∈ A, ∀ v w, (∀ g ∈ R, v (g • x) = w (g • x)) → (F x v ↔ F x w))
    (n : ℕ) (hn : n ≤ b) :
    ∃ v : X → P, Measurable v ∧
      ∃ p : ℕ → X → ℝ, (∀ i, Good (p i)) ∧ (∀ i x, 0 ≤ p i x) ∧
        (∀ x, p 0 x = mean (fun w : Fin b → P => bit (masked A F x (w ∘ u)))) ∧
        p n = rate (masked A F) u n v ∧
        ∀ i, i < n → ∃ W : Approximation X (R⁻¹ * R), ∀ x, total W (p (i+1)) x ≤ total W (p i) x := by
  have reg : ∀ v, Measurable v → Measurable fun x => masked A F x v :=
    fun v mv => ma.mem.and (mf v mv)
  induction n with
  | zero =>
    let v := fun _ : X => Classical.arbitrary P
    exact ⟨v,measurable_const,fun _ => rate (masked A F) u 0 v,
      fun _ => rate_good reg mu _ measurable_const,fun _ => rate_nonneg _ _ _ v,
      start _ _ v,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨v,mv,p,g,nn,fst,endp,steps⟩ := ih (by omega)
    obtain ⟨w,mw,W,dec⟩ := one_color one ma mu uniq mf loc k hn mv
    let new := rate (masked A F) u (k+1) w
    let p' (i : ℕ) := if i = k+1 then new else p i
    have old (i) (h : i ≤ k) : p' i = p i := ite_eq_right (by omega)
    have fresh : p' (k+1) = new := ite_eq_left rfl
    refine ⟨w,mw,p',?_,?_,?_,fresh,?_⟩
    · intro i
      unfold p'
      split
      · exact rate_good reg mu _ mw
      exact g i
    · intro i
      unfold p'
      split
      · exact rate_nonneg _ _ _ w
      exact nn i
    · rw [old _ (Nat.zero_le k)]
      exact fst
    · intro i h
      rw [old i (by omega)]
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|lt
      · rw [fresh,endp]
        exact ⟨W,dec⟩
      rw [old _ lt]
      exact steps i lt

end Experiment
end SparseErrors
