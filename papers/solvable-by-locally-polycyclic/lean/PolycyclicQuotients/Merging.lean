import PolycyclicQuotients.FirstStep
import PolycyclicQuotients.Descent

/-! # Merging above the quotient `Γ/S 0`

Proposition 29. Stage `i` starts with the charts for the finitely generated group `(gen D i).map π`,
so the number of families differs from stage to stage. The numbers are known in advance, and every
tested pair of stage `i` is joined by a path whose letters lie over the group of stage `i`. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise commutatorElement
open SolvableHyperfinite (Sys Test Ambient Walk Trace BM)
open SolvableHyperfinite.Sys.Merge (Layer includeMoves)
open SolvableHyperfinite.Charts (Kernel)

/-! ### Linked points -/

section Links
variable {Γ X : Type} [Group Γ] {P : Trace Γ X} {M : Subgroup Γ} {a b s : ℕ} {x y z : X}

/-- Joined by `a` steps in `P`, where the product of the letters lies in `M`. -/
def Linked (P : Trace Γ X) (M : Subgroup Γ) (a : ℕ) (x y : X) : Prop := ∃ g ∈ M, Walk P a x g y

theorem linked_refl (x : X) : Linked P M 0 x x := ⟨1,M.one_mem,.nil x⟩

theorem linked_step {g : Γ} (hg : g ∈ M) (h : P x g y) : Linked P M 1 x y := by
  have := Walk.more (.nil x) h
  rw [mul_one] at this
  exact ⟨g,hg,this⟩

theorem Linked.trans (h : Linked P M a x y) (k : Linked P M b y z) : Linked P M (a+b) x z := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨f,hf,k⟩ := k
  exact ⟨f*g,M.mul_mem hf hg,walk_append h k⟩

theorem Linked.mono (idle : ∀ x, P x 1 x) (l : a ≤ b) (h : Linked P M a x y) :
    Linked P M b x y := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le l
  exact h.trans ⟨1,M.one_mem,walk_idle idle c y⟩

theorem linked_path [MeasurableSpace X] {A : Ambient X} {R : Test A}
    (h : ∀ x y, R x y → Linked P M s x y) (a : ℕ) {x y : X} (p : R.path a x y) :
    Linked P M (a*s) x y := by
  induction a generalizing x with
  | zero =>
    rw [Test.path_zero p,Nat.zero_mul]
    exact linked_refl y
  | succ a ih =>
    obtain ⟨z,e,p⟩ := p
    rw [Nat.succ_mul,Nat.add_comm]
    exact (h x z e).trans (ih p)

end Links

/-- Numbers of steps that suffice for `C_i` and for `T_i`. They depend on the numbers of
families only. -/
def size (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (2*k (i+1)+2)*(size k i+1) + 1 + (2*k (i+1)+2)*(size k i+1)

def long (k : ℕ → ℕ) (i : ℕ) : ℕ := (4*k (i+1)+4)*(size k i+1)

variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X}

/-- A pair in `T_i` is joined by a path of `long k i` steps. Its letters lie in `M`, if `M` contains
the short elements and the letters of the earlier marks. -/
theorem linked_target (H : D.Home) {k : ℕ → ℕ} (F : ∀ i, Layer D (k i)) (i : ℕ) {l : ℕ}
    (le : i ≤ l) {M : Subgroup Γ} (short : ∀ g, D.L.len g ≤ i → g ∈ M)
    (letter : ∀ j < i, ∀ x g y, (F j).cert x g y → g ∈ M) {x y : X}
    (t : H.target (fun i => (F i).F) i x y) :
    Linked (includeMoves H l (marked F i)) M (long k i) x y := by
  have idle (x : X) : includeMoves H l (marked F i) x 1 x :=
    Or.inl ⟨.refl D x l,(H.row l).refl x⟩
  have nr (j : ℕ) (h : j ≤ i) (x y : X) (e : H.ball j x y) :
      Linked (includeMoves H l (marked F i)) M 1 x y := by
    obtain ⟨⟨g,e⟩,s⟩ := e
    exact linked_step (short g (e.len.trans h))
      (Or.inl ⟨e.mono (h.trans le),H.mono (h.trans le) s⟩)
  have wd (j : ℕ) (h : j ≤ i) (x y : X) (e : H.cap (fun i => (F i).F) j x y) :
      Linked (includeMoves H l (marked F i)) M (size k j) x y := by
    induction j generalizing x y with
    | zero =>
      rw [show x = y from e]
      exact linked_refl y
    | succ j ih =>
      have st (x y : X) (e : (H.ball j).sum (H.cap (fun i => (F i).F) j) x y) :
          Linked (includeMoves H l (marked F i)) M (size k j+1) x y := by
        rcases e with e|e
        · exact (nr j (by omega) x y e).mono idle (by omega)
        · exact (ih (by omega) x y e).mono idle (by omega)
      obtain ⟨u,v,p,t,q⟩ := e
      refine ((linked_path st _ p).trans ?_).trans (linked_path st _ q)
      rcases t with rfl|⟨r,t⟩
      · exact (linked_refl _).mono idle (Nat.zero_le 1)
      · obtain ⟨g,hg⟩ := (F j).enough r t
        exact linked_step (letter j (by omega) u g v hg) (Or.inr ⟨j,by omega,hg⟩)
  refine linked_path (R := (H.ball i).sum (H.cap (fun i => (F i).F) i)) (fun x y e => ?_) _ t
  rcases e with e|e
  · exact (nr i le_rfl x y e).mono idle (by omega)
  · exact (wd i le_rfl x y e).mono idle (by omega)

/-- **Proposition 29.** Let the factors of the chain `S 0 ≥ S 1 ≥ ⋯ ≥ S n ≥ 1` be tractable, and
let (B) hold on the invariant Borel set `V`. For every finitely generated subgroup of `Γ/S 0` let
there be charts that serve the images of the groups `D.K x` for `x ∈ V`, with one number of indices
for all finite sets of moves. Then `V` is small. -/
theorem small (H : D.Home) {V : X → Prop} (hV : BM V) (inv : D.Inv V) (n : ℕ)
    (S : ℕ → Subgroup Γ) [∀ i, (S i).Normal] (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1))))) (last : Kernel (S n))
    {M : Set (Subgroup (Γ ⧸ S 0) × Subgroup (Γ ⧸ S 0))}
    (ch : ∀ B : Subgroup (Γ ⧸ S 0), Group.FG B → ∃ k, Charts B k M) (hM : ∀ x, V x →
      ((D.K x).map (QuotientGroup.mk' (S 0)),(D.K x).map (QuotientGroup.mk' (S 0))) ∈ M)
    (lifts : ∀ i ≤ n, Lifts H V (QuotientGroup.mk' (S i))) : D.Small V := by
  let π := QuotientGroup.mk' (S 0)
  let Q (i : ℕ) : Subgroup (Γ ⧸ S 0) := (gen D i).map π
  have fg (i : ℕ) : Group.FG (Q i) := by
    have := gen_fg D i
    exact Group.fg_of_surjective (π.subgroupMap_surjective (gen D i))
  choose c hc using fun i => ch (Q i) (fg i)
  let k (i : ℕ) : ℕ := 2^(n+2)*c i
  obtain ⟨F,-,ctl,cov,letter,sep⟩ := descent H hV n S down fac last lifts hM Q c hc
    (fun i => i + long k i) (k := k) fun _ => rfl
  obtain ⟨P,-,Pinv,Psmall,sub⟩ := cov.hull
  have rest : D.Small fun x => V x ∧ ¬ P x := by
    refine H.divide_control (fun i => (F i).F) ctl (fun i j x y dx dy t => ?_)
      fun x hx y e => ⟨0,fun i _ => ?_⟩
    · obtain ⟨g,hg,w⟩ := linked_target H F i (Nat.le_add_right i (long k i)) (M := (Q i).comap π)
        (fun g h => ⟨g,Subgroup.subset_closure h,rfl⟩)
        (fun j h x g y m => Subgroup.map_mono (gen_mono D h.le) (letter j x g y m)) t
      have idle (x : X) : includeMoves H (i+long k i) (marked F i) x 1 x :=
        Or.inl ⟨.refl D x _,(H.row _).refl x⟩
      obtain ⟨g,hg,w⟩ := Linked.mono idle (Nat.le_add_left (long k i) i) ⟨g,hg,w⟩
      exact sep i j x g y dx dy hg w
    · by_contra no
      exact hx.2 (Pinv e.rev (sub y ⟨inv e hx.1,i,no⟩))
  refine (Psmall.or rest).sub fun x hx => ?_
  by_cases h : P x
  · exact Or.inl h
  · exact Or.inr ⟨hx,h⟩

end PolycyclicQuotients
