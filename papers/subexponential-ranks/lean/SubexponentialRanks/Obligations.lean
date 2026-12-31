import SubexponentialRanks.Names

/-! # §5.2. Requests that maintain positive growth in a single common subset

A displayed point requests a positive rate at a cap, for each task. Each
rate requests lists of different prefixes at arbitrarily large lengths.
Each vertex of a listed prefix requests a continuation, one edge at a time.
Only the displayed points are needed in the final subset. -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

abbrev Atom := Code ⊕ (Code × Q × ℕ × Option ℕ)
def showPt (u : Code) : Atom := .inl u
def live (u : Code) (q : Q) (i : ℕ) : Atom := .inr (u,q,i,none)
def many (u : Code) (q : Q) (i k : ℕ) : Atom := .inr (u,q,i,some k)
def task := (exists_surjective_nat Q).choose
theorem onto : Function.Surjective task := (exists_surjective_nat Q).choose_spec

variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    (p : Names R) (w : ℕ → X → ℕ)

def answers (u : Code) (q : Q) (i k m : ℕ) (U : Finset Atom) (x : X) : Prop :=
  ∃ n, m ≤ n ∧ ∃ h : ℕ, 1 / ((k:ℝ)+1) ≤ rate n h ∧
  ∃ g : Fin h → Fin (n+1) → Code,
    (∀ a b, (∀ j, p.pt (g a j) x = p.pt (g b j) x) → a = b) ∧
    ∀ a, p.pt (g a 0) x = p.pt u x ∧
      (∀ j : Fin n, dir R q (p.pt (g a j.castSucc) x) (p.pt (g a j.succ) x)) ∧
      ∀ j, live (g a j) q i ∈ U

def rule : Atom → ℕ → Finset Atom → X → Prop
  | .inl u, m, U, _ => ∃ i k, 0 < i ∧ many u (task m) i k ∈ U
  | .inr (u,q,i,none), _, U, x =>
    showPt u ∈ U ∧ w q.2 (p.pt u x) ≤ i ∧
    ∃ v, live v q i ∈ U ∧ dir R q (p.pt u x) (p.pt v x)
  | .inr (u,q,i,some k), m, U, x => answers p u q i k m U x

theorem measurable_rule [StandardBorelSpace X] (G : LocallyFinite R)
    (F : LocallyFinite (flip R)) (mw : ∀ i, Measurable (w i))
    (a m U) : Measurable (rule p w a m U) := by
  rcases a with u | ⟨u,q,i,_|k⟩
  · exact measurable_const
  · exact measurable_const.and ((measurableSet_le ((mw _).comp (p.borel u))
      measurable_const).mem.and (Measurable.exists fun v =>
        measurable_const.and ((finite G F q).test.comp ((p.borel u).prodMk (p.borel v)))))
  change Measurable fun x => answers p u q i k m U x
  unfold answers
  refine Measurable.exists fun n => measurable_const.and (Measurable.exists fun h =>
    measurable_const.and (Measurable.exists fun g => Measurable.and ?_ ?_))
  · exact Measurable.forall fun a => Measurable.forall fun b => (Measurable.forall fun j =>
      (p.borel (g a j)).eq (p.borel (g b j))).imp measurable_const
  · exact Measurable.forall fun a => ((p.borel _).eq (p.borel _)).and
      ((Measurable.forall fun j => (finite G F q).test.comp
        ((p.borel _).prodMk (p.borel _))).and measurable_const)

def holds (A : Set X) (x : X) : Atom → Prop
  | .inl u => p.pt u x ∈ A
  | .inr (u,q,i,none) => p.pt u x ∈ Branch.Live (dir R q) A (w q.2) i
  | .inr (u,q,i,some k) => Bad (dir R q) A (w q.2) (p.pt u x) i k

theorem list_answers (G : LocallyFinite R) (F : LocallyFinite (flip R))
    {u : Code} {q : Q} {i k : ℕ} {A : Set X} {x : X}
    (h : Bad (dir R q) A (w q.2) (p.pt u x) i k) (m : ℕ) :
    ∃ U, answers p u q i k m U x ∧ ∀ y ∈ U, holds p w A x y := by
  obtain ⟨n,t,l⟩ := h.2 m
  let T := prefixes (dir R q) A (w q.2) i n (p.pt u x)
  let := (prefixes_finite (finite G F q) A (w q.2) i n (p.pt u x)).fintype
  let e : Fin T.ncard ≃ ↥T := (Fintype.equivFinOfCardEq (α := ↥T)
    (show Fintype.card ↥T = T.ncard by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])).symm
  have z (a) := code p (e a).prop
  choose g hg using z
  let v (a : Fin T.ncard × Fin (n+1)) := live (g a.1 a.2) q i
  let U := Finset.univ.image v
  refine ⟨U,⟨n,t,T.ncard,l,g,?_,?_⟩,?_⟩
  · intro a b he
    apply e.injective
    exact Subtype.ext (funext fun j => ((hg a).1 j).symm.trans ((he j).trans ((hg b).1 j)))
  · intro a
    refine ⟨((hg a).1 0).trans (hg a).2.1,?_,fun j =>
      Finset.mem_image_of_mem v (Finset.mem_univ (a,j))⟩
    intro j
    rw [(hg a).1,(hg a).1]
    exact (hg a).2.2.1 j
  intro y hy
  obtain ⟨⟨a,j⟩,_,rfl⟩ := Finset.mem_image.mp hy
  change p.pt (g a j) x ∈ Branch.Live (dir R q) A (w q.2) i
  rw [(hg a).1]
  exact (hg a).2.2.2 j

end Removal
end SubexponentialRanks
