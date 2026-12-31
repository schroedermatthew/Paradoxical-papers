import SubexponentialRanks.Positive

/-! # §5.1. Names for points of the component and finite certificates for prefix counts -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

abbrev Code := List (List Bool)
abbrev Q := Bool × ℕ
def dir {X : Type} (R : X → X → Prop) (q : Q) := if q.1 then R else flip R

variable {X : Type} {R : X → X → Prop}

theorem finite [MeasurableSpace X] (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (q) : LocallyFinite (dir R q) := by
  unfold dir
  split <;> assumption

def Adj (R : X → X → Prop) (x y : X) := R x y ∨ R y x

structure Names [MeasurableSpace X] (R : X → X → Prop) where
  pt : Code → X → X
  borel : ∀ j, Measurable (pt j)
  root : ∀ x, pt [] x = x
  hit : ∀ i x y q, dir R q (pt i x) y → ∃ j, pt j x = y
  link : ∀ i j x, Relation.ReflTransGen (Adj R) (pt i x) (pt j x)

theorem names [MeasurableSpace X] [StandardBorelSpace X] (G : LocallyFinite R)
    (F : LocallyFinite (flip R)) : Nonempty (Names R) := by
  have m : Measurable fun z : X × X => Adj R z.1 z.2 := G.test.or F.test
  have l (x) : {y | Adj R x y}.Finite := (G.finite x).union (F.finite x)
  obtain ⟨D,b,c,u⟩ := Paper1.exists_partial_functions m.setOf l
  let g i := Paper1.swapAlong (D i)
  let p (k : Code) (x : X) := k.foldr (fun i y => g i y) x
  have path (k : Code) (x) : Relation.ReflTransGen (Adj R) x (p k x) := by
    induction k with
    | nil => exact .refl
    | cons i k ih =>
      change Relation.ReflTransGen (Adj R) x (g i (p k x))
      by_cases e : ∃ y, (p k x,y) ∈ D i
      · obtain ⟨y,hy⟩ := e
        have h : (p k x,y) ∈ ⋃ i, D i := mem_iUnion.mpr ⟨i,hy⟩
        rw [c] at h
        rw [show g i (p k x) = y from Paper1.swapAlong_eq (u i) hy]
        exact ih.tail h
      rw [show g i (p k x) = p k x from Paper1.swapAlong_of_not e]
      exact ih
  refine ⟨p,?_,fun x => rfl,?_,?_⟩
  · intro k
    induction k with
    | nil => exact measurable_id
    | cons i k ih => exact (Paper1.measurable_swapAlong (b i) (u i)).comp ih
  · intro i x y q h
    have e : (p i x,y) ∈ ⋃ i, D i := by
      rw [c]
      change Adj R (p i x) y
      unfold dir at h
      split at h
      · exact .inl h
      exact .inr h
    obtain ⟨j,hj⟩ := mem_iUnion.mp e
    exact ⟨j::i,Paper1.swapAlong_eq (u j) hj⟩
  intro i j x
  have : Std.Symm (Adj R) := ⟨fun _ _ h => h.symm⟩
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (path i x)).trans (path j x)

variable {A : Set X} {w : X → ℕ} {i n : ℕ} {x : X}

theorem realize {v : Fin (n+1) → X} (s : v 0 = x)
    (e : ∀ j : Fin n, R (v j.castSucc) (v j.succ))
    (l : ∀ j, v j ∈ Branch.Live R A w i) :
    v ∈ prefixes R A w i n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z,a,b,c⟩ := l 0
    exact ⟨z,a.trans s,b,c,fun j => by rw [show j = 0 by omega]; exact a.symm⟩
  | succ n ih =>
    obtain ⟨z,t,r,a,k⟩ := ih (v := fun j => v j.succ) rfl (fun j => e j.succ) (fun j => l j.succ)
    refine ⟨fun j => Nat.casesOn j x z,rfl,?_,?_,?_⟩
    · rintro (_|j)
      · change R x (z 0)
        rw [t,← s]
        exact e 0
      exact r j
    · rintro (_|j)
      · exact s ▸ Branch.start (l 0)
      exact a j
    intro j
    exact Fin.cases s (fun h => k h) j

theorem code [MeasurableSpace X] (p : Names R) {u : Code} {q} {v : Fin (n+1) → X}
    (h : v ∈ prefixes (dir R q) A w i n (p.pt u x)) :
    ∃ g : Fin (n+1) → Code, (∀ j, p.pt (g j) x = v j) ∧ v 0 = p.pt u x ∧
    (∀ j : Fin n, dir R q (v j.castSucc) (v j.succ)) ∧
    ∀ j, v j ∈ Branch.Live (dir R q) A w i := by
  obtain ⟨z,t,r,a,k⟩ := h
  have yes (m) : ∃ j, p.pt j x = z m := by
    induction m with
    | zero => exact ⟨u,t.symm⟩
    | succ m ih =>
      obtain ⟨j,hj⟩ := ih
      exact p.hit j x _ q (hj.symm ▸ r m)
  choose g e using yes
  refine ⟨fun j => g j.val,fun j => (e _).trans (k j).symm,(k 0).trans t,?_,?_⟩
  · intro j
    rw [k,k]
    exact r j.val
  intro j
  exact ⟨fun t => z (j.val+t),(k j).symm,fun t => r (j.val+t),fun t => a _⟩

end Removal
end SubexponentialRanks
