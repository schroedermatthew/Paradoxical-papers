import Paper7.Spare

/-! # Paper 7, §3.6. Borel thinning to a common output tag

Use tag zero whenever it occurs at unbounded indices, and tag one
otherwise. Starting at index zero, take the first occurrence of the
chosen tag, then restart one position past each selected index.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Unrestricted

variable {X : Type} [MeasurableSpace X]

theorem colors (f : X × ℕ → X × Fin 2) (mf : Measurable f) :
    ∃ (c : X → Fin 2) (e : X × ℕ → ℕ), Measurable c ∧ Measurable e ∧
      (∀ x : X, Function.Injective (fun k : ℕ => e (x,k))) ∧
      ∀ x k, (f (x,e (x,k))).2 = c x := by
  let U := {x : X | ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧ (f (x,j)).2 = 0}
  have mtag (j : ℕ) : Measurable fun x : X => (f (x,j)).2 :=
    mf.snd.comp (measurable_id.prodMk measurable_const)
  have mU : MeasurableSet U := by
    have e : U = ⋂ m : ℕ, ⋃ j : ℕ, ⋃ (_ : m ≤ j), {x | (f (x,j)).2 = 0} := by
      ext x
      simp [U]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => measurableSet_eq_fun (mtag j) measurable_const
  let c := fun x => if x ∈ U then (0 : Fin 2) else 1
  have mc : Measurable c := Measurable.ite mU measurable_const measurable_const
  have hit (p : X × ℕ) : ∃ j : ℕ, p.2 ≤ j ∧ (f (p.1,j)).2 = c p.1 := by
    rcases p with ⟨x,m⟩
    change ∃ j : ℕ, m ≤ j ∧ (f (x,j)).2 = c x
    by_cases h : x ∈ U
    · rw [show c x = 0 from ite_eq_left h]
      exact h m
    · rw [show c x = 1 from ite_eq_right h]
      obtain ⟨r,hr⟩ := not_forall.mp h
      have hn : (f (x,max m r)).2 ≠ 0 := fun eq => hr ⟨_,le_max_right m r,eq⟩
      exact ⟨max m r,le_max_left _ _,by omega⟩
  let first (p) := Nat.find (hit p)
  have ms : Measurable first := by
    apply measurable_find
    intro j
    exact (measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_eq_fun ((mtag j).comp measurable_fst) (mc.comp measurable_fst))
  have spec (x : X) (m : ℕ) :
      m ≤ first (x,m) ∧ (f (x,first (x,m))).2 = c x := Nat.find_spec (hit (x,m))
  let e := fun p : X × ℕ => (fun m => first (p.1,m+1))^[p.2] (first (p.1,0))
  have es (x : X) (k : ℕ) : e (x,k+1) = first (x,e (x,k)+1) :=
    iterate_succ_apply' (fun m => first (x,m+1)) k (first (x,0))
  refine ⟨c,e,mc,?_,?_,?_⟩
  · apply measurable_from_prod_countable_left
    intro k
    induction k with
    | zero => exact ms.comp (measurable_id.prodMk (measurable_const (a := 0)))
    | succ k ih =>
      simp only [es]
      exact ms.comp (measurable_id.prodMk (ih.add_const 1))
  · intro x
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro k
    rw [es]
    exact (spec _ _).1
  · intro x k
    cases k with
    | zero => exact (spec x 0).2
    | succ k => rw [es]; exact (spec _ _).2

end Paper7.Unrestricted
