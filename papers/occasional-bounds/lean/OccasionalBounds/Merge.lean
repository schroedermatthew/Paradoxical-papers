import OccasionalBounds.Stage

/-! # §3, equation (2). Merge old classes with a common parameter test -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X} {n : ℕ}

/-- The partition family depends on the prefix class. Its index is the fresh digit. -/
structure Menu (E : Setoid X) (n : ℕ) where
  Q : Seq → ℕ → Part X
  sub : ∀ v t x y, (Q v t).r x y → E.r x y
  same : ∀ v w, J n v w → Q v = Q w
  early : ∀ v m, n ≤ m → ∀ u, Q (paste m v u) = Q v

namespace Stage
variable {S : Stage E n} (P : S.Pick) (M : Menu E n)

def joins (x y : X × Seq) := J n x.2 y.2 ∧ (M.Q x.2 (x.2 n)).r (P.p x) (P.p y)

theorem menu_eq {x y : X × Seq} (h : joins P M x y) :
    M.Q x.2 (x.2 n) = M.Q y.2 (y.2 n) := by rw [M.same _ _ h.1,h.1.tail le_rfl]

theorem equivalence : Equivalence (joins P M) := by
  refine ⟨fun x => ⟨J.refl _ _,(M.Q _ _).refl _⟩,?_,?_⟩
  · intro x y h
    refine ⟨h.1.symm,?_⟩
    rw [← menu_eq P M h]
    exact (M.Q _ _).symm h.2
  · intro x y z h g
    refine ⟨h.1.trans g.1,(M.Q _ _).trans h.2 ?_⟩
    rw [menu_eq P M h]
    exact g.2

theorem keep (x y) (h : S.F.r x y) : joins P M x y := by
  refine ⟨S.param _ _ h,?_⟩
  rw [P.same _ _ h]

theorem finite (x : X × Seq) : {y | joins P M x y}.Finite := by
  let A := {a | (M.Q x.2 (x.2 n)).r (P.p x) a}
  let B := {w | J n x.2 w}
  have h : (A ×ˢ B).Finite := ((M.Q _ _).fin _).prod (J.finite _ _)
  refine (h.biUnion fun z _ => S.F.fin z).subset ?_
  intro y hy
  obtain ⟨w,hw⟩ := P.hit y
  exact mem_biUnion ⟨hy.2,hy.1.trans (S.param _ _ hw)⟩ (S.F.symm hw)

theorem borel : Measurable fun z : (X × Seq) × (X × Seq) => joins P M z.1 z.2 := by
  refine ((J.test n).comp (measurable_fst.snd.prodMk measurable_snd.snd)).and ?_
  let cut (s : Fin n → ℕ) := pad ⟨n,s⟩
  have e (x y : X × Seq) : (M.Q x.2 (x.2 n)).r (P.p x) (P.p y) ↔
      ∃ (s : Fin n → ℕ) (t : ℕ), (∀ i : Fin n, x.2 i = s i) ∧ x.2 n = t ∧
        (M.Q (cut s) t).r (P.p x) (P.p y) := by
    have same (s : Fin n → ℕ) (hs : ∀ i : Fin n, x.2 i = s i) : M.Q (cut s) = M.Q x.2 := by
      have a : cut s = paste n x.2 (fun _ => 0) := by
        funext i
        by_cases b : i < n
        · simpa [cut,pad,paste,b] using (hs ⟨i,b⟩).symm
        · simp [cut,pad,paste,b]
      rw [a,M.early _ _ le_rfl]
    constructor
    · intro h
      refine ⟨fun i => x.2 i,x.2 n,fun _ => rfl,rfl,?_⟩
      rwa [same _ (fun _ => rfl)]
    · rintro ⟨s,_,hs,rfl,h⟩
      rwa [same _ hs] at h
  simp_rw [e]
  exact Measurable.exists fun s => Measurable.exists fun t =>
    (Measurable.forall fun i : Fin n => ((measurable_pi_apply i.val).comp measurable_fst.snd).eq
      measurable_const).and ((((measurable_pi_apply n).comp measurable_fst.snd).eq
        measurable_const).and ((M.Q (cut s) t).test.comp
          ((P.meas.comp measurable_fst).prodMk (P.meas.comp measurable_snd))))

def merge : Stage E (n+1) where
  F := ⟨⟨joins P M,equivalence P M⟩,borel P M,finite P M⟩
  base x y h := by
    obtain ⟨_,hx⟩ := P.hit x
    obtain ⟨_,hy⟩ := P.hit y
    exact E.trans (S.base _ _ hx) (E.trans (M.sub _ _ _ _ h.2) (E.symm (S.base _ _ hy)))
  param _ _ h := h.1.mono (Nat.le_succ _)
  fresh x y h m hm u := by
    refine ⟨h.1.cut m u,?_⟩
    have a : n ≤ m := by omega
    rw [P.early _ _ a,P.early _ _ a]
    change (M.Q (paste m x.2 u) (paste m x.2 u n)).r _ _
    rw [M.early _ _ a,show paste m x.2 u n = x.2 n from ite_eq_left hm]
    exact h.2

end Stage
end OccasionalBounds
