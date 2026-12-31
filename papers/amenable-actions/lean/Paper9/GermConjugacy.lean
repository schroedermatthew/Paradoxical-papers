import Paper9.GermCommon

/-! Proposition 7(b). Two full systems on the same relation
coincide after transporting them into a common system. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X}
    {A B T : Atlas E univ} {a : H X}

theorem Compatible.iff (ha : Compatible A T a) (full : A.Full) (f : H X) (x : X) :
    A.has f (a x) ↔ T.has (adjust a f) x := by
  refine ⟨ha.2.2,fun h => ?_⟩
  have e : E.r (a x) (f (a x)) := by
    have q := E.eqv.trans (E.eqv.symm (ha.1 x))
      (E.eqv.trans (T.ends h).2.2 (ha.1 (adjust a f x)))
    simpa [adjust] using q
  obtain ⟨g,hg,eq⟩ := full _ (mem_univ _) _ (mem_univ _) e
  have u := T.unique (ha.2.2 hg) h (by simp [adjust,eq])
  apply A.germ hg
  have v : ∀ᶠ z in 𝓝 (a.symm (a x)), adjust a g z = adjust a f z := by
    rw [a.symm_apply_apply]
    exact u
  filter_upwards [a.symm.continuous.continuousAt.eventually v] with y hy
  simpa [adjust] using hy

theorem conjugacy_of_common (c : Common E univ) (ha : A.Full) (hb : B.Full) :
    ∃ σ : H X, (∀ x, E.r x (σ x)) ∧
      ∀ (f : H X) (x : X), A.has f x ↔ B.has (adjust σ.symm f) (σ x) := by
  obtain ⟨T,_,h⟩ := c (fun i : Bool => if i then B else A)
  obtain ⟨a,ca⟩ := h false
  obtain ⟨b,cb⟩ := h true
  change Compatible A T a at ca
  change Compatible B T b at cb
  let σ := a.symm.trans b
  refine ⟨σ,fun x => E.eqv.trans (move_inverse ca.1 x) (cb.1 (a.symm x)),?_⟩
  intro f x
  have left := ca.iff ha f (a.symm x)
  rw [a.apply_symm_apply x] at left
  have right := cb.iff hb (adjust σ.symm f) (a.symm x)
  have eq : adjust b (adjust σ.symm f) = adjust a f := by
    ext y
    simp [σ,adjust]
  rw [eq] at right
  exact left.trans right.symm

theorem conjugacy [T2Space X] [LocallyCompactSpace X] [E.Proper] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] (ha : A.Full) (hb : B.Full) :
    ∃ σ : H X, (∀ x, E.r x (σ x)) ∧
      ∀ (f : H X) (x : X), A.has f x ↔ B.has (adjust σ.symm f) (σ x) :=
  conjugacy_of_common (common E isClopen_univ) ha hb

end Paper9.Germ
