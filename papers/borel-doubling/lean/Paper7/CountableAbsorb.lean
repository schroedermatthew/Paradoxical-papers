import Paper7.Spare

/-! # Paper 7 §3.6. Absorbing a countable family of spare copies

Shift the image of each indexed copy forward one place, leaving its
complement fixed. The index-zero copy is then disjoint from the shifted
image. No uniform finite bound on the group moves is required.
-/

open Function Set

namespace Paper7.Unrestricted
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]

theorem absorb (S : Set X) (hS : MeasurableSet S) (f : X × ℕ → X) (mf : Measurable f)
    (inj : Set.InjOn f {p | p.1 ∈ S}) (step : ∀ p : X × ℕ, ∃ g : G, g • p.1 = f p) :
    ∃ u v : X → X, Measurable u ∧ Measurable v ∧ Injective u ∧ Set.InjOn v S ∧
      (∀ x y, y ∈ S → u x ≠ v y) ∧
      (∀ x, ∃ g : G, g • x = u x) ∧ (∀ x, ∃ g : G, g • x = v x) ∧
      (∀ y, y ∈ range u ∨ y ∈ v '' S) := by
  let A : Set (X × ℕ) := {p | p.1 ∈ S}
  have ma : MeasurableSet A := measurable_fst hS
  let : StandardBorelSpace A := ma.standardBorel
  let e : A → X := fun a => f a.val
  have he : MeasurableEmbedding e := by
    apply (show Measurable e from mf.comp measurable_subtypeVal).measurableEmbedding
    exact fun a b h => Subtype.ext (inj a.property b.property h)
  let next (a : A) : A := ⟨(a.val.1,a.val.2.succ),a.property⟩
  have mn : Measurable (e ∘ next) := by
    have m : Measurable (fun p : X × ℕ => (p.1,p.2.succ)) :=
      measurable_fst.prodMk ((measurable_of_countable Nat.succ).comp measurable_snd)
    exact mf.comp (m.comp measurable_subtypeVal)
  have ni : Injective next := by
    intro a b h
    have eq : (a.val.1,a.val.2.succ) = (b.val.1,b.val.2.succ) := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Prod.mk.inj eq).1 (Nat.succ.inj (Prod.mk.inj eq).2))
  let u := Function.extend e (e ∘ next) id
  let v := fun x => f (x,0)
  have shift (a : A) : u (e a) = e (next a) := he.injective.extend_apply _ _ _
  have stay (x : X) (hx : x ∉ range e) : u x = x := Function.extend_apply' _ _ _ hx
  have inside (x : X) : u x ∈ range e ↔ x ∈ range e := by
    constructor
    · intro h
      by_contra hx
      rw [stay x hx] at h
      exact hx h
    · rintro ⟨a,rfl⟩
      exact ⟨next a,(shift a).symm⟩
  refine ⟨u,v,he.measurable_extend mn measurable_id,mf.comp (measurable_id.prodMk measurable_const),
    ?_,?_,?_,?_,fun x => step (x,0),?_⟩
  · intro x y h
    have eq : x ∈ range e ↔ y ∈ range e := by rw [← inside x,h,inside y]
    by_cases hx : x ∈ range e
    · obtain ⟨b,rfl⟩ := eq.mp hx
      obtain ⟨a,rfl⟩ := hx
      rw [shift,shift] at h
      exact congrArg e (ni (he.injective h))
    · rw [stay x hx,stay y (mt eq.mpr hx)] at h
      exact h
  · intro x hx y hy h
    have eq : (x,(0:ℕ)) = (y,0) := inj hx hy h
    exact congrArg Prod.fst eq
  · intro x y hy h
    have hx : x ∈ range e := (inside x).mp ⟨⟨(y,0),hy⟩,h.symm⟩
    obtain ⟨a,rfl⟩ := hx
    rw [shift] at h
    have eq : next a = (⟨(y,0),hy⟩ : A) := he.injective h
    exact Nat.succ_ne_zero a.val.2 (congrArg (fun b : A => b.val.2) eq)
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨a,rfl⟩ := hx
      obtain ⟨g,hg⟩ := step a.val
      obtain ⟨k,hk⟩ := step (next a).val
      refine ⟨k * g⁻¹,?_⟩
      rw [shift,mul_smul]
      change k • g⁻¹ • f a.val = f (next a).val
      rw [← hg,inv_smul_smul]
      exact hk
    · exact ⟨1,(one_smul G x).trans (stay x hx).symm⟩
  · intro y
    by_cases hy : y ∈ range e
    · obtain ⟨⟨⟨x,j⟩,hx⟩,rfl⟩ := hy
      cases j with
      | zero => exact .inr ⟨x,hx,rfl⟩
      | succ j => exact .inl ⟨_,shift ⟨(x,j),hx⟩⟩
    · exact .inl ⟨_,stay y hy⟩

end Paper7.Unrestricted
