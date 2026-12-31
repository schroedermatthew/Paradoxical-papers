import Paper6.LiftActualTest

/-! # Active roots in the finite-stage forest (§10.3)

A fixed tree has infinitely many vertices, whereas each protected
component of a finite stage is contained in a single finite shape.
One translate therefore works for all copies and layers. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h N : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B}
  (u : Chosen (setupII A d q D big room) J E w t N)
  (hist : (setupII A d q D big room).History J E w t N)

theorem positive_injective : Function.Injective (fun a : ℕ => d.pos 0 ^ a) := by
  let len : FreeGroup (Index m) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  intro a b e
  have p : d.map ((FreeGroup.of 0)^a) = d.map ((FreeGroup.of 0)^b) := by
    rw [map_pow,map_pow]
    exact e
  have l := congrArg (fun x => (len x).toAdd) (d.inj p)
  simpa [len] using l

include hist in
theorem active_root [Nonempty B] : ∃ y : B, ∀ k, y ∉ u.region k := by
  let H := setupII A d q D big room
  let x : B := Classical.arbitrary B
  let G := H.G (u.base x)
  have bound := (protected14 hist.data.geo (u.sep x) (H.he (u.base x))
    (holes (movesII A d q D big room) hist (fun i _ => (u.valid x).adm i)) 0).2.2
  have ext : ∃ v, v ∉ protectedAt J (u.mark x) 0 N := by
    by_contra! all
    obtain ⟨T,_,sub⟩ := bound 1 (all 1)
    let a := d.pos 0
    have step (v : Γ) : G.mult v (v*a) ≠ 0 := by
      have mem : a ∈ d.S := d.mem (0,true)
      simp [G,H,setupII,EdgeCounts.combine,fixedCounts,mem]
    have walk (i : ℕ) : Relation.ReflTransGen
        (fun v w => G.mult v w ≠ 0 ∧ w ∈ protectedAt J (u.mark x) 0 N) 1 (a ^ i) := by
      induction i with
      | zero => rw [pow_zero]
      | succ i ih => rw [pow_succ]; exact ih.tail ⟨step _,all _⟩
    exact (Set.infinite_range_of_injective (positive_injective d))
      (T.finite_toSet.subset (Set.range_subset_iff.mpr fun i => sub _ (walk i)))
  obtain ⟨v,hv⟩ := ext
  refine ⟨v⁻¹ • x,fun k hk => hv ?_⟩
  have e := (u.sites k x v).mp hk
  rw [EdgeValues.finite_union (u.empty x)] at e
  obtain ⟨i,_,hi,p,hp,e⟩ := e
  exact ⟨i,Nat.zero_le _,hi,p,hp,e⟩

end Paper6.Lift
