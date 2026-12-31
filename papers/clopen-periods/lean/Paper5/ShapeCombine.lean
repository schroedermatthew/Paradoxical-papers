import Paper5.ShapeWindow

/-! # Patching the outer marks around widely separated centers -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset Filter Topology

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {n s ρ : ℕ}
  {A B : Z → Set (Mark G)} {a b d : Z → G → SiteData G} {C l : ℝ}

def bits (A : Z → Set (Mark G)) (z : Z) (x : G) (i : ℕ) : Bool := decide ((x,i) ∈ A z)

omit [Group G] [MulAction G Z] [ContinuousConstSMul G Z] in
theorem bits_cont (cl : ∀ p, IsClopen {z | p ∈ A z}) : Continuous (bits A) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro z
  by_cases e : (x,i) ∈ A z
  · apply (continuousAt_const (y := true)).congr
    filter_upwards [(cl (x,i)).isOpen.mem_nhds e] with t ht
    exact (decide_eq_true ht).symm
  · apply (continuousAt_const (y := false)).congr
    filter_upwards [(cl (x,i)).isClosed.isOpen_compl.mem_nhds e] with t ht
    exact (decide_eq_false ht).symm

theorem patch_marks (N : Centers D Z s) (hs : 2*ρ ≤ s)
    (ca : ∀ p, IsClopen {z | p ∈ A z}) (cb : ∀ p, IsClopen {z | p ∈ B z})
    (ea : ∀ (g : G) z x i, (x,i) ∈ A (g • z) ↔ (g⁻¹*x,i) ∈ A z) :
    ∃ V : Z → Set (Mark G), (∀ p, IsClopen {z | p ∈ V z}) ∧
      (∀ (g : G) z x i, (x,i) ∈ V (g • z) ↔ (g⁻¹*x,i) ∈ V z) ∧
      (∀ z (p : Mark G), (∀ i ∈ N.N z, ρ < D.d i p.1) → (p ∈ V z ↔ p ∈ A z)) ∧
      ∀ z, ∀ i ∈ N.N z, ∀ p : Mark G, D.d i p.1 ≤ ρ → (p ∈ V z ↔ p ∈ translated i (B (i⁻¹ • z))) := by
  have eqv (g : G) z x : bits A (g • z) x = bits A z (g⁻¹*x) := by
    funext i
    simp [bits,ea]
  obtain ⟨m,cm,em,out,ins⟩ := N.patch hs (bits A) (bits B) (bits_cont ca) (bits_cont cb) eqv
  refine ⟨fun z => {p | m z p.1 p.2 = true},?_,?_,?_,?_⟩
  · intro p
    exact (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp cm))
  · intro g z x i
    simp [em]
  · intro z p h
    simp [out _ _ h,bits]
  · intro z i hi p h
    simp [ins _ _ hi _ h,bits,translated]

theorem combine (hr : Ready D J C l (n+1)) (ha : Family D J F n A a)
    (hb : ∀ z, Seeded D J (B z) n) (cb : ∀ p, IsClopen {z | p ∈ B z})
    (hc : Changed D A B ρ) (hd : ∀ z, Draws J F (B z) (b z))
    (same : ∀ z x, ρ < D.d 1 x → b z x = a z x)
    (N : Centers D Z s) (hs : 2*ρ + 6*span J (n+1) ≤ s)
    (sol : ∀ z, Solves S H k (d z))
    (out : ∀ z x, (∀ i ∈ N.N z, ρ < D.d i x) → d z x = a z x)
    (ins : ∀ z, ∀ i ∈ N.N z, ∀ x, D.d i x ≤ ρ → d z x = b (i⁻¹ • z) (i⁻¹*x)) :
    ∃ V : Z → Set (Mark G), (∀ p, IsClopen {z | p ∈ V z}) ∧
      (∀ (g : G) z x i, (x,i) ∈ V (g • z) ↔ (g⁻¹*x,i) ∈ V z) ∧
      (∀ z, Partial D J F n (V z) (d z)) ∧
      ∀ z x, ∃ v, (v,n) ∈ V z ∧ D.d x v ≤ s := by
  obtain ⟨V,cv,ev,far,near⟩ := patch_marks N (show 2*ρ ≤ s by omega) ha.cl cb ha.move
  refine ⟨V,cv,ev,fun z => ?_,?_⟩
  · apply partial_of_local hr (sol z)
    intro x
    by_cases e : ∃ i ∈ N.N z, D.d i x ≤ ρ + 3*span J (n+1)
    · obtain ⟨i,hi,t⟩ := e
      have base : Partial D J F n (B (i⁻¹ • z)) (b (i⁻¹ • z)) :=
        ⟨(hb _).toScattered,hd _,(hb _).cover⟩
      have other (y : G) (hy : D.d x y ≤ 3*span J (n+1)) (f : ρ < D.d i y) :
          ∀ j ∈ N.N z, ρ < D.d j y := by
        intro j hj
        by_cases a : i = j
        · exact a ▸ f
        have := N.sep z i hi j hj a
        have := D.triangle i x y
        have t := D.triangle i y j
        rw [D.symm y j] at t
        omega
      refine ⟨_,_,base.shifted i,?_,?_⟩
      · intro p hp
        by_cases l : D.d i p.1 ≤ ρ
        · exact near z i hi p l
        rw [far z p (other _ hp (lt_of_not_ge l))]
        change _ ↔ (i⁻¹*p.1,p.2) ∈ B (i⁻¹ • z)
        have e : ρ < D.d 1 (i⁻¹*p.1) := by simpa using (lt_of_not_ge l).trans_eq (D.left i⁻¹ i p.1).symm
        rw [hc _ (i⁻¹*p.1,p.2) e,ha.move,inv_inv,mul_inv_cancel_left]
      · intro y hy
        by_cases l : D.d i y ≤ ρ
        · exact ins z i hi y l
        have e : ρ < D.d 1 (i⁻¹*y) := by simpa using (lt_of_not_ge l).trans_eq (D.left i⁻¹ i y).symm
        rw [out z y (other _ hy (lt_of_not_ge l)),shift,same _ _ e,ha.eqv,inv_inv,
          mul_inv_cancel_left]
    · have f (y : G) (hy : D.d x y ≤ 3*span J (n+1)) : ∀ j ∈ N.N z, ρ < D.d j y := by
        intro j hj
        have := D.triangle j y x
        rw [D.symm y x] at this
        exact lt_of_not_ge fun le => e ⟨j,hj,by omega⟩
      have base : Partial D J F n (A z) (a z) :=
        ⟨⟨fun p hp => Nat.lt_succ_of_lt ((ha.placed z).bounds p hp).2,(ha.placed z).far⟩,
          ha.draws z,fun i hi => (ha.placed z).cover i (Nat.zero_le _) hi⟩
      exact ⟨_,_,base,fun p h => far z p (f _ h),fun y h => out z y (f y h)⟩
  · intro z x
    obtain ⟨i,hi,d⟩ := N.cover z x
    refine ⟨i,(near z i hi (i,n) (by simp [D.self])).mpr ?_,d⟩
    change (i⁻¹*i,n) ∈ B (i⁻¹ • z)
    rw [inv_mul_cancel]
    exact (hb _).top

end Paper5.Reduction.Shapes
