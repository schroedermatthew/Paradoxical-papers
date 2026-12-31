import Paper5.ReductionMany
import Paper5.Color

/-! # Clopen separated centers and simultaneous copying (§14.4)

The data copied at a site can include all marks and all flow entries.
The single insertion need only be continuous. Translating it to every
selected center produces an equivariant map.
-/

namespace Paper5.Reduction
open Classical Cayley Set Filter Topology
open scoped Pointwise
variable {G Z : Type} [Group G] {S : Finset G} [TopologicalSpace Z] [MulAction G Z]

structure Centers (D : Proper S) (Z : Type) [TopologicalSpace Z] [MulAction G Z] (s : ℕ) where
  N : Z → Set G
  cl : ∀ x, IsClopen {z | x ∈ N z}
  eqv : ∀ (g : G) z, N (g • z) = g • N z
  sep : ∀ z, ∀ i ∈ N z, ∀ j ∈ N z, i ≠ j → s < D.d i j
  cover : ∀ z, ∀ x, ∃ i ∈ N z, D.d x i ≤ s

theorem centers (D : Proper S) [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    [ContinuousConstSMul G Z] (hf : Paper1.IsFreeAction G Z) (r : ℕ) :
    Nonempty (Centers D Z r) := by
  let T := ((D.finite 1 r).sdiff (t := {1})).toFinset
  have mem (x : G) : x ∈ T ↔ D.d 1 x ≤ r ∧ x ≠ 1 := Set.Finite.mem_toFinset _
  have sym (x) (h : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨le,n⟩ := (mem _).mp h
    refine (mem _).mpr ⟨?_,inv_ne_one.mpr n⟩
    rw [← D.left x, mul_inv_cancel,mul_one,D.symm]
    exact le
  obtain ⟨c,hc,he⟩ := Coloring.exists_equivariant
    (show 1 ∉ T from fun h => ((mem _).mp h).2 rfl) sym hf
  obtain ⟨N,_,_,sep,cov,eq,_,cl⟩ := Coloring.separated_sets sym
  refine ⟨⟨fun z => N (c z),fun x => (cl x).preimage hc,fun g z => ?_,?_,?_⟩⟩
  · rw [he,eq]
  · intro z i hi j hj ne
    by_contra! bad
    refine sep _ _ hi _ hj ((mem _).mpr ⟨?_,mt inv_mul_eq_one.mp ne⟩)
    rw [← D.left i,mul_one,mul_inv_cancel_left]
    exact bad
  · intro z x
    obtain ⟨s,hs,t⟩ := cov (c z) x
    refine ⟨_,t,?_⟩
    rw [← D.left x⁻¹,inv_mul_cancel,inv_mul_cancel_left]
    rcases hs with h|h
    · rw [h,D.self]; omega
    exact ((mem s).mp h).1

variable {D : Proper S} {s ρ : ℕ}

theorem Centers.patch (N : Centers D Z s) (r : 2*ρ ≤ s)
    [ContinuousConstSMul G Z] {A : Type} [TopologicalSpace A]
    (a b : Z → G → A) (ca : Continuous a) (cb : Continuous b)
    (ea : ∀ (g : G) z x, a (g • z) x = a z (g⁻¹*x)) :
    ∃ h : Z → G → A, Continuous h ∧ (∀ (g : G) z x, h (g • z) x = h z (g⁻¹*x)) ∧
      (∀ z x, (∀ i ∈ N.N z, ρ < D.d i x) → h z x = a z x) ∧
      ∀ z, ∀ i ∈ N.N z, ∀ x, D.d i x ≤ ρ → h z x = b (i⁻¹ • z) (i⁻¹*x) := by
  let close (z : Z) (x i : G) := i ∈ N.N z ∧ D.d i x ≤ ρ
  let h (z : Z) (x : G) := if t : ∃ i, close z x i then
      b (t.choose⁻¹ • z) (t.choose⁻¹ * x) else a z x
  have far (z x) (m : ∀ i ∈ N.N z, ρ < D.d i x) : h z x = a z x :=
    dite_eq_right fun ⟨i,j,l⟩ => (m i j).not_ge l
  have near (z i) (hi : i ∈ N.N z) (x) (l : D.d i x ≤ ρ) :
      h z x = b (i⁻¹ • z) (i⁻¹*x) := by
    have ex : ∃ j, close z x j := ⟨i,hi,l⟩
    have eq : ex.choose = i := by
      by_contra n
      obtain ⟨c,d⟩ := ex.choose_spec
      have e := N.sep _ _ c _ hi n
      have t := D.triangle ex.choose x i
      rw [D.symm x i] at t
      omega
    unfold h
    rw [dite_eq_left ex,eq]
  refine ⟨h,?_,?_,far,near⟩
  · apply continuous_pi
    intro x
    rw [continuous_iff_continuousAt]
    intro z
    by_cases e : ∃ i, close z x i
    · obtain ⟨i,hi,l⟩ := e
      have ct : Continuous (fun t : Z => b (i⁻¹ • t) (i⁻¹*x)) :=
        (continuous_apply _).comp (cb.comp (continuous_const_smul i⁻¹))
      apply ct.continuousAt.congr
      filter_upwards [(N.cl i).isOpen.mem_nhds hi] with t ht
      exact (near t i ht x l).symm
    have op : IsOpen {t | ∀ i ∈ {i | D.d x i ≤ ρ}, i ∉ N.N t} := by
      simp only [Set.ofPred_forall]
      exact (D.finite x ρ).isOpen_biInter fun i _ => (N.cl i).isClosed.isOpen_compl
    have hz : ∀ i ∈ {i | D.d x i ≤ ρ}, i ∉ N.N z :=
      fun i l j => e ⟨i,j,by rwa [D.symm]⟩
    apply ((continuous_apply x).comp ca).continuousAt.congr
    filter_upwards [op.mem_nhds hz] with t ht
    exact (far t x fun i hi => lt_of_not_ge fun le => ht i (by rwa [D.symm]) hi).symm
  · intro g z x
    by_cases e : ∃ i, close z (g⁻¹*x) i
    · obtain ⟨i,hi,l⟩ := e
      have hi' : g*i ∈ N.N (g • z) := by
        rw [N.eqv,Set.mem_smul_set_iff_inv_smul_mem]
        simpa using hi
      have l' : D.d (g*i) x ≤ ρ := by
        simpa using (D.left g i (g⁻¹*x)).trans_le l
      rw [near _ _ hi' _ l',near _ _ hi _ l,mul_inv_rev,mul_smul,inv_smul_smul,mul_assoc]
    have f : ∀ i ∈ N.N z, ρ < D.d i (g⁻¹*x) :=
      fun i hi => lt_of_not_ge fun t => e ⟨i,hi,t⟩
    have f' : ∀ i ∈ N.N (g • z), ρ < D.d i x := by
      intro i hi
      rw [N.eqv,Set.mem_smul_set_iff_inv_smul_mem] at hi
      rw [← D.left g⁻¹]
      exact f _ hi
    rw [far _ _ f',far _ _ f,ea]

end Paper5.Reduction
