import Mathlib.Topology.Connected.Separation
import Paper5.GrovePair
import Paper5.GrovePolynomial

/-!
# Lowering a monomial on the locus where two edges are connected

On a fiber, a pair of edges in one component omits one joint bit
value. The same relation persists over an open neighborhood of that
point of the base. A finite clopen partition localizes the coefficient
to regions where a single such relation, or a missing edge, suffices.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L) {T : Finset (Edge Γ L)} {e f : Edge Γ L}

theorem lower_pair (a : C(X,ℤ)) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (i j : ℤ) (pair : ∀ z : F.Stopped, a z.val.1 ≠ 0 →
      (F.bit e z - i)*(F.bit f z - j) = 0) : F.mono T a ∈ F.deg (T.card - 1) := by
  let U := (T.erase e).erase f
  have ef : f ∈ T.erase e := mem_erase.mpr ⟨ne.symm,hf⟩
  have sub : (T.erase f).erase e = U := erase_right_comm
  have eq : F.mono T a = j • F.mono (T.erase f) a + i • F.mono (T.erase e) a -
      (i*j) • F.mono U a := by
    ext z
    simp only [sub_apply,add_apply,smul_apply,F.mono_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    by_cases zero : a z.val.1 = 0
    · simp [zero]
    have e1 : (∏ t ∈ T, F.bit t z) = (∏ t ∈ T.erase e, F.bit t z) * F.bit e z :=
      (prod_erase_mul _ _ he).symm
    have e2 : (∏ t ∈ T.erase e, F.bit t z) = (∏ t ∈ U, F.bit t z) * F.bit f z :=
      (prod_erase_mul _ _ ef).symm
    have e3 : (∏ t ∈ T.erase f, F.bit t z) = (∏ t ∈ U, F.bit t z) * F.bit e z := by
      rw [← sub]
      exact (prod_erase_mul _ _ (mem_erase.mpr ⟨ne,he⟩)).symm
    rw [e1,e2,e3]
    linear_combination a z.val.1 * (∏ t ∈ U, F.bit t z) * pair z zero
  rw [eq]
  have c : U.card ≤ T.card - 1 :=
    (card_le_card (erase_subset f (T.erase e))).trans_eq (card_erase_of_mem he)
  apply (F.deg _).sub_mem
  · exact (F.deg _).add_mem
      ((F.deg _).zsmul_mem (F.mono_mem _ (card_erase_of_mem hf).le _) j)
      ((F.deg _).zsmul_mem (F.mono_mem _ (card_erase_of_mem he).le _) i)
  exact (F.deg _).zsmul_mem (F.mono_mem _ c _) _

variable [CompactSpace X] [TotallySeparatedSpace X]

theorem lower_near (a : C(X,ℤ))
    (h : ∀ x, (∀ e ∈ T, F.edge x e.1 e.2) →
      (∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬ F.Linked x e.1 f.1) → a x = 0) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ b : C(X,ℤ),
      (∀ y, b y ≠ 0 → y ∈ U ∧ a y ≠ 0) → F.mono T b ∈ F.deg (T.card - 1) := by
  by_cases zero : a x = 0
  · refine ⟨{y | a y = 0},(isOpen_discrete {0}).preimage a.continuous,zero,fun b hb => ?_⟩
    have eq : F.mono T b = 0 := by
      ext z
      have e : b z.val.1 = 0 := by_contra fun t => (hb _ t).2 (hb _ t).1
      rw [F.mono_apply,e,zero_mul,zero_apply]
    rw [eq]
    exact (F.deg _).zero_mem
  by_cases act : ∀ e ∈ T, F.edge x e.1 e.2
  · have bad := mt (h x act) zero
    push Not at bad
    obtain ⟨e,he,f,hf,ne,l⟩ := bad
    obtain ⟨i,j,pair⟩ := F.bit_pair ne (act _ he) (act _ hf) l
    let B := {z : F.Stopped | (F.bit e z - i)*(F.bit f z - j) ≠ 0}
    have closed : IsClosed B :=
      (isClosed_discrete {t : ℤ | t ≠ 0}).preimage
        (((F.bit e).continuous.sub continuous_const).mul ((F.bit f).continuous.sub continuous_const))
    refine ⟨_,(closed.isCompact.image F.stopProj.continuous).isClosed.isOpen_compl,?_,
      fun b hb => F.lower_pair b he hf ne i j (fun z nz => ?_)⟩
    · rintro ⟨z,hz,eq⟩
      exact hz (pair z eq)
    exact by_contra fun t => (hb _ nz).1 ⟨z,t,rfl⟩
  push Not at act
  obtain ⟨e,he,missing⟩ := act
  refine ⟨_,(F.cl e.1 e.2).isClosed.isOpen_compl,missing,fun b hb => ?_⟩
  have eq : F.mono T b = 0 := by
    ext z
    rw [F.mono_apply,zero_apply]
    by_cases a : b z.val.1 = 0
    · rw [a,zero_mul]
    have be : F.bit e z = 0 := by
      have ne : ¬ F.edge z.val.1 e.1 e.2 := (hb _ a).1
      simp [F.bit_apply,ne]
    rw [prod_eq_zero he be,mul_zero]
  rw [eq]
  exact (F.deg _).zero_mem

theorem lower_mono (a : C(X,ℤ))
    (h : ∀ x, (∀ e ∈ T, F.edge x e.1 e.2) →
      (∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬ F.Linked x e.1 f.1) → a x = 0) :
    F.mono T a ∈ F.deg (T.card - 1) := by
  choose U op mem step using F.lower_near a h
  have cover : ⋃ x, U x = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨k,V,hv,hh,hd⟩ :=
    (IsOpenCover.of_sets op cover).exists_finite_nonempty_disjoint_clopen_cover
  let b (i : Fin k) := a * charFn (V i)
  have eq : F.mono T a = ∑ i, F.mono T (b i) := by
    ext z
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hh (Set.mem_univ z.val.1))
    rw [sum_apply,sum_eq_single i]
    · simp only [F.mono_apply,b,mul_apply,charFn_apply,ite_eq_left
        (show z.val.1 ∈ V i from hi),mul_one]
    · intro j _ ne
      have out : z.val.1 ∉ V j := fun t =>
        Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd ne)) t hi
      simp only [F.mono_apply,b,mul_apply,charFn_apply,ite_eq_right out,mul_zero,zero_mul]
    · simp
  rw [eq]
  refine (F.deg _).sum_mem fun i _ => ?_
  obtain ⟨x,hx⟩ := (hv i).2
  apply step x
  intro y ne
  have hy : y ∈ V i := by
    by_contra t
    exact ne (by simp [b,charFn_apply,t])
  exact ⟨hx hy,fun t => ne (by simp [b,t])⟩

end Paper5.Grove.Family
