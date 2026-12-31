import Paper9.OrbitGFinish
import Paper9.AFUnionGerms

/-! §§1.3 and 11. Group inclusions in the remarks after F and G
and the applications to Questions 1–3. -/

open Set TopologicalSpace MeasureTheory
namespace Paper9.Printed
open Embed OrbitG

variable {G P A L X : Type} [Group G] [Group P] [CommGroup A] [Group L]

/-- §1.3, F(b) and G(b). Intersect a finitely generated subgroup
with the kernel of projection to the locally finite factor. -/
theorem local_product (H : Subgroup G) [H.FiniteIndex] (e : (P × L) ≃* H)
    (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) :
    LocallyVirtuallyPolycyclic G :=
  (local_ker H ((MonoidHom.snd P L).comp e.symm.toMonoidHom) lf).local_poly
    (product_ker H e p)

/-- §1.3. The first factor in F(c) is central in the given subgroup.
Consequently that subgroup qualifies for G(c). -/
theorem central_product (H : Subgroup G) (e : (A × L) ≃* H)
    (lf : LocallyFiniteGroup L) : LocallyFiniteGroup (H ⧸ Subgroup.center H) := by
  let J : Subgroup H := ⊤
  let f := ((MonoidHom.snd A L).comp e.symm.toMonoidHom).comp J.subtype
  apply (local_ker J f lf).quotient _ (QuotientGroup.mk'_surjective _)
  rintro _ ⟨u,h,rfl⟩
  have eq : (e.symm (J.subtype u)).2 = 1 := h
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply e.symm.injective
  rw [map_mul, map_mul]
  exact Prod.ext (mul_comm _ _) (by simp only [Prod.snd_mul,eq,mul_one,one_mul])

/-- §1.3, G(c). A finitely generated subgroup meets the center
of W in an abelian subgroup of finite index. -/
theorem local_central (W : Subgroup G) [W.FiniteIndex]
    (lf : LocallyFiniteGroup (W ⧸ Subgroup.center W)) :
    LocallyVirtuallyPolycyclic G := by
  let q := QuotientGroup.mk' (Subgroup.center W)
  let M := q.ker.map W.subtype
  have index : LocalIndex M := local_ker W q lf
  have commute (x : G) (hx : x ∈ M) (y : G) (hy : y ∈ M) : x*y = y*x := by
    obtain ⟨a,_,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    have t : b ∈ Subgroup.center W := (QuotientGroup.eq_one_iff _).mp hb
    exact congrArg W.subtype (Subgroup.mem_center_iff.mp t a)
  intro D fg
  let K := M.subgroupOf D
  have : K.FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp (index D fg)
  have : IsMulFG K := K.fg_of_index_ne_zero
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (Subtype.ext
      (commute _ x.property _ y.property)) }
  exact ⟨K,inferInstance,Polycyclic.abelian K⟩

/-- §1.3. The conclusion about finitely generated subgroups also
covers F(c), without a rank bound or an assumption on stabilizers. -/
theorem local_abelian_product (H : Subgroup G) [H.FiniteIndex] (e : (A × L) ≃* H)
    (lf : LocallyFiniteGroup L) : LocallyVirtuallyPolycyclic G :=
  local_central H (central_product H e lf)

/-- Remark after F(c). Freeness on the first factor leaves only
the trivial subgroup among the possible first-factor stabilizers. -/
theorem free_first [MulAction G X] (H : Subgroup G) (e : (A × L) ≃* H)
    (free : ∀ (x : X) (a : A), (e (a,1)).val • x = x → a = 1) :
    (range (fun x : X => (MulAction.stabilizer G x).comap
      ((H.subtype.comp e.toMonoidHom).comp (MonoidHom.inl A L)))).Countable := by
  apply (countable_singleton (⊥ : Subgroup A)).mono
  rintro _ ⟨x,rfl⟩
  apply eq_bot_iff.mpr
  intro a h
  exact Subgroup.mem_bot.mpr (free x a h)

/-- §11, Question 1. A clopen basis gives empty boundaries
for every measure simultaneously, including all invariant probabilities. -/
theorem small_boundary [TopologicalSpace X] [ZeroDimensionalSpace X] [MeasurableSpace X]
    (x : X) (U : Set X) (o : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ μ : Measure X, μ (frontier V) = 0 := by
  obtain ⟨V,c,m,sub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (o.mem_nhds hx)
  exact ⟨V,c.2,m,sub,fun μ => by rw [IsClopen.frontier_eq c,measure_empty]⟩

/-- §11, Question 2. The action of the direct product need not
be a product action. Interchange the factors to use Theorem G(b). -/
theorem direct_product [Countable L] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X]
    [MulAction (L × Multiplicative ℤ) X] [ContinuousConstSMul (L × Multiplicative ℤ) X]
    (lf : LocallyFiniteGroup L) (hm : MulAction.IsMinimal (L × Multiplicative ℤ) X) :
    SingleHomeomorphism (Orbit (L × Multiplicative ℤ) (X := X)) :=
  theoremGb' ⊤ (MulEquiv.prodComm.trans Subgroup.topEquiv.symm)
    (virtually_of_polycyclic (Polycyclic.abelian (Multiplicative ℤ))) lf hm

/-- §11, Question 3 for countable locally finite groups. -/
theorem locally_finite_germs [Countable G] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [MulAction G X] [ContinuousConstSMul G X] (lf : LocallyFiniteGroup G) :
    Nonempty (GlobalGerms (Orbit G (X := X))) :=
  (theoremD_AF lf).germs

end Paper9.Printed
