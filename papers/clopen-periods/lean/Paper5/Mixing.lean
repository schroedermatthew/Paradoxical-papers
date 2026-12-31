import Paper5.ChargeFree

/-!
# The extra factor in Proposition 8

Topological mixing packages the finite support argument. A translate of a
finite window misses a given window with only finitely many exceptions.
We prove this for the actual coinduced factors (10), and for products.
-/

noncomputable section
namespace Paper5
open Filter Topology Classical

variable {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Γ X] [MulAction Γ Y]

def Mixing (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∀ᶠ g : Γ in cofinite, ∃ x ∈ U, g • x ∈ V

theorem Mixing.product {I : Type*} {Z : I → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, MulAction Γ (Z i)] (h : ∀ i, Mixing Γ (Z i)) : Mixing Γ (∀ i, Z i) := by
  rintro U V hu hv ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨s,A,ha,hs⟩ := isOpen_pi_iff.mp hu x hx
  obtain ⟨t,B,hb,ht⟩ := isOpen_pi_iff.mp hv y hy
  have ev : ∀ᶠ g : Γ in cofinite, ∀ i ∈ s, i ∈ t →
      ∃ z ∈ A i, g • z ∈ B i := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro i hi
    by_cases hit : i ∈ t
    · exact (h i _ _ (ha i hi).1 (hb i hit).1 ⟨_,(ha i hi).2⟩ ⟨_,(hb i hit).2⟩).mono
        fun _ hz _ => hz
    · exact Eventually.of_forall fun _ e => (hit e).elim
  filter_upwards [ev] with g hg
  have aux (i : I) : ∃ z : Z i, (i ∈ s → z ∈ A i) ∧ (i ∈ t → g • z ∈ B i) := by
    by_cases hi : i ∈ s
    · by_cases hj : i ∈ t
      · obtain ⟨z,hz,hgz⟩ := hg i hi hj
        exact ⟨z,fun _ => hz,fun _ => hgz⟩
      · exact ⟨x i,fun _ => (ha i hi).2,fun e => (hj e).elim⟩
    · exact ⟨g⁻¹ • y i,fun e => (hi e).elim,fun hj => by simpa using (hb i hj).2⟩
  choose z hz hgz using aux
  exact ⟨z, hs hz, ht hgz⟩

namespace Coind

variable {Δ : Subgroup Γ} [Finite Δ] [MulAction Δ Y]

theorem avoid (s t : Finset Γ) :
    ∀ᶠ g : Γ in cofinite, ∀ i ∈ s, ∀ j ∈ t, ∀ d : Δ, g * i * (d : Γ) ≠ j := by
  refine (eventually_all_finite s.finite_toSet).mpr fun i _ =>
    (eventually_all_finite t.finite_toSet).mpr fun j _ => eventually_all.mpr fun d => ?_
  have ev : ∀ᶠ g in cofinite, g ≠ j * (d : Γ)⁻¹ * i⁻¹ := by
    simp [Filter.Eventually, Filter.mem_cofinite]
  filter_upwards [ev] with g hg
  intro h
  exact hg (by rw [← h]; group)

omit [MulAction Γ Y] in
theorem mixing : Mixing Γ (Coind Δ Y) := by
  rintro U V hu hv ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨U',hu',rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨V',hv',rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨s,A,ha,hs⟩ := isOpen_pi_iff.mp hu' x.val hx
  obtain ⟨t,B,hb,ht⟩ := isOpen_pi_iff.mp hv' y.val hy
  filter_upwards [avoid (Δ := Δ) s t] with g hg
  let S := {a : Γ | ∃ i ∈ s, ∃ d : Δ, i * (d : Γ) = a}
  have mem (a : Γ) (d : Δ) : a * (d : Γ) ∈ S ↔ a ∈ S := by
    constructor
    · rintro ⟨i,hi,c,hc⟩
      exact ⟨i,hi,c*d⁻¹,by simp [← mul_assoc,hc]⟩
    · rintro ⟨i,hi,c,rfl⟩
      exact ⟨i,hi,c*d,by simp [mul_assoc]⟩
  let z : Coind Δ Y := ⟨fun i => if i ∈ S then x.val i else (g⁻¹ • y).val i, by
    intro a d
    dsimp only
    simp only [mem,x.property,(g⁻¹ • y).property]
    split <;> rfl⟩
  refine ⟨z,hs ?_,ht ?_⟩
  · intro i hi
    have h : i ∈ S := ⟨i,hi,1,by simp⟩
    simpa [z,h] using (ha i hi).2
  · intro j hj
    have h : g⁻¹ * j ∉ S := by
      rintro ⟨i,hi,d,hd⟩
      exact hg i hi j hj d (by rw [mul_assoc,hd,mul_inv_cancel_left])
    change (if g⁻¹ * j ∈ S then x.val (g⁻¹ * j) else (g⁻¹ • y).val (g⁻¹ * j)) ∈ B j
    rw [ite_eq_right h]
    change (g • g⁻¹ • y).val j ∈ B j
    rw [smul_inv_smul]
    exact (hb j hj).2

end Coind

/-- Nonidentity elements indexing the factors in (10). -/
abbrev TorsionIndex (G : Type) [Group G] := {g : G // g ≠ 1 ∧ IsOfFinOrder g}

/-- §5. The factor for `i` is built from left translation on its cyclic
subgroup, with uniform rational weights. -/
def torsionAlphabet {G : Type} [Group G] (i : TorsionIndex G) :
    Moving (Moving.generator i.val) ℚ := by
  let := i.property.2.finite_zpowers
  apply Moving.regularModel _ (fun e => i.property.1 (congrArg Subtype.val e))
  rw [Nat.card_zpowers]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (orderOf_pos_iff.mpr i.property.2).ne')

/-- Equation (10), including the empty product when there is no torsion. -/
abbrev TorsionFactor (G : Type) [Group G] :=
  ∀ i : TorsionIndex G, Coind (Subgroup.zpowers i.val) (torsionAlphabet i).V

namespace TorsionFactor
variable (G : Type) [Group G]

/-- In the coset coordinates of §5, a stabilizer is a conjugate of
the indexing cyclic group. In particular it is finite. -/
theorem stabilizer (i : TorsionIndex G) (q : G ⧸ Subgroup.zpowers i.val) :
    {g : G | g • q = q} =
      Set.range (fun d : Subgroup.zpowers i.val => q.out * (d : G) * q.out⁻¹) ∧
    {g : G | g • q = q}.Finite := by
  have e : {g : G | g • q = q} =
      Set.range (fun d : Subgroup.zpowers i.val => q.out * (d : G) * q.out⁻¹) := by
    ext g
    have hq : (↑q.out : G ⧸ Subgroup.zpowers i.val) = q := Quotient.out_eq' _
    have step : g • q = q ↔ q.out⁻¹ * (g * q.out) ∈ Subgroup.zpowers i.val := by
      rw [← QuotientGroup.eq]
      change g • q = q ↔ (↑q.out : G ⧸ Subgroup.zpowers i.val) = g • (↑q.out : G ⧸ Subgroup.zpowers i.val)
      rw [hq, eq_comm]
    change g • q = q ↔ _
    rw [step]
    constructor
    · intro h
      refine ⟨⟨_, h⟩, ?_⟩
      simp only
      group
    · rintro ⟨d,rfl⟩
      rw [show q.out⁻¹ * (q.out * (d : G) * q.out⁻¹ * q.out) = d by group]
      exact d.property
  let := i.property.2.finite_zpowers
  exact ⟨e, e.symm ▸ Set.finite_range _⟩

/-- With no nonidentity torsion, (10) is a one-point space. -/
theorem singleton [IsMulTorsionFree G] : Subsingleton (TorsionFactor G) := by
  refine ⟨fun _ _ => funext fun i => ?_⟩
  exact (i.property.1 i.property.2.eq_one').elim

theorem mixing : Mixing G (TorsionFactor G) := by
  apply Mixing.product
  intro i
  let := i.property.2.finite_zpowers
  exact Coind.mixing

/-- The charge carried directly from the regular actions by Lemma 3. -/
def charge : Charge G (TorsionFactor G) ℚ :=
  Charge.productValue (fun i : TorsionIndex G => Coind.chargeValue (torsionAlphabet i).charge)

theorem free : ∀ g : G, IsOfFinOrder g → ∀ z : TorsionFactor G, g • z = z → g = 1 := by
  intro g h z hz
  by_contra hg
  let i : TorsionIndex G := ⟨g,hg,h⟩
  have eq : g • z i = z i := congrFun hz i
  exact (torsionAlphabet i).moves (Coind.eval (z i))
    ((Coind.eval_smul (Moving.generator g) (z i)).symm.trans (congrArg Coind.eval eq))

end TorsionFactor

/-- The existence form of (10) for uses that need only the period. -/
theorem torsion_factor (G : Type) [Group G] [Countable G] :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : Nonempty Z) (_ : CompactSpace Z)
      (_ : TopologicalSpace.MetrizableSpace Z) (_ : TotallyDisconnectedSpace Z)
      (_ : MulAction G Z) (_ : ContinuousConstSMul G Z),
      Mixing G Z ∧ period G Z = 0 ∧ ∀ g : G, IsOfFinOrder g → ∀ z : Z, g • z = z → g = 1 :=
  ⟨TorsionFactor G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, TorsionFactor.mixing G, (TorsionFactor.charge G).infinite_period,
    TorsionFactor.free G⟩

end Paper5
