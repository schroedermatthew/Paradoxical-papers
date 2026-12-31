import Paper5.ExteriorFill

/-! # The equivariant continuous map into retained flows (§13.3) -/

noncomputable section
namespace Paper5.Exterior.Family
open Classical
open scoped Grove

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : ℕ} {d : Basis G k} (F : Family d X)

theorem continuous_complete : Continuous F.complete := by
  apply Continuous.subtype_mk
  refine continuous_pi fun v => continuous_pi fun s => Continuous.subtype_mk ?_ _
  by_cases h : s ∈ d.S
  · simp only [ite_eq_left h,add,correction]
    have bit (v w : G) : Continuous (fun z : F.Omega => F.grove.bit (site v,site w) z.val) :=
      (F.grove.bit _).continuous.comp F.grove.includeWhole.continuous
    exact (((continuous_apply s).comp ((continuous_apply v).comp F.cont)).comp
      F.proj.continuous).add ((bit _ _).sub (bit _ _))
  simp [h,continuous_const]

theorem shift_bit (z : F.Omega) (g v w : G) :
    F.grove.bit (site v,site w) (g • z).val =
      F.grove.bit (site (g⁻¹*v),site (g⁻¹*w)) z.val := by
  have h := F.grove.bit_smul g z.val (g⁻¹ • (site v,site w))
  rw [smul_inv_smul] at h
  exact h

theorem complete_eqv (g : G) (z : F.Omega) : F.complete (g • z) = g • F.complete z := by
  apply Subtype.ext
  funext v s
  apply Subtype.ext
  change (if s ∈ d.S then F.add (g • z) v s else 0) =
    (if s ∈ d.S then F.add z (g⁻¹*v) s else 0)
  have p : F.proj (g • z) = g • F.proj z := rfl
  simp only [add,p,F.flow,correction,F.shift_bit,← mul_assoc]

def accepted (A : Reduction.Stage d.S k 1) : Prop :=
  ∀ x, ∀ y : FlowSpace d.S (k : ℤ) 1,
    (∀ v i, (y.val v (d.pos i)).val = 0 ∨ (y.val v (d.pos i)).val = 1) →
    (∀ v, ∀ s ∈ d.S, v ∈ (F.data x).P ∨ v*s ∈ (F.data x).P →
      (y.val v s).val = (F.data x).h v s) → y ∈ A

theorem member {A : Reduction.Stage d.S k 1} (a : F.accepted A) (z : F.Omega) :
    F.complete z ∈ A := by
  apply a (F.proj z)
  · intro v i
    have e : ((F.complete z).val v (d.pos i)).val = F.add z v (d.pos i) :=
      ite_eq_left (show d.pos i ∈ d.S from d.mem (i,true))
    rw [e]
    exact F.binary_add z _ _
  · intro v s hs h
    exact (ite_eq_left hs).trans (F.keeps z _ _ h)

def toStage {A : Reduction.Stage d.S k 1} (a : F.accepted A) : C(F.Omega,A × X) :=
  ⟨fun z => (⟨_,F.member a z⟩,(F.proj z)),
    (F.continuous_complete.subtype_mk _).prodMk F.proj.continuous⟩

theorem toStage_eqv {A : Reduction.Stage d.S k 1} (a : F.accepted A) (g : G) (z : F.Omega) :
    F.toStage a (g • z) = g • F.toStage a z := Prod.ext (Subtype.ext (F.complete_eqv g z)) rfl

end Paper5.Exterior.Family
