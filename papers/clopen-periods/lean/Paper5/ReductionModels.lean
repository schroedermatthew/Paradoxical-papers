import Paper5.ReductionDichotomy
import Paper5.ReductionSubshift
import Paper5.Absorb

/-!
# From the two base constructions to Theorem D (§15)

The only inputs here are the minimal base and the free factor with
matching periods. For the subshift statement the factor can first be
multiplied by a trivial Cantor action. For the minimal model we use the
ordinary or exact version of Proposition 13.
-/

namespace Paper5.Reduction
open Paper1 TopologicalSpace

variable (G : Type) [Group G] (k : ℕ)

def BasePair : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : Nonempty B) (_ : CompactSpace B)
    (_ : MetrizableSpace B) (_ : ZeroDimensionalSpace B) (_ : MulAction G B)
    (_ : ContinuousConstSMul G B) (Z : Type) (_ : TopologicalSpace Z) (_ : Nonempty Z)
    (_ : CompactSpace Z) (_ : MetrizableSpace Z) (_ : ZeroDimensionalSpace Z)
    (_ : MulAction G Z) (_ : ContinuousConstSMul G Z),
    MulAction.IsMinimal G B ∧ IsFreeAction G Z ∧ period G B = k ∧ period G (B × Z) = k

def Model : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X) (_ : MulAction G X)
    (_ : ContinuousConstSMul G X), IsFreeAction G X ∧ MulAction.IsMinimal G X ∧
    period G X = k ∧ (ExactGroup.{0,0} G → TopologicallyAmenable G X)

def Subshift : Prop :=
  ∃ (I : Type) (_ : Fintype I) (N : SubMulAction G (Shift G I)),
    IsClosed (N : Set (Shift G I)) ∧ Nonempty N ∧ MulAction.IsMinimal G N ∧
    period G N = k ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
      IsFreeAction G X ∧ period G (N × X) = k

variable {G k} [Countable G]

theorem base_one (hg : ¬IsAmenable G) : BasePair G 1 := by
  obtain ⟨B,t,c,a,u,f,m,p⟩ := PeriodOne.theoremD_one hg
  have prod : period G (B × B) = 1 :=
    PeriodOne.period_one_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl) p
  exact ⟨B,t,inferInstance,inferInstance,inferInstance,inferInstance,a,u,
    B,t,inferInstance,inferInstance,inferInstance,inferInstance,a,u,m,f,p,prod⟩

variable [Infinite G]

theorem BasePair.model (h : BasePair G k) : Model G k := by
  obtain ⟨B,_,_,_,_,_,_,_,Z,_,_,_,_,_,_,_,m,f,p,q⟩ := h
  by_cases hex : ExactGroup.{0,0} G
  · obtain ⟨X,t,c,a,u,hf,hm,hp,ha,_,_⟩ := Insert.minimal_extension_exact hex f (q.trans p.symm)
    exact ⟨X,t,c,a,u,hf,hm,hp.trans p,fun _ => ha⟩
  obtain ⟨X,t,c,a,u,hf,hm,hp,_,_⟩ := Insert.minimal_extension f (q.trans p.symm)
  exact ⟨X,t,c,a,u,hf,hm,hp.trans p,fun he => (hex he).elim⟩

theorem infinite_model (G : Type) [Group G] [Countable G] [Infinite G] : Model G 0 := by
  by_cases hex : ExactGroup.{0,0} G
  · obtain ⟨X,t,c,a,u,hf,hm,hp,ha⟩ := Insert.theoremD_infinite_exact G hex
    exact ⟨X,t,c,a,u,hf,hm,hp,fun _ => ha⟩
  obtain ⟨X,t,c,a,u,hf,hm,hp⟩ := Insert.theoremD_infinite G
  exact ⟨X,t,c,a,u,hf,hm,hp,fun he => (hex he).elim⟩

theorem BasePair.subshift (h : BasePair G k) : Subshift G k := by
  obtain ⟨B,_,_,_,_,_,_,_,Z,_,_,_,_,_,_,_,m,f,p,q⟩ := h
  obtain ⟨I,t,N,hc,hn,hm,hp,r,hr⟩ := factor (G := G) (B := B)
  obtain ⟨V,v,c,_,_,_,_⟩ := rational_free_charge G
  let _ : MulAction G V := { smul := fun _ x => x, one_smul := fun _ => rfl,
                             mul_smul := fun _ _ _ => rfl }
  let _ : ContinuousConstSMul G V := ⟨fun _ => continuous_id⟩
  let X := V × Z
  let y : V := Classical.arbitrary V
  have hx : IsFreeAction G X := fun g z he => f g z.2 (congrArg Prod.snd he)
  refine ⟨I,t,N,hc,hn,hm,hp.trans p,X,inferInstance,isCantor_prod_left V Z,
    inferInstance,inferInstance,hx,?_⟩
  have u : period G (N × X) ∣ period G N :=
    period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)
  apply Nat.dvd_antisymm (u.trans (dvd_of_eq (hp.trans p)))
  rw [← q]
  let w : C(B × Z,N × X) := ⟨fun a => (r a.1,y,a.2),
    (r.continuous.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)⟩
  exact period_dvd_of_map w (fun g a => Prod.ext (hr g a.1) rfl)

end Paper5.Reduction
