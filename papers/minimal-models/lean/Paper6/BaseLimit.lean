import Paper5.ProbTarget
import Paper5.ColorFlowLimit

/-! # Passing equations to and from the approximations, §§2.1 and 3.4 -/

namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert
variable {Γ W S : Type} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
    [ContinuousConstSMul Γ W] [CompactSpace W] [MetrizableSpace W] [TotallyDisconnectedSpace W]
    [TopologicalSpace S] [MulAction Γ S]

/-- The equation in (1), expressed using signed constants. -/
theorem equation1 {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hd : ∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W))
    (hl : (X : Set W) = ⋂ n, (Y n : Set W))
    (m : ℤ) (hm : m • (1 : C(X,ℤ)) ∈ differences Γ X) :
    ∃ n, m • (1 : C(Y n,ℤ)) ∈ differences Γ (Y n) := by
  obtain ⟨n,hn⟩ := (StageLimit.eventually_period hY hd hl).exists
  exact ⟨n, by rwa [← period_dvd_iff,hn,period_dvd_iff]⟩

omit [ContinuousConstSMul Γ W] [TotallyDisconnectedSpace W] [MetrizableSpace W] in
theorem image_inter {V : Type} [TopologicalSpace V] [T2Space V]
    (p : C(W,V)) (Y : ℕ → Set W) (hY : ∀ n, IsClosed (Y n))
    (hd : ∀ n, Y (n+1) ⊆ Y n) :
    p '' (⋂ n, Y n) = ⋂ n, p '' Y n := by
  refine Subset.antisymm (subset_iInter fun n => image_mono (iInter_subset _ _)) ?_
  intro v hv
  let D := p ⁻¹' {v}
  have hc (n) : IsClosed (Y n ∩ D) :=
    (hY n).inter (isClosed_singleton.preimage p.continuous)
  have hn (n) : (Y n ∩ D).Nonempty := by
    obtain ⟨x,hx,e⟩ := mem_iInter.mp hv n
    exact ⟨x,hx,e⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Y n ∩ D) (fun n => inter_subset_inter (hd n) subset_rfl) hn (hc 0).isCompact hc
  exact ⟨x,mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1),(mem_iInter.mp hx 0).2⟩

/-- The product test ranges over all free compact zero-dimensional actions. -/
def Preserves (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    [MulAction Γ Z] [ContinuousConstSMul Γ Z] [Nonempty Z],
    Paper1.IsFreeAction Γ Z → period Γ (X × Z) = period Γ Z

omit [CompactSpace W] [MetrizableSpace W] [TotallyDisconnectedSpace W] in
theorem Preserves.infinite [Countable Γ] [Infinite Γ] (h : Preserves Γ W) :
    period Γ W = 0 := by
  obtain ⟨Z,_,_,_,_,hf,⟨μ⟩⟩ := rational_free_charge Γ
  have e : period Γ (W × Z) ∣ period Γ W :=
    period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)
  rwa [h Z hf,μ.infinite_period,zero_dvd_iff] at e

/-- The same product test survives on the intersection. -/
theorem preserves_limit {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hd : ∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W))
    (hl : (X : Set W) = ⋂ n, (Y n : Set W))
    (hp : ∀ n, Preserves Γ (Y n)) : Preserves Γ X := by
  intro Z _ _ _ _ _ _ _ hf
  have hprod : (StageLimit.fullProduct X Z : Set (W × Z)) =
      ⋂ n, (StageLimit.fullProduct (Y n) Z : Set (W × Z)) := by
    change Prod.fst ⁻¹' (X : Set W) = ⋂ n, Prod.fst ⁻¹' (Y n : Set W)
    rw [hl,preimage_iInter]
  obtain ⟨n,e⟩ := (StageLimit.eventually_period
    (Y := fun n => StageLimit.fullProduct (Y n) Z)
    (fun n => (hY n).preimage continuous_fst) (fun n _ hx => hd n hx) hprod).exists
  rw [StageLimit.fullProduct_period,StageLimit.fullProduct_period] at e
  exact e.symm.trans (hp n Z hf)

/-- The input includes the colors of the test action and the charged fields. -/
def Seeds (Γ S : Type) [Group Γ] [TopologicalSpace S] [MulAction Γ S] (U : ℝ → Set S) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    [MulAction Γ Z] [ContinuousConstSMul Γ Z] [Nonempty Z], Paper1.IsFreeAction Γ Z →
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : CompactSpace A) (_ : Nonempty A)
      (_ : MulAction Γ A) (_ : ContinuousConstSMul Γ A) (_ : Charge Γ A ℤ)
      (k : C(Z × A,S)), (∀ (g : Γ) x, k (g • x) = g • k x) ∧
      ∀ r > 0, ∀ x, k x ∈ U r

/-- One return map per clopen test, as in the coloring construction of Paper 5. -/
def Returns (Γ S : Type) [Group Γ] [TopologicalSpace S] [MulAction Γ S] (U : ℝ → Set S) : Prop :=
  ∀ r > 0, r ≤ 1 → ∀ O : Set S, IsOpen O → (O ∩ U r).Nonempty →
    ∃ t > 0, t ≤ 1 ∧ ∃ T : C(S,S), (∀ (g : Γ) x, T (g • x) = g • T x) ∧
      MapsTo T (U t) (U r) ∧ ∃ H : Finset Γ, ∀ x ∈ U t, ∃ g ∈ H, g⁻¹ • T x ∈ O

omit [CompactSpace W] [MetrizableSpace W] [TotallyDisconnectedSpace W] in
/-- Every stage preserves the periods of all test actions simultaneously. -/
theorem preserves_stage {U : ℝ → Set S} (hs : Seeds Γ S U)
    (i : Stage Γ S W U) (Y : SubMulAction Γ W)
    (incl : i.f '' U i.r ⊆ (Y : Set W)) : Preserves Γ Y := by
  intro Z _ _ _ _ _ _ _ hf
  obtain ⟨A,_,_,_,_,_,μ,k,hk,hi⟩ := hs Z hf
  let f : C(Z × A, Y × Z) := ⟨fun x => (⟨i.f (k x),incl ⟨_,hi i.r i.pos x,rfl⟩⟩,x.1),
    ((i.f.continuous.comp k.continuous).subtype_mk _).prodMk continuous_fst⟩
  have he (g : Γ) (x : Z × A) : f (g • x) = g • f x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change i.f (k (g • x)) = g • i.f (k x)
    rw [hk,i.eqv]
  refine Nat.dvd_antisymm (period_dvd_of_map ⟨Prod.snd,continuous_snd⟩ (fun _ _ => rfl)) ?_
  exact μ.period_prod (X := Z) ▸ period_dvd_of_map f he

/-- §§3.3–3.4. The minimal subset and the full decreasing approximation,
with the universal product property on each of them. -/
theorem construct [Countable Γ] [Infinite Γ] (U : ℝ → Set S)
    (inv : ∀ r, ∀ (g : Γ) x, x ∈ U r → g • x ∈ U r)
    (hs : Seeds Γ S U) (push : Returns Γ S U)
    (init : C(S,W)) (ini : ∀ (g : Γ) x, init (g • x) = g • init x) :
    ∃ (X : SubMulAction Γ W) (Y : ℕ → SubMulAction Γ W),
      (∀ n, IsClosed (Y n : Set W)) ∧ (∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W)) ∧
      (X : Set W) = ⋂ n, (Y n : Set W) ∧
      (X : Set W).Nonempty ∧ IsClosed (X : Set W) ∧ MulAction.IsMinimal Γ X ∧
      (Y 0 : Set W) = closure (init '' U 1) ∧ Preserves Γ X ∧
      ∀ n, Preserves Γ (Y n) ∧ ∃ i : Stage Γ S W U, (Y n : Set W) = closure (i.f '' U i.r) := by
  let Y : Stage Γ S W U → SubMulAction Γ W := fun i => {
    carrier := closure (i.f '' U i.r)
    smul_mem' := by
      intro g w hw
      refine map_mem_closure (continuous_const_smul g) hw ?_
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨g • x,inv i.r g x hx,i.eqv g x⟩ }
  let start : Stage Γ S W U := ⟨1,one_pos,le_rfl,init,ini⟩
  have ne (i : Stage Γ S W U) : (Y i : Set W).Nonempty := by
    obtain ⟨Z,_,_,_,_,hf,_⟩ := rational_free_charge Γ
    obtain ⟨A,_,_,_,_,_,_,k,_,hi⟩ := hs Z hf
    exact ⟨_,subset_closure (mem_image_of_mem i.f (hi i.r i.pos (Classical.arbitrary (Z × A))))⟩
  have step (i : Stage Γ S W U) (O : Set W) (ho : IsClopen O)
      (meet : (O ∩ (Y i : Set W)).Nonempty) :
      ∃ j, (Y j : Set W) ⊆ (Y i : Set W) ∧ ∀ y ∈ (Y j : Set W), ∃ g : Γ, g⁻¹ • y ∈ O := by
    obtain ⟨w,hw,hwi⟩ := meet
    obtain ⟨_,ho',x,hx,rfl⟩ := mem_closure_iff.mp
      (show w ∈ closure (i.f '' U i.r) from hwi) O ho.isOpen hw
    obtain ⟨t,ht,ht',T,hT,hm,H,hH⟩ :=
      push i.r i.pos i.le _ (ho.isOpen.preimage i.f.continuous) ⟨x,ho',hx⟩
    let j : Stage Γ S W U := ⟨t,ht,ht',i.f.comp T,fun g y => by
      simp only [ContinuousMap.comp_apply,hT,i.eqv]⟩
    refine ⟨j,closure_mono ?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨T y,hm hy,rfl⟩
    have hits : ∀ y ∈ j.f '' U j.r, ∃ g ∈ H, g⁻¹ • y ∈ O := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨g,hg,h⟩ := hH y hy
      exact ⟨g,hg,by change g⁻¹ • i.f (T y) ∈ O; rw [← i.eqv]; exact h⟩
    intro y hy
    obtain ⟨g,_,hg⟩ := StageLimit.hits_closure ho.isClosed hits y hy
    exact ⟨g,hg⟩
  obtain ⟨a,X,h₀,hd,hl,hne,hc,hmin⟩ := minimal_chain start Y
    (fun _ => isClosed_closure) ne step
  have p (n : ℕ) := preserves_stage hs (a n) (Y (a n)) subset_closure
  exact ⟨X,fun n => Y (a n),fun _ => isClosed_closure,hd,hl,hne,hc,hmin,by change (Y (a 0) : Set W) = _; rw [h₀]; rfl,
    preserves_limit (fun _ => isClosed_closure) hd hl p,fun n => ⟨p n,a n,rfl⟩⟩

end Paper6.Base
