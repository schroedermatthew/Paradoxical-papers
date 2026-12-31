import Paper6.BaseInstall
import Paper6.BaseLimit

/-! # Recurrence and the charged test maps, §§3.2–3.4 -/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert Paper5.AmenableModel
variable {Γ I : Type} [Group Γ] [Fintype I]

abbrev Inputs (Γ I : Type) [Group Γ] := Source Γ (Grid Γ I)

def valid (s : I → Γ) (L : Index Γ → Layer Γ) (r : ℝ) : Set (Inputs Γ I) :=
  {x | Good s r x.1.1 ∧ ∀ i, (L i).Good r (x.2 i)}

/-- (8). One separated marker in the coloring space controls all fields.
Only finitely many probability layers need to change in one return. -/
theorem returns_half [Infinite Γ] [Countable Γ] (s : I → Γ) (L : Index Γ → Layer Γ)
    (r : ℝ) (hr : 0 < r) (O : Set (Inputs Γ I)) (ho : IsOpen O)
    (hne : (O ∩ valid s L r).Nonempty) :
    ∃ T : C(Inputs Γ I,Inputs Γ I),
      (∀ (g : Γ) x, T (g • x) = g • T x) ∧ MapsTo T (valid s L (r/2)) (valid s L r) ∧
        ∃ H : Finset Γ, ∀ x ∈ valid s L (r/2), ∃ g ∈ H, g⁻¹ • T x ∈ O := by
  classical
  obtain ⟨⟨⟨u,c⟩,p⟩,hw,hu,hp⟩ := hne
  obtain ⟨V,hv,Q,hq,sub⟩ := Filter.mem_prod_iff.mp
    (show O ∈ 𝓝 (u,c) ×ˢ 𝓝 p by rw [← nhds_prod_eq]; exact ho.mem_nhds hw)
  obtain ⟨B,hb,C,hc,sub'⟩ := Filter.mem_prod_iff.mp
    (show V ∈ 𝓝 u ×ˢ 𝓝 c by rw [← nhds_prod_eq]; exact hv)
  rw [nhds_pi,Filter.mem_pi'] at hq
  obtain ⟨J,U,hU,subQ⟩ := hq
  let col : Inputs Γ I → ColorSpace Γ := fun x => x.1.2
  have hcol : Continuous col := continuous_snd.comp continuous_fst
  obtain ⟨K,hK,colors⟩ := install_colors col hcol (fun _ _ => rfl) hc
  obtain ⟨F,hF,boxes⟩ := install s (fun x : Inputs Γ I => x.1.1)
    (continuous_fst.comp continuous_fst) (fun _ _ => rfl) hr hu hb
  choose G hG probs using fun i => (L i).install (A := Inputs Γ I) (fun x => x.2 i)
    ((continuous_apply i).comp continuous_snd) (fun _ _ => rfl) hr (hp i) (hU i)
  have hg : (⋃ i ∈ J, G i).Finite := J.finite_toSet.biUnion fun i _ => hG i
  obtain ⟨D,_,hd,sep,H,hh⟩ := marker (ColorSpace.free (Γ := Γ)) isClopen_univ
    (fun x => ⟨1,mem_univ _⟩) ((hK.union hF).union hg)
  let E : Set (Inputs Γ I) := col ⁻¹' D
  have he := hd.preimage hcol
  have hs : Separated E ((K ∪ F) ∪ ⋃ i ∈ J, G i) := fun x => sep (col x)
  obtain ⟨c',hc',ec,pc⟩ := colors E he (hs.mono (subset_union_left.trans subset_union_left))
  obtain ⟨b,eb,pb,gb⟩ := boxes E he (hs.mono (subset_union_right.trans subset_union_left))
  have one (i : Index Γ) :
      ∃ a : C(Inputs Γ I, Values Γ), (∀ (g : Γ) x, a (g • x) = g • a x) ∧
        (∀ x ∈ E, i ∈ J → a x ∈ U i) ∧
        ∀ x, (L i).Good (r/2) (x.2 i) → (L i).Good r (a x) := by
    by_cases hi : i ∈ J
    · obtain ⟨a,ha,h₁,h₂⟩ := probs i E he
        (hs.mono ((subset_biUnion_of_mem hi).trans subset_union_right))
      exact ⟨a,ha,fun x hx _ => h₁ x hx,h₂⟩
    exact ⟨⟨fun x => x.2 i,(continuous_apply i).comp continuous_snd⟩,fun _ _ => rfl,
      fun _ _ h => (hi h).elim,fun _ hx => (L i).weaken (by linarith) hx⟩
  choose a ha h₁ h₂ using one
  let T : C(Inputs Γ I,Inputs Γ I) :=
    ⟨fun x => ((b x,c' x),fun i => a i x),(b.continuous.prodMk hc').prodMk
      (continuous_pi fun i => (a i).continuous)⟩
  have eq (g : Γ) (x) : T (g • x) = g • T x :=
    Prod.ext (Prod.ext (eb g x) (ec g x)) (funext fun i => ha i _ _)
  refine ⟨T,eq,fun x hx =>
    ⟨gb x hx.1,fun i => h₂ i x (hx.2 i)⟩,H,fun x _ => ?_⟩
  obtain ⟨g,hg,h⟩ := hh (col x)
  have hy : g⁻¹ • x ∈ E := h
  refine ⟨g,hg,?_⟩
  rw [← eq]
  exact sub ⟨sub' ⟨pb _ hy,pc _ hy⟩,subQ (fun i hi => h₁ i _ hy hi)⟩

/-- The stage construction uses exactly the halved source parameter. -/
theorem returns [Infinite Γ] [Countable Γ] (s : I → Γ) (L : Index Γ → Layer Γ) :
    Returns Γ (Inputs Γ I) (valid s L) := by
  intro r hr hr' O ho hne
  exact ⟨r/2,by linarith,by linarith,returns_half s L r hr O ho hne⟩

/-- In the nonexact case the unused probability layers are singletons. -/
theorem layers [Countable Γ] {A : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [MulAction Γ A] [ContinuousConstSMul Γ A] (μ : Charge Γ A ℤ) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : Nonempty K)
      (_ : MulAction Γ K) (_ : ContinuousConstSMul Γ K) (_ : Charge Γ K ℤ)
      (L : Index Γ → Layer Γ) (b : Index Γ → C(K,Values Γ)),
      (∀ i (g : Γ) x, b i (g • x) = g • b i x) ∧
      (∀ i r, 0 < r → ∀ x, (L i).Good r (b i x)) ∧
      (ExactGroup.{0,0} Γ → (∀ i, (L i).tests = i.1) ∧ ∀ i, (L i).δ = bound i) := by
  classical
  by_cases h : ExactGroup.{0,0} Γ
  · obtain ⟨K,_,_,_,_,_,_,_,⟨ν⟩,ha⟩ := exact_charge Γ h
    choose L tests scale b hb inside using Layer.from_action ha
    exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,
      L,b,hb,inside,fun _ => ⟨tests,scale⟩⟩
  let p : LOne Γ := lp.single 1 (1 : Γ) 1
  have hp : p.IsProb := by
    constructor
    · intro i
      by_cases hi : i = 1
      · simp [p,hi]
      · simp [p,lp.single_apply_ne _ _ _ hi]
    · simp [p,lp.norm_single (by simp : (0 : ENNReal) < 1)]
  let L : Layer Γ := ⟨∅,1,one_pos,{p},isCompact_singleton,convex_singleton _,
    fun _ e => (mem_singleton_iff.mp e).symm ▸ hp⟩
  let b : C(A,Values Γ) := ⟨fun _ _ => ⟨p⟩,continuous_const⟩
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,μ,
    fun _ => L,fun _ => b,fun _ _ _ => rfl,fun _ r hr _ =>
      ⟨fun _ => rfl,0,show 0 < (1+r)*1 by positivity,fun _ _ hg => (Finset.notMem_empty _ hg).elim⟩,
    fun e => (h e).elim⟩

/-- The same charged source works at every precision, for every free action. -/
theorem seeds {A K : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [MulAction Γ A] [ContinuousConstSMul Γ A] (μ : Charge Γ A ℤ)
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] [MulAction Γ K]
    [ContinuousConstSMul Γ K] (ν : Charge Γ K ℤ)
    (s : I → Γ) (f : C(A,Grid Γ I)) (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
    (hp : ∀ x v, 1 ≤ div s (f x) v)
    (L : Index Γ → Layer Γ) (b : Index Γ → C(K,Values Γ))
    (hb : ∀ i (g : Γ) x, b i (g • x) = g • b i x)
    (inside : ∀ i r, 0 < r → ∀ x, (L i).Good r (b i x)) :
    Seeds Γ (Inputs Γ I) (valid s L) := by
  intro Z _ _ _ _ _ _ _ hz
  obtain ⟨k,hk⟩ := ColorSpace.receives_free_action hz
  let w : C(Z × (A × K),Inputs Γ I) := ⟨fun x => ((f x.2.1,k x.1),fun i => b i x.2.2),
    ((f.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (k.continuous.comp continuous_fst)).prodMk
        (continuous_pi fun i => (b i).continuous.comp (continuous_snd.comp continuous_snd))⟩
  exact ⟨A × K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    μ.withIntegerFactor ν,w,fun g x => Prod.ext (Prod.ext (hf g _) (hk g _))
      (funext fun i => hb i g _),fun r hr x =>
        ⟨⟨1,by linarith,hp _⟩,fun i => inside i r hr _⟩⟩

end Paper6.Base
