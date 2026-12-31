import Paper6.BaseChanges
import Paper6.BasePatch

/-! # One pair for every clopen test, §3.4

Make both insertions into the same charged seed. Its orbit has compact
closure. Along any ultrafilter of translates escaping finite sets the
seed therefore converges, and both modified arrays converge to its
same limit since every coordinate has only finitely many exceptions.
This allows us to work with continuous stage maps on the noncompact
input space.
-/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Filter Paper5 Paper5.Insert Paper5.AmenableModel
variable {Γ I : Type} [Group Γ]

private theorem coordinate {D : Type} [TopologicalSpace D] {x y z : Γ → D}
    {l : Filter Γ} (hl : l ≤ cofinite) (h : {t | y t ≠ x t}.Finite)
    (ht : Tendsto (fun g : Γ => fun v => x (g * v)) l (𝓝 z)) :
    Tendsto (fun g : Γ => fun v => y (g * v)) l (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro v
  apply (tendsto_pi_nhds.mp ht v).congr'
  apply Eventually.filter_mono hl
  rw [eventually_cofinite]
  apply (h.preimage (Equiv.mulRight v).injective.injOn).subset
  intro g hg
  exact Ne.symm hg

/-- Every coordinate of each field has finitely many exceptional shifts. -/
theorem Changed.transfer {x y z : Inputs Γ I} (h : Changed x y)
    {l : Filter Γ} (hl : l ≤ cofinite)
    (ht : Tendsto (fun g : Γ => g⁻¹ • x) l (𝓝 z)) :
    Tendsto (fun g : Γ => g⁻¹ • y) l (𝓝 z) := by
  have grid (g : Γ) (w : Inputs Γ I) : (g⁻¹ • w).1.1 = (fun v => w.1.1 (g*v)) := by
    funext v
    change w.1.1 (g⁻¹⁻¹ * v) = _
    rw [inv_inv]
  have col (g : Γ) (w : Inputs Γ I) (i : ColorIndex Γ) :
      ((g⁻¹ • w).1.2 i).1 = (fun v => (w.1.2 i).1 (g*v)) := by
    funext v
    change (w.1.2 i).1 (g⁻¹⁻¹ * v) = _
    rw [inv_inv]
  have prob (g : Γ) (w : Inputs Γ I) (i : Index Γ) :
      (g⁻¹ • w).2 i = (fun v => w.2 i (g*v)) := by
    funext v
    change w.2 i (g⁻¹⁻¹ * v) = _
    rw [inv_inv]
  refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) ?_
  · have hx := ht.fst_nhds.fst_nhds
    change Tendsto (fun g : Γ => (g⁻¹ • y).1.1) l (𝓝 z.1.1)
    simp only [grid] at hx ⊢
    exact coordinate hl h.1 hx
  · apply tendsto_pi_nhds.mpr
    intro i
    have hc (w : Inputs Γ I) : Tendsto (fun g : Γ => (g⁻¹ • w).1.2 i) l (𝓝 (z.1.2 i)) ↔
        Tendsto (fun g : Γ => ((g⁻¹ • w).1.2 i).1) l (𝓝 (z.1.2 i).1) :=
      tendsto_subtype_rng
    have hx := (hc x).mp (tendsto_pi_nhds.mp ht.fst_nhds.snd_nhds i)
    apply (hc y).mpr
    simp only [col] at hx ⊢
    exact coordinate hl (h.2.1 i) hx
  · apply tendsto_pi_nhds.mpr
    intro i
    have hx := tendsto_pi_nhds.mp ht.snd_nhds i
    change Tendsto (fun g : Γ => (g⁻¹ • y).2 i) l (𝓝 (z.2 i))
    simp only [prob] at hx ⊢
    exact coordinate hl (h.2.2 i) hx

variable [Fintype I] {W : Type} [TopologicalSpace W] [MulAction Γ W]
    {s : I → Γ} {L : Index Γ → Layer Γ}

/-- A single seed with compact orbit closure, admissible at every precision. -/
theorem compact_seed [Countable Γ] [Infinite Γ] (h : Seeds Γ (Inputs Γ I) (valid s L)) :
    ∃ x : Inputs Γ I, (∀ r > 0, x ∈ valid s L r) ∧
      ∃ K : Set (Inputs Γ I), IsCompact K ∧ ∀ g : Γ, g⁻¹ • x ∈ K := by
  obtain ⟨Z,_,_,_,_,hf,_⟩ := rational_free_charge Γ
  obtain ⟨A,_,_,_,_,_,_,k,hk,inside⟩ := h Z hf
  let a := Classical.arbitrary (Z × A)
  exact ⟨k a,fun r hr => inside r hr a,range k,isCompact_range k.continuous,
    fun g => ⟨g⁻¹ • a,hk _ _⟩⟩

omit [Group Γ] in
private theorem test_limit {V : Type} [TopologicalSpace V] {l : Filter Γ}
    {x y : Γ → V} {z : V} (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z))
    {O : Set V} (ho : IsClopen O) : ∀ᶠ g in l, (x g ∈ O ↔ y g ∈ O) := by
  by_cases h : z ∈ O
  · filter_upwards [hx (ho.isOpen.mem_nhds h),hy (ho.isOpen.mem_nhds h)] with g h₁ h₂
    exact iff_of_true h₁ h₂
  · have hc := ho.compl.isOpen.mem_nhds (show z ∈ Oᶜ from h)
    filter_upwards [hx hc,hy hc] with g h₁ h₂
    exact iff_of_false h₁ h₂

/-- §3.4(iii). A pair in the prescribed clopens works for all finite tests. -/
theorem changes [Countable Γ] [Infinite Γ] (hs : Seeds Γ (Inputs Γ I) (valid s L))
    (Y : SubMulAction Γ W) (i : Stage Γ (Inputs Γ I) W (valid s L))
    (hy : (Y : Set W) = closure (i.f '' valid s L i.r)) : FiniteChanges Γ Y := by
  obtain ⟨x,hx,K,hK,hg⟩ := compact_seed hs
  have meet (U : Set Y) (hu : IsClopen U) (hne : U.Nonempty) :
      ∃ y : Y, y ∈ U ∧ ∃ u, Changed x u ∧ i.f u = y.val := by
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu.isOpen
    obtain ⟨w,hw⟩ := hne
    have hw' : w.val ∈ closure (i.f '' valid s L i.r) := hy ▸ w.property
    obtain ⟨_,hv',p,hp,rfl⟩ := mem_closure_iff.mp hw' V hv hw
    obtain ⟨u,hu,hu',hc⟩ := patch (hx i.r i.pos) hp
      ((hv.preimage i.f.continuous).mem_nhds (show p ∈ i.f ⁻¹' V from hv'))
    have e : i.f u ∈ (Y : Set W) := by rw [hy]; exact subset_closure ⟨u,hu',rfl⟩
    exact ⟨⟨_,e⟩,hu,u,hc,rfl⟩
  intro U V hu hv hu' hv'
  obtain ⟨a,ha,p,hp,ep⟩ := meet U hu hu'
  obtain ⟨b,hb,q,hq,eq⟩ := meet V hv hv'
  refine ⟨a,ha,b,hb,fun O ho => ?_⟩
  apply mem_iff_ultrafilter.mpr
  intro l hl
  obtain ⟨z,_,hz⟩ := hK.ultrafilter_le_nhds' (l.map (fun g : Γ => g⁻¹ • x))
    (show _ from Ultrafilter.mem_map.mpr (show _ ∈ l from
      show (fun g : Γ => g⁻¹ • x) ⁻¹' K ∈ (l : Filter Γ) from Eventually.of_forall hg))
  have hlim : Tendsto (fun g : Γ => g⁻¹ • x) (l : Filter Γ) (𝓝 z) := hz
  have tend (a : Y) (p : Inputs Γ I) (hp : Changed x p) (ep : i.f p = a.val) :
      Tendsto (fun g : Γ => (g⁻¹ • a).val) (l : Filter Γ) (𝓝 (i.f z)) := by
    have h := (i.f.continuous.tendsto z).comp (hp.transfer hl hlim)
    exact h.congr (fun g => (i.eqv _ _).trans (congrArg (g⁻¹ • ·) ep))
  have ha' := tend a p hp ep
  have hb' := tend b q hq eq
  have hc : IsClosed (Y : Set W) := hy.symm ▸ isClosed_closure
  have hz' : i.f z ∈ (Y : Set W) :=
    hc.mem_of_tendsto ha' (Eventually.of_forall fun g => (g⁻¹ • a).property)
  exact test_limit (z := (⟨_,hz'⟩ : Y)) (x := fun g : Γ => g⁻¹ • a)
    (y := fun g : Γ => g⁻¹ • b) (tendsto_subtype_rng.mpr ha') (tendsto_subtype_rng.mpr hb') ho

end Paper6.Base
