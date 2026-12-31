import Paper5.TwoForestsBorel

/-! # Compact spaces of reorientations in §8.4 -/

noncomputable section
namespace Paper5.Arrows.Family
open Classical TopologicalSpace Filter Topology

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n k : ℕ} (A : Family Γ X n k)
local notation "W" => Site Γ (Levels n)

/-- Recording the bit at the terminal vertex of each edge. -/
abbrev Omega := {p : X × (W → Bool) // A.Valid p.1 p.2}

def proj : C(A.Omega,X) := ⟨fun p => p.val.1,continuous_fst.comp continuous_subtypeVal⟩

theorem good (p : A.Omega) (g : Γ) :
    A.Valid (g • p.val.1) (fun v => p.val.2 (g⁻¹ • v)) := by
  constructor
  · intro v hv
    obtain ⟨w,c,he⟩ := p.property.1 _ hv
    exact ⟨g • w,c,by rw [A.eqv,he,smul_inv_smul]⟩
  · intro v
    have h (c) : g⁻¹ • A.edge (g • p.val.1) v c = A.edge p.val.1 (g⁻¹ • v) c := by
      rw [← A.eqv,inv_smul_smul]
    simp only [h]
    exact p.property.2 _

instance : MulAction Γ A.Omega where
  smul g p := ⟨(g • p.val.1,fun v => p.val.2 (g⁻¹ • v)),A.good p g⟩
  one_smul p := by
    apply Subtype.ext
    change ((1 : Γ) • p.val.1,fun v => p.val.2 ((1 : Γ)⁻¹ • v)) = p.val
    simp
  mul_smul g h p := by
    apply Subtype.ext
    change ((g*h) • p.val.1,fun v => p.val.2 ((g*h)⁻¹ • v)) =
      (g • h • p.val.1,fun v => p.val.2 (h⁻¹ • g⁻¹ • v))
    simp [mul_smul]

instance [ContinuousConstSMul Γ X] : ContinuousConstSMul Γ A.Omega where
  continuous_const_smul g := ((continuous_const_smul g |>.comp A.proj.continuous).prodMk
    (continuous_pi fun v => (continuous_apply (g⁻¹ • v)).comp
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

def select (x : X) : A.Omega := ⟨(x,A.bits x), A.bits_valid x⟩

theorem select_eqv (g : Γ) (x : X) : A.select (g • x) = g • A.select x := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun v => ?_)
  change A.bits (g • x) v = A.bits x (g⁻¹ • v)
  simpa using A.bits_eqv g x (g⁻¹ • v)

theorem select_measurable [Countable Γ] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Measurable A.select :=
  (measurable_id.prodMk A.bits_measurable).subtype_mk

instance [Nonempty X] : Nonempty A.Omega := Nonempty.map A.select ‹Nonempty X›

instance [Countable Γ] [MetrizableSpace X] : MetrizableSpace A.Omega :=
  (Topology.IsEmbedding.subtypeVal (p := fun p : X × (W → Bool) =>
    A.Valid p.1 p.2)).metrizableSpace

variable [CompactSpace X]

theorem radius : ∃ T : Set Γ, T.Finite ∧ ∀ x w c,
    w.pos⁻¹ * (A.edge x w c).pos ∈ T := by
  obtain ⟨T,ht,h⟩ := A.finite_orbits
  exact ⟨Site.pos '' T,ht.image _,fun x w c => ⟨_,h x w c,rfl⟩⟩

theorem incoming_closed (v : W) : IsClosed {x | ∃ w c, A.edge x w c = v} := by
  obtain ⟨T,ht,h⟩ := A.radius
  let _ : Fintype T := ht.fintype
  have eq : {x | ∃ w c, A.edge x w c = v} =
      ⋃ g : T, ⋃ l, ⋃ c, {x | A.edge x ⟨v.pos * g.val⁻¹,l⟩ c = v} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨w,c,rfl⟩
      exact ⟨⟨_,h x w c⟩,w.layer,c,by simp⟩
    · rintro ⟨g,l,c,e⟩
      exact ⟨_,c,e⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => (A.lc _ _).isClosed_fiber v

theorem closed : IsClosed {p : X × (W → Bool) | A.Valid p.1 p.2} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  change ¬A.Valid p.1 p.2 at hp
  have fix (v : W) : ∀ᶠ q : X × (W → Bool) in 𝓝 p, q.2 v = p.2 v :=
    by
      have e : Continuous fun q : X × (W → Bool) => q.2 v := (continuous_apply v).comp continuous_snd
      exact ((isOpen_discrete ({p.2 v} : Set Bool)).preimage e).mem_nhds (x := p) rfl
  unfold Valid at hp
  push Not at hp
  by_cases h : ∀ v, p.2 v = true → ∃ w c, A.edge p.1 w c = v
  · obtain ⟨v,hv⟩ := hp h
    have head : ∀ᶠ q : X × (W → Bool) in 𝓝 p,
        ∀ c, q.2 (A.edge q.1 v c) = p.2 (A.edge p.1 v c) := by
      refine eventually_all.mpr fun c => ?_
      filter_upwards [continuous_fst.continuousAt.eventually ((A.lc v c).eventually_eq p.1),
        fix (A.edge p.1 v c)] with q he hb
      rw [he,hb]
    filter_upwards [fix v,head] with q he hb
    intro ok
    apply hv
    simpa only [he,hb] using ok.2 v
  · push Not at h
    obtain ⟨v,hv,hs⟩ := h
    have hn : p.1 ∈ {x | ∃ w c, A.edge x w c = v}ᶜ := fun ⟨w,c,e⟩ => hs w c e
    filter_upwards [fix v,continuous_fst.continuousAt.eventually
      ((A.incoming_closed v).isOpen_compl.mem_nhds hn)] with q he hc
    intro ok
    exact hc (ok.1 v (he.trans hv))

instance : CompactSpace A.Omega := isCompact_iff_compactSpace.mp A.closed.isCompact

end Paper5.Arrows.Family
