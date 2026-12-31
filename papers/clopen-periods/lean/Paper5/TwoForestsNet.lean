import Paper5.TwoForestsCycles
import Paper5.Filtration

/-! # The compact space of cycle-breaking choices and its charge (§8.2) -/

noncomputable section

namespace Paper5.Arrows
open Classical TopologicalSpace Filter Topology

/-- Each pair of a vertex and a label has an endpoint, locally constant
in the base point. The joint map into the set of endpoints is injective. -/
structure Net (Γ X V C : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] [MulAction Γ V] where
  edge : X → V → Bool → C → V
  lc : ∀ v b c, IsLocallyConstant fun x => edge x v b c
  eqv : ∀ (g : Γ) x v b c, edge (g • x) (g • v) b c = g • edge x v b c
  inj : ∀ x, Unique (edge x)

namespace Net

variable {Γ X V C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [MulAction Γ V]
  (D : Net Γ X V C)

abbrev Choices := {p : X × (V → Bool) // Permitted (D.edge p.1) p.2}

def proj : C(D.Choices, X) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtypeVal⟩

def bit (v : V) : Clopens D.Choices :=
  ⟨{z | z.val.2 v = false}, (isClopen_discrete ({false} : Set Bool)).preimage
    ((continuous_apply v).comp (continuous_snd.comp continuous_subtypeVal))⟩

variable [Finite C]

theorem edgeNear (x : X) (s : Finset V) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ s, ∀ b c, D.edge y v b c = D.edge x v b c := by
  have e : ∀ᶠ y in 𝓝 x, ∀ v : s, ∀ b c, D.edge y v b c = D.edge x v b c :=
    eventually_all.mpr fun v => eventually_all.mpr fun b => eventually_all.mpr fun c =>
      (D.lc v b c).eventually_eq x
  exact e.mono fun _ h v hv => h ⟨v,hv⟩

theorem closed : IsClosed {p : X × (V → Bool) | Permitted (D.edge p.1) p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  change ¬Permitted (D.edge p.1) p.2 at hp
  unfold Permitted at hp
  push Not at hp
  obtain ⟨s, hs, h⟩ := hp
  have hb : ∀ᶠ q : X × (V → Bool) in 𝓝 p, ∀ v : s, q.2 v = p.2 v :=
    eventually_all.mpr fun v => by
      have h : Continuous fun q : X × (V → Bool) => q.2 v := (continuous_apply v.val).comp continuous_snd
      exact ((isOpen_discrete ({p.2 v} : Set Bool)).preimage h).mem_nhds (x := p) rfl
  filter_upwards [hb, continuous_fst.continuousAt.eventually (D.edgeNear p.1 s)] with q b e
  intro bad
  apply bad s hs
  intro v hv
  rw [show q.2 v = p.2 v from b ⟨v,hv⟩]
  exact (h _ hv).imp fun c hc => by rw [e v hv]; exact hc

instance [CompactSpace X] : CompactSpace D.Choices := isCompact_iff_compactSpace.mp D.closed.isCompact

def weight (s : Finset V) : C(X,ℤ) where
  toFun x := moment (D.edge x) s
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [D.edgeNear x s] with y h
    have e : Clear (D.edge y) s ↔ Clear (D.edge x) s := by
      constructor
      · intro e t ht hn f
        exact e t ht hn fun v hv => (f _ hv).imp fun c hc => by rw [h _ (ht hv)]; exact hc
      · intro e t ht hn f
        exact e t ht hn fun v hv => (f _ hv).imp fun c hc => by rw [← h _ (ht hv)]; exact hc
    simp only [moment,e]

@[simp] theorem weight_empty : D.weight ∅ = 1 := by
  ext x
  change moment (D.edge x) ∅ = 1
  simp [moment, Clear]

omit [Finite C] in
/-- Equivariance of finite cycles. -/
theorem cycle_iff (g : Γ) (x : X) (β : V → Bool) (s : Finset V) :
    (∀ v ∈ s.image (g • ·), ∃ c, D.edge (g • x) v (β (g⁻¹ • v)) c ∈ s.image (g • ·)) ↔
    (∀ v ∈ s, ∃ c, D.edge x v (β v) c ∈ s) := by
  have eq (w : V) : g • w ∈ s.image (g • ·) ↔ w ∈ s := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨a,ha,e⟩ => (MulAction.injective g e) ▸ ha, fun hw => ⟨_,hw,rfl⟩⟩
  simp only [Finset.forall_mem_image, inv_smul_smul, D.eqv, eq]

omit [Finite C] in
theorem equiv (g : Γ) (x : X) (β : V → Bool) (h : Permitted (D.edge x) β) :
    Permitted (D.edge (g • x)) (fun v => β (g⁻¹ • v)) := by
  intro t ht he
  let s := t.image (g⁻¹ • ·)
  have hs : s.image (g • ·) = t := by simp [s,Finset.image_image,Function.comp_def]
  rw [← hs] at he
  exact h s (ht.image _) ((D.cycle_iff g x β s).mp he)

instance : MulAction Γ D.Choices where
  smul g z := ⟨(g • z.val.1,fun v => z.val.2 (g⁻¹ • v)),D.equiv g _ _ z.property⟩
  one_smul z := by
    apply Subtype.ext
    change ((1 : Γ) • z.val.1,fun v => z.val.2 ((1 : Γ)⁻¹ • v)) = z.val
    simp
  mul_smul g h z := by
    apply Subtype.ext
    change ((g*h) • z.val.1,fun v => z.val.2 ((g*h)⁻¹ • v)) =
      (g • h • z.val.1,fun v => z.val.2 (h⁻¹ • g⁻¹ • v))
    simp [mul_smul]

instance [ContinuousConstSMul Γ X] : ContinuousConstSMul Γ D.Choices where
  continuous_const_smul g := ((continuous_const_smul g |>.comp D.proj.continuous).prodMk
    (continuous_pi fun v => (continuous_apply (g⁻¹ • v)).comp
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

omit [Finite C] in
theorem clear_smul (g : Γ) (x : X) (s : Finset V) :
    Clear (D.edge x) s → Clear (D.edge (g • x)) (s.image (g • ·)) := by
  intro h t ht hn he
  let u := t.image (g⁻¹ • ·)
  have hu : u.image (g • ·) = t := by simp [u,Finset.image_image,Function.comp_def]
  have sub : u ⊆ s := by
    apply (Finset.image_mono (f := (g⁻¹ • ·)) ht).trans
    simp [Finset.image_image,Function.comp_def]
  rw [← hu] at he
  exact h u sub (hn.image _) ((D.cycle_iff g x (fun _ => false) u).mp he)

theorem weight_smul [ContinuousConstSMul Γ X] (g : Γ) (s : Finset V) :
    D.weight (s.image (g⁻¹ • ·)) = pull g (D.weight s) := by
  ext x
  have e : Clear (D.edge x) (s.image (g⁻¹ • ·)) ↔ Clear (D.edge (g • x)) s := by
    constructor
    · intro h
      simpa [Finset.image_image,Function.comp_def] using D.clear_smul g _ _ h
    · intro h
      simpa using D.clear_smul g⁻¹ _ _ h
  change moment _ _ = moment _ _
  simp only [moment,e]

end Net
end Paper5.Arrows
