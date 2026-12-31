import Paper7.PatchWireSwap

/-!
# Paper 7, §11. Assigning simultaneous prescribed outputs

The initial targets and the prescribed ones may overlap. Exchange each family
with a common reserved family instead. Both exchanges are then between
disjoint images, and the resulting composition preserves the bijection.
-/

noncomputable section
open Function Set Classical Paper7.Arrows

namespace Paper7.Patch
open Paper7.Ordering

variable {G Y D I : Type} [Group G] [MulAction G Y] {n j : ℕ}

section
variable [MeasurableSpace Y] [MeasurableSpace D]

/-- First move the old targets to reserved ones, then move these to the
desired targets. The composition has a finite list of group moves. -/
theorem replace {r : D → Y} {src : D → Y × Fin n}
    {dst tmp : D → Y × Fin (n+1)} (b : Rule Y n)
    (es : MeasurableEmbedding src) (ed : MeasurableEmbedding dst)
    (et : MeasurableEmbedding tmp)
    (hs : Moves G r src) (hd : Moves G r dst) (ht : Moves G r tmp)
    (hb : Moves G Prod.fst b)
    (old : ∀ a c, b (src a) ≠ tmp c) (new : ∀ a c, tmp a ≠ dst c) :
    ∃ u : Rule Y n, Moves G Prod.fst u ∧ ∀ a, u (src a) = dst a := by
  obtain ⟨p,hp,ep⟩ := exchange (b.measurableEmbedding.comp es) et old (hb.comp hs) ht
  obtain ⟨q,hq,eq⟩ := exchange et ed new ht hd
  refine ⟨(b.trans p).trans q,hq.comp (hp.comp hb),fun a => ?_⟩
  change q (p ((b ∘ src) a)) = dst a
  rw [ep,eq]

end

variable {U : Set Y}

def slot (g : I → G) (t : I → Fin j) (a : I × U) : Y × Fin j :=
  (g a.1 • a.2.val,t a.1)

theorem slot_moves [Finite I] (g : I → G) (t : I → Fin j) :
    Moves G (fun a : I × U => a.2.val) (slot g t) :=
  ⟨(finite_range g).toFinset,fun a => ⟨g a.1,(finite_range g).mem_toFinset.mpr
    (mem_range_self a.1),rfl⟩⟩

theorem slot_injective {g : I → G} {t : I → Fin j}
    (sep : ∀ i k, ∀ x ∈ U, ∀ y ∈ U, g i • x = g k • y → t i = t k → i = k) :
    Injective (slot (U := U) g t) := by
  rintro ⟨i,x⟩ ⟨k,y⟩ e
  have h : g i • x.val = g k • y.val := congrArg Prod.fst e
  have he := sep i k _ x.property _ y.property h (congrArg Prod.snd e)
  subst k
  exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h))

variable [MeasurableSpace Y] [MeasurableSpace I]

theorem slot_measurable [Countable I] [MeasurableSingletonClass I]
    (hg : ∀ g : G, Measurable (fun y : Y => g • y)) (g : I → G) (t : I → Fin j) :
    Measurable (slot (U := U) g t) := by
  have hp : Pairing.BorelChoice (Prod.fst : I × U → I) :=
    fun i => measurable_fst (MeasurableSet.singleton i)
  exact measurable_switch hp (fun i a => (g i • a.2.val,t i)) fun i =>
    ((hg (g i)).comp (measurable_subtypeVal.comp measurable_snd)).prodMk measurable_const

theorem slot_embedding [Countable I] [StandardBorelSpace I] [StandardBorelSpace Y]
    (hm : MeasurableSet U) (hg : ∀ g : G, Measurable (fun y : Y => g • y))
    {g : I → G} {t : I → Fin j}
    (sep : ∀ i k, ∀ x ∈ U, ∀ y ∈ U, g i • x = g k • y → t i = t k → i = k) :
    MeasurableEmbedding (slot (U := U) g t) := by
  let : StandardBorelSpace U := hm.standardBorel
  exact (slot_measurable hg g t).measurableEmbedding (slot_injective sep)

end Paper7.Patch
