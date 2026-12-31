import Paper7.LayerRecursionBase
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Set.Finite.Lemmas

/-! # Paper 7, §14.3. Borel representatives of the finite label classes -/

noncomputable section
open Function Set MeasureTheory
namespace Paper7.Layer

variable {G I : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    (j : I → Cyclic n × G →* G)

private def least (w : List I) (x z : free G) : Prop :=
  (∃ a ∈ H j w, a • x = z) ∧
    ∀ a ∈ H j w, embeddingReal (free G) z ≤ embeddingReal (free G) (a • x)

private theorem exists_least (w : List I) (x : free G) : ∃ z, least j w x z := by
  obtain ⟨a,ha,h⟩ := Set.exists_min_image (H j w : Set G)
    (fun g => embeddingReal (free G) (g • x)) (H_finite j w) ⟨1,(H j w).one_mem⟩
  exact ⟨_,⟨a,ha,rfl⟩,h⟩

/-- The Borel order is induced by one measurable embedding into the reals. -/
def rep (w : List I) (x : free G) := (exists_least j w x).choose

private theorem rep_least (w : List I) (x : free G) : least j w x (rep j w x) :=
  (exists_least j w x).choose_spec

theorem rep_mem (w : List I) (x : free G) :
    ∃ a ∈ H j w, a • x = rep j w x := (rep_least j w x).1

private theorem rep_of_least {w : List I} {x z : free G} (hz : least j w x z) :
    rep j w x = z := by
  apply (measurableEmbedding_embeddingReal (free G)).injective
  apply le_antisymm
  · obtain ⟨a,ha,rfl⟩ := hz.1
    exact (rep_least j w x).2 a ha
  · obtain ⟨a,ha,e⟩ := rep_mem j w x
    rw [← e]
    exact hz.2 a ha

theorem rep_invariant : ClassInvariant j (rep j) := by
  intro w g hg x
  apply rep_of_least
  constructor
  · obtain ⟨a,ha,e⟩ := rep_mem j w x
    exact ⟨a*g⁻¹,(H j w).mul_mem ha ((H j w).inv_mem hg),by rw [mul_smul,inv_smul_smul,e]⟩
  · intro a ha
    rw [← mul_smul]
    exact (rep_least j w x).2 _ ((H j w).mul_mem ha hg)

theorem rep_eq_iff (w : List I) (x y : free G) :
    rep j w x = rep j w y ↔ ∃ g ∈ H j w, g • x = y := by
  constructor
  · intro e
    obtain ⟨a,ha,ea⟩ := rep_mem j w x
    obtain ⟨b,hb,eb⟩ := rep_mem j w y
    exact ⟨b⁻¹*a,(H j w).mul_mem ((H j w).inv_mem hb) ha,
      by rw [mul_smul,ea,e,← eb,inv_smul_smul]⟩
  · rintro ⟨g,hg,rfl⟩
    exact (rep_invariant j w g hg x).symm

@[simp] theorem rep_rep (w : List I) (x : free G) : rep j w (rep j w x) = rep j w x :=
  ((rep_eq_iff j w x _).mpr (rep_mem j w x)).symm

@[simp] theorem rep_nil (x : free G) : rep j [] x = x := by
  obtain ⟨g,hg,e⟩ := rep_mem j [] x
  rw [H_nil,Subgroup.mem_bot] at hg
  rw [← e,hg,one_smul]

theorem measurable_rep (w : List I) : Measurable (rep j w) := by
  have ma (g : G) : Measurable (fun x : free G => g • x) :=
    (continuous_const_smul g).measurable
  let t (g : G) := fun x : free G => embeddingReal (free G) (g • x)
  have mt (g : G) : Measurable (t g) := (measurable_embeddingReal _).comp (ma g)
  intro S hS
  have eq : rep j w ⁻¹' S = ⋃ g : H j w,
      {x | g.val • x ∈ S} ∩ ⋂ a : H j w, {x | t g.val x ≤ t a.val x} := by
    ext x
    constructor
    · intro h
      obtain ⟨g,hg,e⟩ := rep_mem j w x
      refine mem_iUnion.mpr ⟨⟨g,hg⟩,?_,mem_iInter.mpr fun a => ?_⟩
      · change g • x ∈ S
        rwa [e]
      · change embeddingReal _ (g • x) ≤ _
        rw [e]
        exact (rep_least j w x).2 _ a.property
    · intro h
      obtain ⟨g,hg,low⟩ := mem_iUnion.mp h
      have e : rep j w x = g.val • x := rep_of_least j
        ⟨⟨_,g.property,rfl⟩,fun a ha => mem_iInter.mp low ⟨a,ha⟩⟩
      rw [mem_preimage,e]
      exact hg
  rw [eq]
  exact MeasurableSet.iUnion fun g => (ma g.val hS).inter
    (MeasurableSet.iInter fun a => measurableSet_le (mt g.val) (mt a.val))

theorem rep_snoc (w : List I) (i : I) (x : free G) :
    rep j (w ++ [i]) (rep j w x) = rep j (w ++ [i]) x := by
  obtain ⟨a,ha,e⟩ := rep_mem j w x
  rw [← e]
  exact rep_invariant j _ a (H_le j w i ha) _

/-- The parents of the class at x are exactly the cyclic translates
read at the preceding level. The old representative can be arbitrary. -/
theorem rep_snoc_fiber (w : List I) (i : I) (x y : free G) :
    rep j (w ++ [i]) y = rep j (w ++ [i]) x ↔
      ∃ b, rep j w y = rep j w (arm j w i b • x) := by
  constructor
  · intro e
    obtain ⟨g,hg,rfl⟩ := (rep_eq_iff j _ _ _).mp e.symm
    obtain ⟨a,ha,b,rfl⟩ := (H_snoc j w i g).mp hg
    exact ⟨b,by rw [mul_smul]; exact rep_invariant j _ a ha _⟩
  · rintro ⟨b,e⟩
    rw [← rep_snoc j w i y,e,rep_snoc]
    exact rep_invariant j _ _ (arm_mem j w i b) x

end Paper7.Layer
