import Paper9.BitExampleBase

/-! §9.6. A single positive-measure fixed set would force the
finite kernel at one stage to contain infinitely many lamps. -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace Paper9.Bits
open OrbitG

variable {G Y : Type} [Group G] [MetricSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {U : G → Set Y} (hU : ∀ (g : G) i y, g • y ∈ U (g • i) ↔ y ∈ U i)

def click (i : G) : Gamma hU :=
  ⟨flip hU i,Subgroup.subset_closure (Or.inl (mem_range_self i))⟩

def jump (g : G) : Gamma hU :=
  ⟨Homeomorph.smul (shift hU g),Subgroup.subset_closure (Or.inr (mem_range_self g))⟩

lemma click_mk (i : G) (y z) : click hU i • mk U (y,z) = mk U (y,toggle i z) :=
  changeBit_mk hU i y z

lemma jump_mk (g : G) (y z) :
    jump hU g • mk U (y,z) = mk U (g • y, fun j => z (g⁻¹ • j)) :=
  shift_mk (hU := hU) g y z

theorem click_fix (i : G) :
    {x : Space U | click hU i • x = x} = base ⁻¹' (U i)ᶜ := by
  ext x
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  change click hU i • mk U (y,z) = mk U (y,z) ↔ y ∉ U i
  rw [click_mk,mk_eq]
  constructor
  · intro h hy
    have a := h.2 i hy
    simp [toggle] at a
  intro h
  refine ⟨rfl,fun j hj => ?_⟩
  have ne : j ≠ i := fun e => h (e ▸ hj)
  simp [toggle,ne]

theorem click_inj (ne : ∀ i, (U i).Nonempty) : Function.Injective (click hU) := by
  intro i j e
  obtain ⟨y,hy⟩ := ne i
  have a := congrArg (fun g : Gamma hU => g • mk U (y,0)) e
  rw [click_mk,click_mk,mk_eq] at a
  by_contra n
  have b := a.2 i hy
  simp [toggle,n] at b

theorem conj_jump (g i : G) : jump hU g * click hU i * (jump hU g)⁻¹ =
    click hU (g*i) := by
  apply mul_right_cancel (b := jump hU g)
  rw [inv_mul_cancel_right]
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  change (jump hU g * click hU i) • mk U (y,z) = (click hU (g*i) * jump hU g) • _
  rw [mul_smul,mul_smul,click_mk,jump_mk,jump_mk,click_mk,mk_eq]
  exact ⟨rfl,fun j _ => by simp [toggle,inv_mul_eq_iff_eq_mul]⟩

def jumps : G →* Gamma hU where
  toFun := jump hU
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
    change jump hU 1 • mk U (y,z) = mk U (y,z)
    rw [jump_mk]
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
    change jump hU (g*h) • mk U (y,z) = (jump hU g * jump hU h) • mk U (y,z)
    rw [mul_smul,jump_mk,jump_mk,jump_mk]
    simp [mul_smul,mul_assoc]

theorem obstruction [Infinite G] [IsCyclic G] [Countable G]
    [CompactSpace Y] [TotallyDisconnectedSpace Y]
    [MeasurableSpace (Space U)] (op : ∀ i, IsOpen (U i)) (ne : ∀ i, (U i).Nonempty)
    (μ : Measure (Space U)) [IsProbabilityMeasure μ] [SMulInvariantMeasure (Gamma hU) (Space U) μ]
    (pos : μ (base ⁻¹' (U 1)ᶜ) ≠ 0) :
    let := metric op
    ¬ ConditionN (Gamma hU) (Space U) := by
  let := metric op
  change ¬ ConditionN (Gamma hU) (Space U)
  rintro ⟨p,h⟩
  obtain ⟨t,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  obtain ⟨i,hi⟩ := p.cover (jumps hU t)
  obtain ⟨j,hj⟩ := p.cover (click hU 1)
  let n := max i j
  have inv : SMulInvariantMeasure (p.D n) (Space U) μ :=
    ⟨fun g _ _ => measure_preimage_smul μ g.val _⟩
  let u : p.D n := ⟨click hU 1,p.inc (le_max_right _ _) hj⟩
  have mem : u ∈ p.K n := by
    by_contra no
    apply pos
    rw [← click_fix hU 1]
    apply measure_mono_null _ (h n μ inferInstance inv u no)
    intro x hx
    exact ⟨1,(p.K n).one_mem,(one_smul _ _).trans (Eq.symm hx)⟩
  have := p.normal n
  have := p.fin n
  apply infinite_univ (α := G)
  apply Set.Finite.of_finite_image _ (click_inj hU ne).injOn
  apply ((Set.toFinite (p.K n : Set (p.D n))).image (p.D n).subtype).subset
  rintro _ ⟨g,_,rfl⟩
  have hg : jump hU g ∈ p.D n := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show g ∈ Subgroup.zpowers t by rw [gen]; trivial)
    change jumps hU _ ∈ _
    rw [map_zpow]
    exact (p.D n).zpow_mem (p.inc (le_max_left _ _) hi) _
  refine ⟨_,Subgroup.Normal.conj_mem _ mem (⟨_,hg⟩ : p.D n),?_⟩
  exact (conj_jump hU g 1).trans (by rw [mul_one])

end Paper9.Bits
