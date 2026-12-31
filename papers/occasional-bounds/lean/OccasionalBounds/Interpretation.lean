import OccasionalBounds.Windows
import Mathlib.Data.Set.Card

/-!
# Sections 1–3. The meaning of the overlap and restriction conditions

Count cells by the image in the quotient, including the cases of an empty
set or infinitely many cells. On a measurable saturated domain, the ambient
form of an exhaustion is equivalent to hyperfiniteness on the subtype.
-/

open Set

namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X} {p : X → Prop}

/-- Equations (3)–(4). `Few` counts distinct cells and does not count a
repeated occurrence of a point or cell twice. -/
theorem few_iff_encard (P : Part X) (q : ℕ) (A : Set X) :
    Few P q A ↔ (Quotient.mk P.toSetoid '' A).encard ≤ q := by
  have hn (a : ℕ∞) : a ≤ ↑q ↔ ¬ ↑(q + 1) ≤ a := by
    cases a with
    | top => simp
    | coe k => rw [Nat.cast_le, not_le, Nat.cast_lt, Nat.lt_succ_iff]
  rw [hn, Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro h ⟨f, hf, hinj⟩
    choose z hz he using hf
    obtain ⟨i, j, hij, hP⟩ := h z hz
    exact hij (hinj ((he i).symm.trans ((Quotient.sound hP).trans (he j))))
  · intro h z hz
    by_contra hbad
    refine h ⟨fun i => Quotient.mk P.toSetoid (z i), fun i => ⟨z i, hz i, rfl⟩, ?_⟩
    intro i j he
    by_contra hij
    exact hbad ⟨i, j, hij, Quotient.exact he⟩

namespace Part

/-- Pull a finite stage back along the inclusion of the domain. -/
def onSubtype (P : Part X) (p : X → Prop) : Part (Subtype p) where
  toSetoid := Setoid.comap Subtype.val P.toSetoid
  test := P.test.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))
  fin x := (P.fin x.val).preimage Subtype.val_injective.injOn

/-- Push a finite stage on the subtype out to the whole space by adding
singleton classes off the domain. -/
def addSingletons [MeasurableEq X] (hp : Measurable p) (P : Part (Subtype p)) : Part X where
  r x y := x = y ∨ ∃ hx : p x, ∃ hy : p y, P.r ⟨x, hx⟩ ⟨y, hy⟩
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx, P.iseqv.symm h⟩
    · rintro x y z (rfl | ⟨hx, hy, h⟩) hyz
      · exact hyz
      rcases hyz with rfl | ⟨_, hz, k⟩
      · exact Or.inr ⟨hx, hy, h⟩
      · exact Or.inr ⟨hx, hz, P.iseqv.trans h k⟩
  test := by
    refine (measurable_fst.eq measurable_snd).or ?_
    have emb : MeasurableEmbedding (Subtype.val : Subtype p → X) :=
      MeasurableEmbedding.subtypeVal hp.setOf
    have he : (fun z : X × X => ∃ hx : p z.1, ∃ hy : p z.2, P.r ⟨z.1, hx⟩ ⟨z.2, hy⟩) =
        fun z => z ∈ Prod.map Subtype.val Subtype.val ''
          {t : Subtype p × Subtype p | P.r t.1 t.2} := by
      funext z
      apply propext
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), h, rfl⟩
      · rintro ⟨⟨x, y⟩, h, rfl⟩
        exact ⟨x.property, y.property, h⟩
    rw [he]
    exact ((emb.prodMap emb).measurableSet_image' P.test.setOf).mem
  fin x := by
    by_cases hx : p x
    · refine ((P.fin ⟨x, hx⟩).image Subtype.val).subset ?_
      rintro y (rfl | ⟨_, hy, h⟩)
      · exact ⟨⟨x, hx⟩, P.iseqv.refl _, rfl⟩
      · exact ⟨⟨y, hy⟩, h, rfl⟩
    · refine (Set.finite_singleton x).subset ?_
      rintro y (rfl | ⟨h, _⟩)
      · exact Set.mem_singleton _
      · exact absurd h hx

end Part

/-- The ambient exhaustion always restricts to the induced relation on the subtype. -/
theorem OnDomain.hyperfinite (h : OnDomain E p) :
    Hyperfinite (Setoid.comap (Subtype.val : Subtype p → X) E) := by
  obtain ⟨_, H, hH⟩ := h
  exact ⟨⟨fun n => (H.stage n).onSubtype p, fun n x y h => H.step n x.val y.val h⟩,
    fun x y => hH x.val x.property y.val⟩

/-- For a saturated domain the two formulations agree, including measurability. -/
theorem onDomain_iff_subtype [MeasurableEq X] (sat : ∀ x y, p x → E.r x y → p y) :
    OnDomain E p ↔ Measurable p ∧ Hyperfinite (Setoid.comap (Subtype.val : Subtype p → X) E) := by
  refine ⟨fun h => ⟨h.1, h.hyperfinite⟩, ?_⟩
  rintro ⟨hp, H, hH⟩
  refine ⟨hp, ⟨fun n => Part.addSingletons hp (H.stage n), ?_⟩, ?_⟩
  · rintro n x y (rfl | ⟨hx, hy, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hy, H.step n _ _ h⟩
  · intro x hx y
    constructor
    · intro h
      have hy := sat x y hx h
      obtain ⟨n, hn⟩ := (hH ⟨x, hx⟩ ⟨y, hy⟩).mp h
      exact ⟨n, Or.inr ⟨hx, hy, hn⟩⟩
    · rintro ⟨n, rfl | ⟨_, hy, h⟩⟩
      · exact E.iseqv.refl _
      · exact (hH ⟨x, hx⟩ ⟨y, hy⟩).mpr ⟨n, h⟩

/-- In particular this applies on each saturation in Theorems A and B. -/
theorem onDomain_sat_iff [MeasurableEq X] :
    OnDomain E (Sat E p) ↔ Measurable (Sat E p) ∧
      Hyperfinite (Setoid.comap (Subtype.val : Subtype (Sat E p) → X) E) := by
  apply onDomain_iff_subtype
  rintro x y ⟨z, hxz, hz⟩ hxy
  exact ⟨z, E.iseqv.trans (E.iseqv.symm hxy) hxz, hz⟩

end OccasionalBounds
