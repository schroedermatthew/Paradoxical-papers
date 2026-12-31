import OccasionalBounds.Maxima
import OccasionalBounds.Parameters

/-!
# Sections 1–2. From the product theorem to coherent bounds

Pull the product exhaustion back along the graph of a coherent map. This
uses the same waiting function for the restricted exhaustion and for the
criterion testing hyperfiniteness. Only a single success per class is needed.
-/

open Set Filter

namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- The product exhaustion in Theorem B. -/
def ProductBound (E : Setoid X) : Prop :=
  ∃ L : X → Seq, Measurable L ∧
    OnDomain (ProductRel E) (Sat (ProductRel E) (fun z => Beats z.2 (L z.1)))

/-- The local conclusion of Theorem A. The same `L` works for every coherent map. -/
def LocalBound (E : Setoid X) : Prop :=
  ∃ L : X → Seq, Measurable L ∧ ∀ b : X → Seq, Coherent E b →
    OnDomain E (Sat E (fun x => Beats (b x) (L x)))

namespace Graph

/-- The graph injection keeps each pulled-back class finite. -/
def pull {b : X → Seq} (mb : Measurable b) (P : Part (X × Seq)) : Part X where
  r x y := P.r (x, b x) (y, b y)
  iseqv := ⟨fun _ => P.iseqv.refl _, fun h => P.iseqv.symm h,
    fun h k => P.iseqv.trans h k⟩
  test := P.test.comp ((measurable_fst.prodMk (mb.comp measurable_fst)).prodMk
    (measurable_snd.prodMk (mb.comp measurable_snd)))
  fin x := by
    have hi : Function.Injective (fun y => (y, b y)) := fun _ _ h => congrArg Prod.fst h
    exact (P.fin (x, b x)).preimage hi.injOn

theorem measurable_beats {b L : X → Seq} (mb : Measurable b) (mL : Measurable L) :
    Measurable fun x => Beats (b x) (L x) := by
  simp only [Beats, eventually_atTop]
  exact Measurable.not (Measurable.exists fun m => Measurable.forall fun n =>
    Measurable.imp measurable_const (measurableSet_le (mb.eval (a := n)) (mL.eval (a := n))).mem)

/-- Section 2. The graph sends the saturation of (1) into the saturated
product domain. Coherence makes the pulled-back product relation exactly `E`. -/
theorem restrict (D : Listing E) {L : X → Seq} (mL : Measurable L)
    (product : OnDomain (ProductRel E) (Sat (ProductRel E) (fun z => Beats z.2 (L z.1))))
    (b : X → Seq) (hb : Coherent E b) : OnDomain E (Sat E (fun x => Beats (b x) (L x))) := by
  obtain ⟨_, H, hH⟩ := product
  refine ⟨D.some (p := fun _ y => Beats (b y) (L y)) measurable_id
    (fun _ hy => (measurable_beats hb.1 mL).comp hy),
    ⟨fun n => pull hb.1 (H.stage n), fun n _ _ h => H.step n _ _ h⟩, ?_⟩
  rintro x ⟨z, hxz, hz⟩ y
  have hmem : Sat (ProductRel E) (fun z => Beats z.2 (L z.1)) (x, b x) :=
    ⟨(z, b z), ⟨hxz, hb.2 x z hxz⟩, hz⟩
  have he := hH _ hmem (y, b y)
  exact ⟨fun h => he.mp ⟨h, hb.2 x y h⟩, fun h => (he.mpr h).1⟩

/-- For related points, listing the values at all class members gives the
same range even though the enumerations may be different. -/
theorem same_range (D : Listing E) (L : X → Seq) {x y : X} (h : E.r x y) :
    range (fun i => L (D.atIndex x i)) = range (fun i => L (D.atIndex y i)) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := D.locate (E.iseqv.trans (E.iseqv.symm h) (D.related x i))
    exact ⟨j, congrArg L hj⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := D.locate (E.iseqv.trans h (D.related y i))
    exact ⟨j, congrArg L hj⟩

end Graph

/-- Theorem A from Theorem B, including the characterization with the very
same bound. Saturation expresses success somewhere in every class. -/
theorem of_product (D : Listing E) (h : ProductBound E) :
    ∃ L : X → Seq, Measurable L ∧
      (∀ b : X → Seq, Coherent E b → OnDomain E (Sat E (fun x => Beats (b x) (L x)))) ∧
      (Hyperfinite E ↔ ∃ b : X → Seq, Coherent E b ∧
        ∀ x, Sat E (fun y => Beats (b y) (L y)) x) := by
  obtain ⟨L, mL, hp⟩ := h
  refine ⟨L, mL, Graph.restrict D mL hp, ?_⟩
  constructor
  · intro hE
    obtain ⟨b, hb, hlt⟩ := strictBound D hE mL
    exact ⟨b, hb, fun x => ⟨x, E.iseqv.refl x,
      Maxima.beats_of_eventual_lt (Eventually.of_forall (hlt x))⟩⟩
  · rintro ⟨b, hb, hs⟩
    obtain ⟨_, H, hH⟩ := Graph.restrict D mL hp b hb
    exact ⟨H, fun x => hH x (hs x)⟩

theorem local_of_product (D : Listing E) (h : ProductBound E) : LocalBound E := by
  obtain ⟨L, mL, hl, _⟩ := of_product D h
  exact ⟨L, mL, hl⟩

/-- Corollary 1 under any hypothesis supplying the product theorem. -/
theorem nonDomination_iff (D : Listing E) (h : ProductBound E) :
    Hyperfinite E ↔ NonDomination E := by
  refine ⟨hyperfinite_nonDomination D, fun hnd => ?_⟩
  obtain ⟨L, mL, _, he⟩ := of_product D h
  obtain ⟨b, hb, hbeat⟩ := hnd (fun i x => L (D.atIndex x i))
    (fun i => mL.comp (D.borel i)) (fun _ _ hxy => Graph.same_range D L hxy)
  refine he.mpr ⟨b, hb, fun x => ⟨x, E.iseqv.refl x, ?_⟩⟩
  simpa only [D.first] using hbeat x 0

/-- Section 1, comparison. Borel boundedness and Borel non-domination are
equivalent whenever the product conclusion holds. -/
theorem bounded_iff (D : Listing E) (h : ProductBound E) : Bounded E ↔ NonDomination E :=
  ⟨bounded_nonDomination, fun hn => hyperfinite_bounded D ((nonDomination_iff D h).mpr hn)⟩

theorem hyperfinite_iff_bounded (D : Listing E) (h : ProductBound E) :
    Hyperfinite E ↔ Bounded E :=
  (nonDomination_iff D h).trans (bounded_iff D h).symm

end OccasionalBounds
