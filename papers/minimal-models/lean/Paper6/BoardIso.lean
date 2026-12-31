import Paper6.BoardDecode

/-! # Equivariant Borel isomorphisms over the marked image (§7.3)

The input is the canonical solution of (18), one row at a time.
We construct the map into the retained model and the reverse injection. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}

def readAll (X : SubMulAction Γ P.space) (I : Rows) (x : model X I) :
    marked X × (Site Γ → Bits) × (∀ k : I, Γ → Ltr F (ix k.val)) :=
  (forget X I x,label X I x,fun k v => x.val.2.2 k v)

theorem readAll_inj (X : SubMulAction Γ P.space) (I : Rows) : Injective (readAll X I) := by
  intro x y e
  obtain ⟨b,h⟩ := Prod.mk.inj e
  obtain ⟨c,f⟩ := Prod.mk.inj h
  exact Subtype.ext (Prod.ext (congrArg Subtype.val b) (Prod.ext
    (funext fun k => funext fun v => congrFun c (k,v)) f))

variable [MeasurableSpace (marked X)] [BorelSpace (marked X)]
  [∀ I, MeasurableSpace (model X I)] [∀ I, BorelSpace (model X I)]

theorem readAll_meas (I : Rows) : Measurable (readAll X I) := by
  refine (forget X I).continuous.measurable.prodMk ((label_meas I).prodMk
    (Measurable.of_eval fun k => Measurable.of_eval fun v => ?_))
  have h : Continuous (fun x : model X I => x.val.2.2 k v) :=
    (Track.read v).comp ((continuous_apply k).comp continuous_subtypeVal.snd.snd)
  exact h.measurable

/-- A simultaneous choice of the solutions in (18). -/
structure Canonical (J : ℕ → Shape Γ) (w : ℕ → P.space) (X : SubMulAction Γ P.space)
    [MeasurableSpace (marked X)] where
  row : ∀ k, marked X → Track Γ (Ltr F k)
  legal : ∀ k r, fits P J w r.val k (row k r)
  meas : ∀ k v, Measurable fun r => row k r v
  eqv : ∀ k (g : Γ) r, row k (g • r) = g • row k r

namespace Limit
variable (H : Limit D J E w X) (a : Canonical J w X)
include H a

theorem add_rows (I : Rows) [Nonempty X] [Countable Γ]
    [StandardBorelSpace (model X I)] [StandardBorelSpace (marked X)] :
    ∃ u : model X ∅ → model X I, Measurable u ∧
      (∀ (g : Γ) x, u (g • x) = g • u x) ∧
      (∀ x, forget X I (u x) = forget X ∅ x) ∧
      ∀ x, label X I (u x) = label X ∅ x := by
  let _ : Nonempty (model X I) := Nonempty.map (project X I) inferInstance
  let r := forget X ∅
  let add := fun x : model X ∅ => (r x,label X ∅ x,
    fun (k : I) v => a.row (ix k.val) (r x) v)
  have lands (x) : add x ∈ range (readAll X I) := by
    obtain ⟨y,rfl⟩ := onto X ∅ x
    obtain ⟨z,hz⟩ := H.put y _ _ (fun _ _ _ => rfl)
      (fun k => a.legal k (toMarked X y))
    refine ⟨project X I z,?_⟩
    have l := congrArg (fun u : Raw Γ B F => fun t : Site Γ => u.2.1 t.1 t.2) hz
    have f := congrArg (fun u : Raw Γ B F => fun (k : I) v => u.2.2 (ix k.val) v) hz
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hz)) (Prod.ext l f)
  let _ : ∀ k, StandardBorelSpace (Ltr F k) := fun k => by infer_instance
  let _ : ∀ k : I, StandardBorelSpace (Γ → Ltr F (ix k.val)) := fun k => by infer_instance
  let _ : StandardBorelSpace (∀ k : I, Γ → Ltr F (ix k.val)) := by infer_instance
  let _ : StandardBorelSpace (Site Γ → Bits) := by infer_instance
  have emb := (readAll_meas (X := X) I).measurableEmbedding (readAll_inj X I)
  let u := emb.invFun ∘ add
  have hu (x) : readAll X I (u x) = add x := by
    obtain ⟨y,e⟩ := lands x
    unfold u
    rw [comp_apply,← e,emb.leftInverse_invFun]
  have ma : Measurable add := r.continuous.measurable.prodMk ((label_meas ∅).prodMk
    (Measurable.of_eval fun k => Measurable.of_eval fun v =>
      (a.meas (ix k.val) v).comp r.continuous.measurable))
  refine ⟨u,emb.measurable_invFun.comp ma,?_,fun x => (Prod.mk.inj (hu x)).1,
    fun x => (Prod.mk.inj (Prod.mk.inj (hu x)).2).1⟩
  intro g x
  apply readAll_inj X I
  rw [hu]
  obtain ⟨b,h⟩ := Prod.mk.inj (hu x)
  obtain ⟨c,f⟩ := Prod.mk.inj h
  refine Prod.ext (congrArg (fun z => g • z) b.symm) (Prod.ext ?_ ?_)
  · funext t
    exact congrFun c.symm (g⁻¹ • t)
  · funext k v
    change a.row (ix k.val) (g • r x) v = _
    rw [a.eqv]
    exact congrFun (congrFun f.symm k) (g⁻¹*v)

/-- §7.3 on all points of the two projections, for every retained set. -/
theorem iso (I : Rows) [Nonempty X] [Countable Γ]
    [∀ K, StandardBorelSpace (model X K)] [StandardBorelSpace (marked X)] :
    ∃ e : model X ∅ ≃ᵐ model X I, (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, forget X I (e x) = forget X ∅ x := by
  let _ : ∀ K, Nonempty (model X K) := fun K => Nonempty.map (project X K) inferInstance
  obtain ⟨u,mu,eu,bu,lu⟩ := H.add_rows a I
  refine isomorphism_of_codes (forget X ∅) (forget X I) (label X ∅) (label X I)
    (fun r => active J I r.val) (width F) (word J w X I)
    (forget X ∅).continuous.measurable (forget X I).continuous.measurable
    (label_meas ∅) (label_meas I) (fun t => (active_closed J X I t).measurableSet)
    (word_meas J w X I) (pi_shift X ∅) (pi_shift X I) (label_shift ∅) (label_shift I)
    ?_ (fun _ _ => rfl) (word_shift J w X I) (word_bound J w X I)
    (empty_inj X) (H.recover I) (H.repack I) u mu eu bu lu
  intro g r t
  exact and_congr Iff.rfl (not_congr (covered_shift J r.val g t.1 t.2))

end Limit
end Paper6.Board
