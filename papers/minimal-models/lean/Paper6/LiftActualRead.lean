import Paper6.LiftActualRules

/-! # Reading the two copy equations on a projected board (§4.4)

The projection to one row and the base commutes with translation.
Reading the slots through this projection therefore commutes with
forming the divergence, including the incoming arrow test. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5 Paper5.Exterior Paper6.Board Paper6.Flow

variable {Γ X Y : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [TopologicalSpace Y] [MulAction Γ Y] {m n ℓ k : ℕ}
  (A : Graph Γ X n ℓ) (d : Basis Γ m) (q : ℕ)
  (π : C(Y,X)) (eπ : ∀ (g : Γ) y, π (g • y) = g • π y)
  (r : C(Y,Row Γ m n k)) (er : ∀ (g : Γ) y, r (g • y) = g • r y)

include er in
theorem read_div (b : Bool) (f : Fin (k+1) → Index m → C(Y,ℤ))
    (a : Fin (k+1) → Fin n → C(Y,ℤ))
    (hf : ∀ i j y, (r y 1 (b,i,Sum.inl j)).val = f i j y)
    (ha : ∀ i t y, (r y 1 (b,i,Sum.inr t)).val = a i t y) (i : Fin (k+1)) (y : Y) :
    layerDiv (rowGraph A k) d.pos (fixed k b) (arrow k b) i (π y,r y) =
    layerDiv (A.pullback π eπ) d.pos f a i y := by
  have eq (g : Γ) : g • (π y,r y) = (π (g • y),r (g • y)) := Prod.ext
    (eπ _ _).symm (er _ _).symm
  have in_eq : (rowGraph (m := m) A k).incoming (π y,r y) =
      (A.pullback π eπ).incoming y := by
    unfold Graph.incoming
    refine filter_congr fun t _ => ?_
    unfold Graph.source
    rw [eq]
    rfl
  have fx (i j z) : fixed k b i j (π z,r z) = f i j z := hf _ _ _
  have ax (i t z) : arrow k b i t (π z,r z) = a i t z := ha _ _ _
  simp only [layerDiv,Graph.div,in_eq,Graph.source,eq,fx,ax]
  rfl

variable [ContinuousConstSMul Γ Y]

include eπ er in
/-- (11) for a row of the Case II board. -/
theorem read_row (leg : ∀ y, legal A d q (π y) k (r y)) :
    period Γ Y ∣ k+1 := by
  let z : C(Y,X × Row Γ m n k) := ⟨fun y => (π y,r y),π.continuous.prodMk r.continuous⟩
  let f (b : Bool) (i : Fin (k+1)) (j : Index m) := (fixed k b i j).comp z
  let a (b : Bool) (i : Fin (k+1)) (t : Fin n) := (arrow k b i t).comp z
  have h (b : Bool) (i : Fin (k+1)) (y : Y) :
      layerDiv (A.pullback π eπ) d.pos (f b) (a b) i y = target q b := by
    rw [← read_div A d π eπ r er b (f b) (a b) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    have e := leg y 1 b i
    rw [one_smul] at e
    exact e.1
  exact Int.natCast_dvd_natCast.mp ((period_dvd_iff Γ Y _).mpr
    (equation11_II (A.pullback π eπ) d.pos (f false) (f true) (a false) (a true)
      (q := q) (h false) (h true)))

variable [ContinuousConstSMul Γ X]

/-- The upper divisibility bound of §8 for any projection of the actual board. -/
theorem row_period (U : SubMulAction Γ (rules A d q).space)
    (I : Rows) (w : ℕ+) (hw : w ∈ I) :
    period Γ (model U I) ∣ w.val := by
  let π : C(model U I,X) := ⟨fun y => y.val.1.1,continuous_subtypeVal.fst.fst⟩
  let r : C(model U I,Row Γ m n (ix w)) :=
    ⟨fun y => y.val.2.2 ⟨w,hw⟩,(continuous_apply _).comp continuous_subtypeVal.snd.snd⟩
  have he : ix w + 1 = w.val := Nat.sub_add_cancel w.property
  refine he ▸ read_row A d q π (fun _ _ => rfl) r (fun _ _ => rfl) ?_
  intro y
  obtain ⟨x,rfl⟩ := onto U I y
  exact x.val.property _

end Paper6.Lift
