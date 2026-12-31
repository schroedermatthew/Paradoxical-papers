import Paper8.ExampleRestriction
import Paper8.RankExampleStatements
import Paper8.SolenoidCubes
import Paper8.SolenoidFirst
import Paper8.Folner

/-! §§4.3, 10.3, 10.4 and 11. Remarks on the examples. The numbered
results do not need them. -/

open SemidirectProduct
noncomputable section
namespace Paper8

section Moves
variable {G H X : Type} [Group G] [Group H] [TopologicalSpace X] [MulAction G X]

/-- §4.3, last paragraph. The moves of a smaller group are moves of the
larger one, so its comparison passes up. The index is arbitrary. -/
theorem Compares.of_hom [MulAction H X] (φ : H →* G) (same : ∀ h (x : X), φ h • x = h • x)
    {V : Set X} (h : Compares H V) : Compares G V := by
  obtain ⟨I,fi,U,g,o,c,t,d⟩ := h
  refine ⟨I,fi,U,fun i => φ (g i),o,c,fun i x hx => ?_,fun i j x y hx hy e => ?_⟩
  · rw [same]
    exact t i x hx
  · rw [same,same] at e
    exact d i j x y hx hy e

theorem Compares.of_subgroup (K : Subgroup G) {V : Set X} (h : Compares K V) : Compares G V :=
  h.of_hom K.subtype (fun _ _ => rfl)
end Moves

/-- §10.3. A solvable group is amenable in the sense of §9.1. Its action
on a point has the finite lists of §10.1, and the point carries an
invariant probability. Now use §1.1. -/
theorem leftFolner_of_solvable (G : Type) [Group G] [Group.IsSolvable G] : LeftFolner G := by
  let : MulAction G Unit :=
    { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let : ContinuousConstSMul G Unit := ⟨fun _ => continuous_const⟩
  have ha : TopologicallyAmenable G Unit :=
    (Sample.approx_unit.mp (Sample.Approx.solvable G)).amenable
  by_contra hn
  refine noInvariant_of_not_leftFolner ha hn
    ⟨MeasureTheory.Measure.dirac (),inferInstance,⟨fun g s _ => ?_⟩⟩
  rw [show (fun x : Unit => g • x) ⁻¹' s = s from rfl]

namespace Dyadic
open Plane

/-- §10.3. The first kernel is countable, solvable, torsion-free and amenable. -/
theorem first_kernel : let K := (rightHom : First →* Q).ker
    Countable K ∧ Group.IsSolvable K ∧ (∀ x ∈ K, IsOfFinOrder x → x = 1) ∧ LeftFolner K := by
  intro K
  let : Countable Q := distinct.countable
  let : Countable BS := countable_BS
  let : Group.IsSolvable K := first_certificate.sol
  exact ⟨inferInstance,inferInstance,first_certificate.tor,leftFolner_of_solvable K⟩

/-- §10.3. The second kernel has the same properties. -/
theorem second_kernel : let K := (rightHom : Second →* Q).ker
    Countable K ∧ Group.IsSolvable K ∧ (∀ x ∈ K, IsOfFinOrder x → x = 1) ∧ LeftFolner K := by
  intro K
  let : Countable Second := countable_second
  let : Group.IsSolvable K := second_certificate.sol
  exact ⟨inferInstance,inferInstance,second_certificate.tor,leftFolner_of_solvable K⟩

/-- The integer coordinate and the matrix. The matrices fix the former. -/
def coordinates : Second →* Z × Q :=
  MonoidHom.mk' (fun g => (g.left.right,g.right)) (fun _ _ => rfl)

/-- §10.3. The series 1 ≤ D² ≤ N is normal in the second group. -/
theorem second_series :
    ((inl : N →* Second).comp (inl : PlaneD →* N)).range.Normal ∧
    (inl : N →* Second).range.Normal ∧
    ((inl : N →* Second).comp (inl : PlaneD →* N)).range ≤ (inl : N →* Second).range := by
  refine ⟨?_,?_,?_⟩
  · have eq : ((inl : N →* Second).comp (inl : PlaneD →* N)).range = coordinates.ker := by
      ext g
      constructor
      · rintro ⟨x,rfl⟩
        rfl
      · intro h
        have h' : (g.left.right,g.right) = ((1:Z),(1:Q)) := h
        exact ⟨g.left.left,SemidirectProduct.ext
          (SemidirectProduct.ext rfl (congrArg Prod.fst h').symm) (congrArg Prod.snd h').symm⟩
    rw [eq]
    infer_instance
  · rw [range_inl_eq_ker_rightHom]
    infer_instance
  · rintro _ ⟨x,rfl⟩
    exact ⟨inl x,rfl⟩

end Dyadic

/-- §10.4. A topologically free action on a nonempty space is faithful. -/
theorem Plane.Properties.faithful {G Y : Type} [Group G] [TopologicalSpace Y]
    [MeasurableSpace Y] [MulAction G Y] [Nonempty Y] (h : Plane.Properties G Y) (g : G)
    (fix : ∀ y : Y, g • y = y) : g = 1 := by
  by_contra ne
  obtain ⟨y,_,bad⟩ := h.2.2.2.2.1 g ne Set.univ isOpen_univ Set.univ_nonempty
  exact bad (fix y)

section Fibers
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]

theorem Cubes.of_injective (h : Cubes Y) (e : Y → Z) (he : Continuous e)
    (hi : Function.Injective e) : Cubes Z := fun n => by
  obtain ⟨f,hf⟩ := h n
  exact ⟨e ∘ f,(he.comp hf.continuous).isClosedEmbedding (hi.comp hf.injective)⟩

/-- §§10.1 and 10.4. The cubes lie in one fiber over the boundary. -/
theorem Cubes.fiber [T2Space Y] (h : Cubes Y) (b : Z) : Cubes {p : Z × Y // p.1 = b} :=
  h.of_injective (fun y => ⟨(b,y),rfl⟩) ((continuous_const.prodMk continuous_id).subtype_mk _)
    (fun _ _ e => congrArg (fun p : {p : Z × Y // p.1 = b} => p.val.2) e)
end Fibers

namespace Solenoid
open Plane

theorem first_faithful (t : ℝ) (ht : Irrational t) :
    let _ := first t
    ∀ g : Dyadic.First, (∀ y : K₁, g • y = y) → g = 1 := by
  let _ := first t
  exact (first_properties t ht).faithful

theorem second_faithful {θ : ℕ → ℝ} (hθ : Independent θ) :
    let _ := second θ hθ
    ∀ g : Dyadic.Second, (∀ y : K₂, g • y = y) → g = 1 := by
  let _ := second θ hθ
  exact (second_properties hθ).faithful

theorem first_fiber (b : Ends.Space) : Cubes {p : K₁ // p.1 = b} := by
  let : Infinite Q := Infinite.of_injective _ shear_injective
  exact (Cubes.of_arc (I := Q) (X := Q → S) id continuous_id Function.injective_id
    (fun r => curve r.val) (curve_continuous.comp continuous_subtypeVal)
    (curve_injective.comp Subtype.val_injective)).fiber b

theorem second_fiber (b : Ends.Space) : Cubes {p : K₂ // p.1 = b} :=
  (Cubes.of_arc (I := ℕ) (X := Pair) (fun y => (y,(0:Column)))
    (continuous_id.prodMk continuous_const) (fun _ _ h => congrArg Prod.fst h)
    (fun r => curve r.val) (curve_continuous.comp continuous_subtypeVal)
    (curve_injective.comp Subtype.val_injective)).fiber b

end Solenoid

section Regroup
variable {L V Q : Type} [Group L] [Group V] [Group Q] (α : Q →* MulAut V)
  (φ : SemidirectProduct V Q α →* MulAut L)

private theorem exchange (q : Q) (v : V) (l : L) :
    φ (inr q) (φ (inl v) l) = φ (inl (α q v)) (φ (inr q) l) := by
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,inl_aut,map_inv,
    inv_mul_cancel_right]

/-- The action of the last factor on the product of the first two. -/
def outer : Q →* MulAut (SemidirectProduct L V (φ.comp inl)) :=
  MonoidHom.mk' (fun q =>
    { toFun := fun x => ⟨φ (inr q) x.left,α q x.right⟩
      invFun := fun x => ⟨φ (inr q⁻¹) x.left,α q⁻¹ x.right⟩
      left_inv := fun x => by
        refine SemidirectProduct.ext ?_ ?_
        · change φ (inr q⁻¹) (φ (inr q) x.left) = x.left
          rw [map_inv,map_inv,MulAut.inv_apply_self]
        · change α q⁻¹ (α q x.right) = x.right
          rw [map_inv,MulAut.inv_apply_self]
      right_inv := fun x => by
        refine SemidirectProduct.ext ?_ ?_
        · change φ (inr q) (φ (inr q⁻¹) x.left) = x.left
          rw [map_inv,map_inv,MulAut.apply_inv_self]
        · change α q (α q⁻¹ x.right) = x.right
          rw [map_inv,MulAut.apply_inv_self]
      map_mul' := fun x y => by
        refine SemidirectProduct.ext ?_ (map_mul (α q) _ _)
        change φ (inr q) (x.left * φ (inl x.right) y.left) =
          φ (inr q) x.left * φ (inl (α q x.right)) (φ (inr q) y.left)
        rw [map_mul,exchange] })
    (fun q r => MulEquiv.ext fun x => SemidirectProduct.ext
      (show φ (inr (q*r)) x.left = φ (inr q) (φ (inr r) x.left) by
        rw [map_mul,map_mul,MulAut.mul_apply])
      (show α (q*r) x.right = α q (α r x.right) by rw [map_mul,MulAut.mul_apply]))

/-- §11. The two ways to group three factors give the same product. -/
def regroup : SemidirectProduct (SemidirectProduct L V (φ.comp inl)) Q (outer α φ) ≃*
    SemidirectProduct L (SemidirectProduct V Q α) φ where
  toFun x := ⟨x.left.left,⟨x.left.right,x.right⟩⟩
  invFun y := ⟨⟨y.left,y.right.left⟩,y.right.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change x.left.left * φ (inl x.left.right) (φ (inr x.right) y.left.left) =
      x.left.left * φ ⟨x.left.right,x.right⟩ y.left.left
    rw [← MulAut.mul_apply,← map_mul,← mk_eq_inl_mul_inr]
end Regroup

namespace Plane
open Rotate

/-- §11. The group in the text is (L ⋊ ℤ²) ⋊ F₂. The files use L ⋊ (ℤ² ⋊ F₂). -/
def lattice_regroup : SemidirectProduct (SemidirectProduct (lamps Z V) (Multiplicative V)
    ((lampShift Z Aff V).comp inl)) Q (outer linear (lampShift Z Aff V)) ≃* Γ₀ :=
  regroup linear (lampShift Z Aff V)

/-- The printed product in the second grouping, with lamps written multiplicatively. -/
theorem product (f f' : lamps Z V) (u u' : Multiplicative V) (A A' : Q) :
    (⟨f,⟨u,A⟩⟩ : Γ₀) * ⟨f',⟨u',A'⟩⟩ = ⟨f * lampShift Z Aff V ⟨u,A⟩ f',⟨u * linear A u',A*A'⟩⟩ :=
  rfl

/-- The same product in the first grouping. -/
theorem first_product (f f' : lamps Z V) (u u' : Multiplicative V) (A A' : Q) :
    lattice_regroup (⟨⟨f,u⟩,A⟩ * ⟨⟨f',u'⟩,A'⟩) =
      ⟨f * lampShift Z Aff V ⟨u,A⟩ f',⟨u * linear A u',A*A'⟩⟩ := by
  rw [map_mul]
  rfl

/-- §11. Comparison for the larger group also follows from that for the
smaller one, by the last paragraph of §4.3. -/
theorem comparison_by_inclusion (t : ℝ) (ht : Irrational t) :
    let _ := fullAction Ends.Space (t : Rotate.Circle)
    ∀ O : Set (K V), IsOpen O → O.Nonempty → Compares Γ₀ O := by
  intro full O ho hn
  have h : @Compares H (K V) _ _ (smallAction Ends.Space (t : Rotate.Circle)) O :=
    (small_properties V linear_faith t ht).2.2.2.2.2 O ho hn
  exact @Compares.of_hom Γ₀ H (K V) _ _ _ full (smallAction Ends.Space (t : Rotate.Circle))
    inclusion (fun h x => restricted_action _ h x) O h

end Plane
end Paper8
