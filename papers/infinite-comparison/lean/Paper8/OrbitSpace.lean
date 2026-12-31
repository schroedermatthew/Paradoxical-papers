import Paper8.LayerFinite

/-! §7.2. Realize the compact factor with constant finite fibers on
the orbit quotient, with its natural continuous action of Q. -/

open Topology
noncomputable section
namespace Paper8.Orbit
variable {G Q X : Type} [Group G] [Group Q] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X]

abbrev Space (π : G →* Q) (X : Type) [MulAction G X] := Quotient (MulAction.orbitRel π.ker X)

def proj (π : G →* Q) : X → Space π X := Quotient.mk _

theorem open_proj (π : G →* Q) : IsOpenQuotientMap (proj π : X → Space π X) := by
  let : ContinuousConstSMul π.ker X := ⟨fun g => continuous_const_smul g.val⟩
  exact MulAction.isOpenQuotientMap_quotientMk

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
theorem fiber (π : G →* Q) (x y : X) : proj π x = proj π y ↔ x ∈ MulAction.orbit π.ker y :=
  ⟨fun h => MulAction.orbitRel_apply.mp (Quotient.exact h),
   fun h => Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
theorem eq (π : G →* Q) (g h : G) (x y : X) (e : π g = π h) (f : proj π x = proj π y) :
    proj π (g • x) = proj π (h • y) := by
  obtain ⟨m,rfl⟩ := MulAction.mem_orbit_iff.mp ((fiber π x y).mp f)
  apply (fiber π _ _).mpr
  apply MulAction.mem_orbit_iff.mpr
  have a : g * m.val * h⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,e,
      MonoidHom.mem_ker.mp m.property,mul_one,mul_inv_cancel]
  refine ⟨⟨_,a⟩,?_⟩
  change (g * m.val * h⁻¹) • h • y = g • m.val • y
  rw [mul_smul,inv_smul_smul,mul_smul]

theorem action (π : G →* Q) (hs : Function.Surjective π) (X : Type)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    ∃ _ : MulAction Q (Space π X), ContinuousConstSMul Q (Space π X) ∧
      ∀ (g : G) (x : X), proj π (g • x) = π g • proj π x := by
  have surj := hs
  choose r hr using surj
  have op := open_proj (X := X) π
  choose s hs' using op.surjective
  let t (q : Q) (y : Space π X) := proj π (r q • s y)
  have he (g : G) (x : X) : t (π g) (proj π x) = proj π (g • x) :=
    eq π _ _ _ _ (hr _) (hs' _)
  let act : MulAction Q (Space π X) :=
    { smul := t
      one_smul := by
        intro y
        obtain ⟨x,rfl⟩ := op.surjective y
        change t 1 _ = _
        rw [← π.map_one,he,one_smul]
      mul_smul := by
        intro a b y
        obtain ⟨g,rfl⟩ := hs a
        obtain ⟨h,rfl⟩ := hs b
        obtain ⟨x,rfl⟩ := op.surjective y
        change t (π g * π h) _ = t (π g) (t (π h) _)
        rw [← π.map_mul,he (g*h) x,he h x,he g (h • x),mul_smul] }
  refine ⟨act,⟨?_⟩,fun g x => (he g x).symm⟩
  intro a
  obtain ⟨g,rfl⟩ := hs a
  apply op.isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : X => t (π g) (proj π x))
  simp_rw [he]
  exact op.continuous.comp (continuous_const_smul g)

theorem fibers (π : G →* Q) {b : ℕ} (hb : Layer.OrbitSize π.ker X b) :
    ∃ F : Space π X → Finset X, (∀ y x, x ∈ F y ↔ proj π x = y) ∧ ∀ y, (F y).card = b := by
  choose s hs using (open_proj (X := X) π).surjective
  choose R hr hc using hb
  refine ⟨fun y => R (s y),?_,fun y => hc _⟩
  intro y x
  change x ∈ (↑(R (s y)) : Set X) ↔ _
  rw [hr,← fiber,hs]

end Paper8.Orbit
