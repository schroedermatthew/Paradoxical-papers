import Paper9.OrbitComponentDefs
import Paper9.OrbitComponentCycle

/-! §9.5. A transitive finite clopen decomposition identifies
the full orbit relation with a finite amplification of the return
action. Its realization follows by cycling the components. -/
open Set Topology Filter
namespace Paper9.OrbitG
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
    {J : Subgroup G} {V : Set X}

namespace Component
open Embed
variable (c : Component J V)

def patch (V : Set X) (g : G) := (fun x => g • x) '' V

include c in
lemma overlap {g h : G} {x y : X} (u : x ∈ V) (v : y ∈ V)
    (e : g • x = h • y) : patch V g ⊆ patch V h := by
  have m : h⁻¹ * g ∈ J := (c.ret _ _ u).mp (by rwa [mul_smul,e,inv_smul_smul])
  rintro _ ⟨z,w,rfl⟩
  exact ⟨_,(c.ret _ _ w).mpr m,by simp only [mul_smul,smul_inv_smul]⟩

variable [CompactSpace X] [ContinuousConstSMul G X]

include c in
lemma representatives (hm : MulAction.IsMinimal G X) :
    ∃ (n : ℕ) (f : Fin (n+1) → G),
      Function.Bijective (fun p : Fin (n+1) × V => f p.1 • p.2.val) := by
  have o (g : G) : IsOpen (patch V g) := (Homeomorph.smul g).isOpenMap V c.cl.isOpen
  have cover (x : X) : ∃ g : G, x ∈ patch V g := by
    obtain ⟨_,⟨g,rfl⟩,v⟩ := (hm.dense_orbit x).exists_mem_open c.cl.isOpen c.ne
    exact ⟨g⁻¹,_,v,inv_smul_smul _ _⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (patch V) o
    (fun x _ => mem_iUnion.mpr (cover x))
  let D := patch V '' (s : Set G)
  have finite : D.Finite := s.finite_toSet.image _
  have all (x : X) : ∃ i : D, x ∈ i.val := by
    obtain ⟨g,v,m⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨_,g,v,rfl⟩,m⟩
  obtain ⟨x,_⟩ := c.ne
  obtain ⟨i,_⟩ := all x
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    ((Set.ncard_pos finite).mpr ⟨_,i.property⟩).ne'
  let : Fintype D := finite.fintype
  let e : Fin (n+1) ≃ D := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn])
  choose f _ a using fun i => (e i).property
  refine ⟨n,f,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    change f i • x.val = f j • y.val at h
    have ij : i = j := by
      apply e.injective
      apply Subtype.ext
      rw [← a,← a]
      exact Set.Subset.antisymm (c.overlap x.property y.property h)
        (c.overlap y.property x.property h.symm)
    subst j
    exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h))
  intro y
  obtain ⟨i,r⟩ := all y
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← a] at r
  obtain ⟨z,hz,rfl⟩ := r
  exact ⟨(j,⟨z,hz⟩),rfl⟩

omit [CompactSpace X] [ContinuousConstSMul G X] in
lemma orbit (g h : G) (x y : V) :
    let := c.action
    Orbit G (g • x.val) (h • y.val) ↔ Orbit J x y := by
  let := c.action
  constructor
  · rintro ⟨u,a⟩
    have q : (h⁻¹*(u*g)) • x.val = y.val := by rw [mul_smul,mul_smul,a,inv_smul_smul]
    exact ⟨⟨_,(c.ret _ _ x.property).mp (q.symm ▸ y.property)⟩,Subtype.ext q⟩
  rintro ⟨j,rfl⟩
  refine ⟨h * (j.val * g⁻¹),?_⟩
  rw [mul_smul,mul_smul,inv_smul_smul]
  rfl

theorem lift (hm : MulAction.IsMinimal G X) :
    let := c.action
    SingleHomeomorphism (Orbit J (X := V)) → SingleHomeomorphism (Orbit G (X := X)) := by
  let := c.action
  let : CompactSpace V := isCompact_iff_compactSpace.mp c.cl.isClosed.isCompact
  intro _
  rintro ⟨h,a⟩
  obtain ⟨n,f,q⟩ := c.representatives hm
  let e := Equiv.ofBijective _ q
  have ce : Continuous e := rows_cont _
    (fun i => (continuous_const_smul (f i)).comp continuous_subtypeVal)
  let U := Continuous.homeoOfEquivCompactToT2 (f := e) ce
  have eq : Equivalence (Orbit G (X := X)) := by
    refine ⟨fun _ => ⟨1,one_smul _ _⟩,?_,?_⟩
    · rintro _ _ ⟨g,rfl⟩
      exact ⟨g⁻¹,inv_smul_smul _ _⟩
    rintro _ _ _ ⟨g,rfl⟩ ⟨k,rfl⟩
    exact ⟨k*g,mul_smul _ _ _⟩
  exact cycle_rows h U eq fun i j x y =>
    (c.orbit (f i) (f j) x y).trans (a x y)

end Component
end Paper9.OrbitG
