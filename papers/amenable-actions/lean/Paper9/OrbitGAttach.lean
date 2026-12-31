import Paper9.OrbitGReserve

/-! Attach all bad points to reserved target levels by a locally
group-valued injection, extending it by the identity elsewhere. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
open Absorb Tower Embed
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
  [TotallyDisconnectedSpace X] [Nonempty X] {R : X → X → Prop} {A B C : Set X}

variable [MulAction G X] [ContinuousConstSMul G X] {f : X → X} {I : Finset G} {n : ℕ}

structure Packing (G : Type) [Group G] [MulAction G X] (A B : Set X) (f : X → X) : Prop where
  moves : ∀ x, ∃ g : G, ∀ᶠ z in 𝓝 x, f z = g • z
  into : MapsTo f A B
  inj : InjOn f A
  out : ∀ x ∉ A, f x = x

omit [Nonempty X] in
theorem attach (h : GTower G R) (p : Packing G A B f) :
    GTower G (pull f R) := by
  have c : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨g,e⟩ := p.moves x
    exact (continuous_const_smul g).continuousAt.congr_of_eventuallyEq e
  have eq : Equivalence (pull f R) := ⟨fun _ => h.tower.equiv.refl _,
    fun r => h.tower.equiv.symm r,fun r k => h.tower.equiv.trans r k⟩
  have mv (x y) (r : pull f R x y) : ∃ g : G, g • x = y ∧
      ∀ᶠ z in 𝓝 x, pull f R z (g • z) := by
    obtain ⟨j,u⟩ := p.moves x
    obtain ⟨k,v⟩ := p.moves y
    obtain ⟨d,e,ev⟩ := h.local_move r
    let g := k⁻¹ * d * j
    have eg : g • x = y := by
      rw [show g = _ from rfl,mul_smul,mul_smul,← u.self_of_nhds,e,v.self_of_nhds,
        inv_smul_smul]
    have ev' : ∀ᶠ z in 𝓝 (g • x), f z = k • z := by rwa [eg]
    refine ⟨g,eg,?_⟩
    filter_upwards [u,c.continuousAt.eventually ev,(continuous_const_smul g).continuousAt.eventually ev']
      with z hz h1 h2
    unfold pull
    rw [h2,show g = k⁻¹ * d * j from rfl,mul_smul,mul_smul,smul_inv_smul,← hz]
    exact h1
  refine ⟨⟨eq,h.tower.closed.preimage ((c.comp continuous_fst).prodMk
    (c.comp continuous_snd)),?_,?_⟩,fun _ _ => mv _ _⟩
  · intro x y r
    obtain ⟨g,rfl,ev⟩ := mv _ _ r
    exact local_move eq (Homeomorph.smul g) ev
  · intro x
    obtain ⟨V,o,hv,s⟩ := h.tower.separated (f x)
    obtain ⟨g,m⟩ := p.moves x
    obtain ⟨W,sub,ow,xw⟩ := mem_nhds_iff.mp m
    refine ⟨_,ow.inter (o.preimage c),⟨xw,hv⟩,?_⟩
    intro y hy z hz r
    have e := s _ hy.2 _ hz.2 r
    rw [sub hy.1,sub hz.1] at e
    exact MulAction.injective g e

omit [Nonempty X] in
theorem attach_uniform (h : GTower G R) (p : Packing G A B f) (L : Pool R C A B n)
    (clear : ∀ x ∉ C, Clear R I (2*n) x) : Uniform (pull f R) I n := by
  intro x g hg
  let S := fiber R (f x)
  let V := fiber (pull f R) x
  have fix {z} (hz : z ∈ S) : f z = z := by
    apply p.out
    intro za
    have a := (L.sat (show R (f x) z from hz)).mpr za
    by_cases hx : x ∈ A
    · exact disjoint_left.mp L.dis a (p.into hx)
    · exact hx (by rwa [p.out _ hx] at a)
  have good : f x ∉ A := by
    intro hx
    by_cases e : x ∈ A
    · exact disjoint_left.mp L.dis hx (p.into e)
    · exact e (by rwa [p.out _ e] at hx)
  have sub : S ⊆ V := by
    intro z hz
    change R (f x) (f z); rwa [fix hz]
  have fs : S.Finite := fin h.tower _
  have fv : V.Finite := fin (attach h p).tower _
  have size : (V ∩ A).ncard ≤ (S ∩ B).ncard := by
    have m : f '' (V ∩ A) ⊆ S ∩ B := by
      rintro _ ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨hz,p.into ha⟩
    rw [← (p.inj.mono (inter_subset_right (s := V))).ncard_image]
    exact ncard_le_ncard m (fs.inter_of_left _)
  have miss : bad V g ⊆ V ∩ A ∪ S ∩ C := by
    rintro z ⟨hz,no⟩
    by_cases ha : z ∈ A
    · exact .inl ⟨hz,ha⟩
    have sz : z ∈ S := by
      change R (f x) (f z) at hz; rwa [p.out _ ha] at hz
    exact .inr ⟨sz,by by_contra hn; exact no (sub
      (h.tower.equiv.trans sz ((clear z hn).1 g hg)))⟩
  have lm := (ncard_le_ncard miss ((fv.inter_of_left _).union (fs.inter_of_left _))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_right size _))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← Nat.mul_assoc]
  calc
    _ ≤ (2*n)*((S ∩ B).ncard + (S ∩ C).ncard) := Nat.mul_le_mul_left _ lm
    _ = (2*n)*(S ∩ B).ncard + (2*n)*(S ∩ C).ncard := Nat.mul_add _ _ _
    _ ≤ S.ncard + S.ncard := Nat.add_le_add (L.quota _) (L.good _ good)
    _ ≤ 2 * V.ncard := by
      rw [two_mul]
      exact Nat.add_le_add (ncard_le_ncard sub fv) (ncard_le_ncard sub fv)

end Paper9.OrbitG
