import PolycyclicQuotients.Pieces
import Mathlib.GroupTheory.Schreier

/-! # Factors with finite conjugacy classes

B. H. Neumann: in a group with finite conjugacy classes the commutator subgroup
is locally finite. A factor `M/N` with finite conjugacy classes therefore splits into
a locally finite factor with finite conjugacy classes and an abelian factor. -/

noncomputable section
namespace PolycyclicQuotients.Factors
open FiniteSeries
open scoped Pointwise Classical commutatorElement

/-- Schur's theorem for finitely many generators with finite conjugacy classes. -/
theorem finite_commutator {K : Type*} [Group K] (S : Finset K)
    (gen : Subgroup.closure (↑S : Set K) = ⊤)
    (fc : ∀ a ∈ S, {b | ∃ g : K, g*a*g⁻¹ = b}.Finite) : Finite (commutator K) := by
  have ix (a : K) (h : a ∈ S) : (Subgroup.centralizer {a}).FiniteIndex := by
    have := (fc a h).to_subtype
    let f (q : K ⧸ Subgroup.centralizer {a}) : {b | ∃ g : K, g*a*g⁻¹ = b} :=
      ⟨q.out*a*q.out⁻¹,q.out,rfl⟩
    have inj : Function.Injective f := by
      intro p q e
      have e' : p.out*a*p.out⁻¹ = q.out*a*q.out⁻¹ := congrArg Subtype.val e
      rw [← QuotientGroup.out_eq' p,← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h : p.out⁻¹*(q.out*a*q.out⁻¹)*q.out = p.out⁻¹*(p.out*a*p.out⁻¹)*q.out := by rw [e']
      change p.out⁻¹*q.out*a = a*(p.out⁻¹*q.out)
      simpa [mul_assoc] using h
    have := Finite.of_injective f inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have z : (Subgroup.center K).FiniteIndex := by
    rw [Subgroup.center_eq_iInf gen]
    exact Subgroup.finiteIndex_iInf' _ ix
  have : Finite (K ⧸ Subgroup.center K) := Subgroup.finite_quotient_of_finiteIndex
  have cs : Finite (commutatorSet K) := by
    let r (q : K ⧸ Subgroup.center K) : K := q.out
    have e (g : K) : ∃ c ∈ Subgroup.center K, g = r (g : K ⧸ Subgroup.center K) * c := by
      refine ⟨(r g)⁻¹*g,?_,by simp⟩
      apply QuotientGroup.eq.mp
      simp [r]
    apply (Set.finite_range fun p : (K ⧸ Subgroup.center K) × (K ⧸ Subgroup.center K) =>
      ⁅r p.1,r p.2⁆).subset
    rintro _ ⟨g,h,rfl⟩
    refine ⟨(g,h),?_⟩
    obtain ⟨c,hc,eg⟩ := e g
    obtain ⟨d,hd,eh⟩ := e h
    have cc (x) : c*x = x*c := (Subgroup.mem_center_iff.mp hc x).symm
    have dd (x) : d*x = x*d := (Subgroup.mem_center_iff.mp hd x).symm
    have c' (x) : c⁻¹*x = x*c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,cc,mul_assoc,mul_inv_cancel,mul_one]
    change ⁅r g,r h⁆ = ⁅g,h⁆
    conv_rhs => rw [eg,eh]
    simp only [commutatorElement_def,mul_inv_rev]
    calc
      _ = r g*(r h*(c*c⁻¹))*(r g)⁻¹*(d*d⁻¹)*(r h)⁻¹ := by group
      _ = r g*(r h*c)*(c⁻¹*(r g)⁻¹)*(d*d⁻¹)*(r h)⁻¹ := by group
      _ = r g*(c*r h)*((r g)⁻¹*c⁻¹)*(d*d⁻¹)*(r h)⁻¹ := by rw [cc,c']
      _ = r g*c*r h*((r g)⁻¹*c⁻¹*d)*(d⁻¹*(r h)⁻¹) := by group
      _ = r g*c*r h*(d*((r g)⁻¹*c⁻¹))*(d⁻¹*(r h)⁻¹) := by rw [dd]
      _ = r g*c*(r h*d)*((r g)⁻¹*c⁻¹)*(d⁻¹*(r h)⁻¹) := by group
      _ = r g*c*(r h*d)*(c⁻¹*(r g)⁻¹)*(d⁻¹*(r h)⁻¹) := by rw [c']
  infer_instance

variable {G : Type*} [Group G]

/-- Every element of `[H,H]` is already in `[K,K]` for a finitely generated `K ≤ H`. -/
theorem finite_support (H : Subgroup G) {g : G} (h : g ∈ ⁅H,H⁆) :
    ∃ F : Finset G, (∀ a ∈ F, a ∈ H) ∧
      g ∈ ⁅Subgroup.closure (↑F : Set G),Subgroup.closure (↑F : Set G)⁆ := by
  have up {F F' : Finset G} (s : F ⊆ F') :
      ⁅Subgroup.closure (↑F : Set G),Subgroup.closure (↑F : Set G)⁆ ≤
        ⁅Subgroup.closure (↑F' : Set G),Subgroup.closure (↑F' : Set G)⁆ :=
    Subgroup.commutator_mono (Subgroup.closure_mono (by exact_mod_cast s))
      (Subgroup.closure_mono (by exact_mod_cast s))
  rw [Subgroup.commutator_def] at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    refine ⟨{a,b},by simp [ha,hb],Subgroup.commutator_mem_commutator ?_ ?_⟩ <;>
      exact Subgroup.subset_closure (by simp)
  | one => exact ⟨∅,by simp,one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F,hF,h⟩ := hx
    obtain ⟨F',hF',h'⟩ := hy
    exact ⟨F ∪ F',fun a m => (Finset.mem_union.mp m).elim (hF a) (hF' a),
      mul_mem (up Finset.subset_union_left h) (up Finset.subset_union_right h')⟩
  | inv x _ hx =>
    obtain ⟨F,hF,h⟩ := hx
    exact ⟨F,hF,inv_mem h⟩

/-- **B. H. Neumann.** The commutator subgroup of a group with finite conjugacy
classes is locally finite. -/
theorem neumann (H : Subgroup G) (fc : ∀ a ∈ H, {b | ∃ g ∈ H, g*a*g⁻¹ = b}.Finite)
    (S : Set G) (fin : S.Finite) (sub : S ⊆ (↑⁅H,H⁆ : Set G)) :
    (↑(Subgroup.closure S) : Set G).Finite := by
  have ch (g : G) : ∃ F : Finset G, g ∈ S → (∀ a ∈ F, a ∈ H) ∧
      g ∈ ⁅Subgroup.closure (↑F : Set G),Subgroup.closure (↑F : Set G)⁆ := by
    by_cases h : g ∈ S
    · obtain ⟨F,hF⟩ := finite_support H (sub h)
      exact ⟨F,fun _ => hF⟩
    · exact ⟨∅,fun k => (h k).elim⟩
  choose F hF using ch
  let E := fin.toFinset.biUnion F
  have mE (a) (h : a ∈ E) : a ∈ H := by
    obtain ⟨g,hg,m⟩ := Finset.mem_biUnion.mp h
    exact (hF g (fin.mem_toFinset.mp hg)).1 a m
  let K := Subgroup.closure (↑E : Set G)
  have kH : K ≤ H := (Subgroup.closure_le _).mpr mE
  have inK (a) (h : a ∈ E) : a ∈ K := Subgroup.subset_closure h
  let T : Finset K := E.attach.image fun a => ⟨a.val,inK _ a.property⟩
  have gen : Subgroup.closure (↑T : Set K) = ⊤ := by
    have e : (Subtype.val '' (↑T : Set K)) = (↑E : Set G) := by
      ext a
      simp only [T,Set.mem_image,Finset.mem_coe,Finset.mem_image,Finset.mem_attach,true_and]
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩
        exact b.property
      · exact fun h => ⟨⟨a,inK a h⟩,⟨⟨a,h⟩,rfl⟩,rfl⟩
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure,← MonoidHom.range_eq_map,Subgroup.range_subtype]
    exact congrArg Subgroup.closure e
  have fin' : Finite (commutator K) := by
    apply finite_commutator T gen
    intro a _
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (fc a.val (kH a.property)).subset
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g.val,kH g.property,rfl⟩
  have big : (↑⁅K,K⁆ : Set G).Finite := by
    have e : (commutator K).map K.subtype = ⁅K,K⁆ := by
      rw [_root_.commutator_def,Subgroup.map_commutator,← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    rw [← e,Subgroup.coe_map]
    exact (Set.toFinite (↑(commutator K) : Set K)).image _
  apply big.subset
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have s : F g ⊆ E := Finset.subset_biUnion_of_mem F (fin.mem_toFinset.mpr hg)
  exact Subgroup.commutator_mono (Subgroup.closure_mono (by exact_mod_cast s))
    (Subgroup.closure_mono (by exact_mod_cast s)) (hF g hg).2

end PolycyclicQuotients.Factors
