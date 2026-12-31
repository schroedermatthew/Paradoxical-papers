import Paper9.OrbitGDietzmann

/-! Lemma 33(a,b). A torsion element with finite conjugacy class
belongs to a finite normal subgroup, by Dietzmann's lemma.
Finite generation of every subgroup then finishes (a). -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.OrbitG

variable {G : Type} [Group G]

def conjSet (x : G) := range (fun g : G => g*x*g⁻¹)

lemma self_mem (x : G) : x ∈ conjSet x := ⟨1,by simp⟩

lemma stable (x g : G) : ∀ a ∈ conjSet x, g*a*g⁻¹ ∈ conjSet x := by
  rintro _ ⟨h,rfl⟩
  exact ⟨g*h,by group⟩

lemma tor_conj {x : G} (h : IsOfFinOrder x) : ∀ a ∈ conjSet x, IsOfFinOrder a := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  change ((MulAut.conj g) x) ^ n = 1
  rw [← map_pow,e,map_one]

lemma tor_sub {x : G} {K : Subgroup G} (f : (K : Set G).Finite) (h : x ∈ K) :
    IsOfFinOrder x := by
  have : Finite K := f.to_subtype
  obtain ⟨n,pos,e⟩ := (isOfFinOrder_of_finite (⟨x,h⟩ : K)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg K.subtype e⟩

lemma conj_of_conj (x g : G) : conjSet (g*x*g⁻¹) ⊆ conjSet x := by
  rintro _ ⟨h,rfl⟩
  exact stable x h _ ⟨g,rfl⟩

def radical (G : Type) [Group G] : Subgroup G where
  carrier := {x | IsOfFinOrder x ∧ (conjSet x).Finite}
  one_mem' := ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by simp⟩,(finite_singleton 1).subset (by
    rintro _ ⟨g,rfl⟩
    simp)⟩
  inv_mem' := by
    rintro x ⟨t,f⟩
    refine ⟨t.inv,(f.image (·⁻¹)).subset ?_⟩
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,by simp [mul_assoc]⟩
  mul_mem' := by
    rintro x y ⟨tx,fx⟩ ⟨ty,fy⟩
    have f := dietzmann (fx.union fy)
      (fun a h => h.elim (tor_conj tx a) (tor_conj ty a))
      (fun g a h => h.imp (stable x g a) (stable y g a))
    refine ⟨tor_sub f (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (self_mem x)))
      (Subgroup.subset_closure (Or.inr (self_mem y)))),
      (fx.image2 (· * ·) fy).subset ?_⟩
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨g,rfl⟩,by group⟩

theorem mem_radical (x : G) :
    x ∈ radical G ↔ IsOfFinOrder x ∧ (conjSet x).Finite := Iff.rfl

instance : (radical G).Normal where
  conj_mem := by
    rintro x ⟨t,f⟩ g
    exact ⟨tor_conj t _ ⟨g,rfl⟩,f.subset (conj_of_conj x g)⟩

theorem radical_finite (p : VirtuallyPolycyclic G) : Finite (radical G) := by
  let := p.all_fg (radical G)
  obtain ⟨J,e⟩ := Subgroup.exists_of_isMulFG (radical G)
  have hj (x : G) (h : x ∈ (J : Set G)) : x ∈ radical G :=
    e ▸ Subgroup.subset_closure h
  have f := J.finite_toSet.biUnion (t := conjSet)
    (fun x h => ((mem_radical x).mp (hj x h)).2)
  have K := dietzmann f (by
    intro a ha
    obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp ha
    exact tor_conj ((mem_radical x).mp (hj x hx)).1 a m) (by
    intro g a ha
    obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨x,hx,stable x g a m⟩)
  have le : radical G ≤ Subgroup.closure (⋃ i ∈ (J : Set G), conjSet i) := by
    rw [← e]
    exact Subgroup.closure_mono (fun x h => mem_iUnion₂.mpr ⟨x,h,self_mem x⟩)
  exact (K.subset le).to_subtype

theorem le_radical (N : Subgroup G) [N.Normal] [Finite N] : N ≤ radical G := by
  intro x h
  have f := Set.toFinite (N : Set G)
  refine ⟨tor_sub f h,f.subset ?_⟩
  rintro _ ⟨g,rfl⟩
  exact Subgroup.Normal.conj_mem _ h _

theorem enlarge_conj (x : G) (H : Subgroup G) [H.FiniteIndex]
    (f : (range fun h : H => (h : G) * x * h.val⁻¹).Finite) : (conjSet x).Finite := by
  obtain ⟨R,_,r⟩ := Embed.representatives H
  apply (R.finite_toSet.image2 (fun g y => g⁻¹*y*g) f).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨s,hs,h,e⟩ := r g⁻¹
  refine ⟨s,hs,_,⟨h⁻¹,rfl⟩,?_⟩
  have eq : g = s⁻¹*h.val⁻¹ := by rw [← mul_inv_rev,← e,inv_inv]
  rw [eq]
  change s⁻¹ * (h.val⁻¹*x*(h.val⁻¹)⁻¹)*s = _
  group

theorem lemma33b {x : G} (t : IsOfFinOrder x) (H : Subgroup G) [H.FiniteIndex]
    (c : ∀ g ∈ H, g*x=x*g) : x ∈ radical G := by
  refine ⟨t,enlarge_conj x H ((finite_singleton x).subset ?_)⟩
  rintro _ ⟨g,rfl⟩
  simp [c _ g.property]

end Paper9.OrbitG
