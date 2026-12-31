import Paper5.Ends

/-!
# First-layer normalization for orbit chains

A chain has finite support in the orbit coordinates. Each orbit contributes
a single continuous coefficient after translating to its representative.
The endpoint calculation uses the boundary formula only on present edges.
-/

noncomputable section
namespace Paper5.Forest
open Classical

variable {Γ L E S : Type*} [Group Γ] [TopologicalSpace S] [MulAction Γ S]
  [ContinuousConstSMul Γ S]

abbrev Chain (Γ L S : Type*) [TopologicalSpace S] := (Γ × L) →₀ C(S, ℤ)

private def coords (c : Chain Γ L S) := c.support.image Prod.fst

omit [Group Γ] [MulAction Γ S] [ContinuousConstSMul Γ S] in
private theorem coords_mem (c : Chain Γ L S) (g : Γ) (l : L) (h : c (g,l) ≠ 0) :
    g ∈ coords c :=
  Finset.mem_image.mpr ⟨(g,l), Finsupp.mem_support_iff.mpr h, rfl⟩

private theorem normal_support (c : Chain Γ L S) (l : L) :
    Function.support (fun g : Γ => pull g (c (g,l))) ⊆ ↑(coords c) := by
  intro g hg
  apply coords_mem c g l
  intro h
  apply hg
  ext s
  simp [h]

def normal (c : Chain Γ L S) (l : L) : C(S, ℤ) := ∑ᶠ g, pull g (c (g,l))

theorem normal_add (c d : Chain Γ L S) : normal (c + d) = normal c + normal d := by
  funext l
  refine Eq.trans (finsum_congr ?_) (finsum_add_distrib
    ((coords c).finite_toSet.subset (normal_support c l))
    ((coords d).finite_toSet.subset (normal_support d l)))
  intro g
  ext s
  simp

def normalize : Chain Γ L S →+ (L → C(S, ℤ)) where
  toFun := normal
  map_zero' := by
    funext l
    have h (g : Γ) : pull g (0 : C(S, ℤ)) = 0 := by ext; rfl
    simp [normal,h]
  map_add' := normal_add

/-- Pullback convention for the action on chains. -/
def translate (h : Γ) (c : Chain Γ L S) : Chain Γ L S :=
  let e := (Equiv.mulLeft h).prodCongr (Equiv.refl L)
  Finsupp.mapRange (pull h) (by ext; rfl) (Finsupp.comapDomain e c e.injective.injOn)

theorem translate_apply (h : Γ) (c : Chain Γ L S) (g : Γ) (l : L) (s : S) :
    translate h c (g,l) s = c (h*g,l) (h • s) := by
  simp [translate]

theorem normal_translate (h : Γ) (c : Chain Γ L S) : normal (translate h c) = normal c := by
  funext l
  refine Eq.trans (finsum_congr ?_) (finsum_comp_equiv (Equiv.mulLeft h)
    (f := fun g => pull g (c (g,l))))
  intro g
  ext s
  simp [translate_apply,mul_smul]

theorem normal_sub_translate (h : Γ) (c : Chain Γ L S) :
    normal (c - translate h c) = 0 := by
  change normalize (c - translate h c) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (normal_translate h c).symm

def chainDifferences (Γ L S : Type*) [Group Γ] [TopologicalSpace S]
    [MulAction Γ S] [ContinuousConstSMul Γ S] : AddSubgroup (Chain Γ L S) :=
  AddSubgroup.closure {d | ∃ (h : Γ) (c : Chain Γ L S), d = c - translate h c}

theorem normal_zero {d : Chain Γ L S} (hd : d ∈ chainDifferences Γ L S) : normal d = 0 := by
  have hk : chainDifferences Γ L S ≤ (normalize (Γ := Γ) (L := L) (S := S)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro d ⟨h,c,rfl⟩
    exact normal_sub_translate h c
  exact hk hd

theorem normal_apply (c : Chain Γ L S) (l : L) (s : S) :
    normal c l s = ∑ᶠ g : Γ, c (g,l) (g • s) := by
  rw [normal, finsum_eq_sum_of_support_subset _ (normal_support c l),
    finsum_eq_sum_of_support_subset _ (s := coords c)]
  · simp
  · intro g hg
    apply coords_mem c g l
    intro he
    apply hg
    simp [he]

/-- The coefficient at an arbitrary vertex, written in representative coordinates. -/
def atVertex (c : Chain Γ L S) (s : S) (v : Γ × L) : ℤ :=
  normal c v.2 (v.1⁻¹ • s)

theorem atVertex_apply (c : Chain Γ L S) (s : S) (v : Γ × L) :
    atVertex c s v = ∑ᶠ g : Γ, c (g*v.1,v.2) (g • s) := by
  rw [atVertex, normal_apply, ← finsum_comp_equiv (Equiv.mulRight v.1)]
  apply finsum_congr
  intro g
  simp [mul_smul]

omit [ContinuousConstSMul Γ S] in
private theorem vertex_support (c : Chain Γ L S) (s : S) (v : Γ × L) :
    Function.HasFiniteSupport (fun g : Γ => c (g*v.1,v.2) (g • s)) := by
  apply ((coords c).finite_toSet.preimage (Equiv.mulRight v.1).injective.injOn).subset
  intro g hg
  apply coords_mem c (g*v.1) v.2
  intro e
  apply hg
  simp [e]

/-- Only the value on the given edge and its translates is needed. -/
theorem endpoints {c : Chain Γ L S} {d : Chain Γ E S} (hd : normal d = 0)
    (s : S) (v w : Γ × L) (e : Γ × E)
    (he : ∀ g : Γ, d (g*e.1,e.2) (g • s) =
      c (g*v.1,v.2) (g • s) - c (g*w.1,w.2) (g • s)) :
    atVertex c s v = atVertex c s w := by
  apply sub_eq_zero.mp
  rw [atVertex_apply, atVertex_apply, ← finsum_sub_distrib (vertex_support c s v)
    (vertex_support c s w), ← finsum_congr he, ← atVertex_apply]
  simp [atVertex,hd]

theorem weighted [Fintype L] (c : Chain Γ L S) (r : Γ × L → C(S, ℤ))
    (hr : ∀ (g h : Γ) (l : L) (s : S), r (g*h,l) (g • s) = r (h,l) s) :
    (∑ᶠ v, c v * r v) - ∑ l, normal c l * r (1,l) ∈ differences Γ S := by
  rw [finsum_eq_sum_of_support_subset _ (s := coords c ×ˢ Finset.univ), Finset.sum_product_right,
    ← Finset.sum_sub_distrib]
  · apply AddSubgroup.sum_mem
    intro l _
    rw [normal, finsum_eq_sum_of_support_subset _ (normal_support c l), Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro g _
    have he : pull g (c (g,l)) * r (1,l) = pull g (c (g,l) * r (g,l)) := by
      ext s
      have h := hr g 1 l s
      rw [mul_one] at h
      simp [h]
    rw [he]
    exact sub_pull_mem _ _
  · rintro ⟨g,l⟩ hv
    refine Finset.mem_product.mpr ⟨coords_mem c g l ?_, Finset.mem_univ _⟩
    intro he
    apply hv
    simp [he]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Γ X] [MulAction Γ Y] [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y]

/-- An edge orbit is specified by its source and target layers, its
displacement, and the set where the representative is present. -/
structure OrbitEdges (Γ L E X : Type*) where
  src : E → L
  tgt : E → L
  δ : E → Γ
  present : E → Set X

namespace OrbitEdges

variable (A : OrbitEdges Γ L E X)

def edge (x : X) (v w : Γ × L) : Prop :=
  ∃ (h : Γ) (i : E), h⁻¹ • x ∈ A.present i ∧ v = (h,A.src i) ∧ w = (h*A.δ i,A.tgt i)

def Boundary (c : Chain Γ L (X × Y)) (d : Chain Γ E (X × Y)) : Prop :=
  ∀ h i x y, d (h,i) (x,y) = if h⁻¹ • x ∈ A.present i then
    c (h,A.src i) (x,y) - c (h*A.δ i,A.tgt i) (x,y) else 0

theorem component {c : Chain Γ L (X × Y)} {d : Chain Γ E (X × Y)}
    (hb : A.Boundary c d) (hd : normal d = 0) {x : X} {v w : Γ × L}
    (hp : Relation.EqvGen (A.edge x) v w) (y : Y) :
    atVertex c (x,y) v = atVertex c (x,y) w := by
  induction hp with
  | rel v w he =>
    obtain ⟨h,i,hi,rfl,rfl⟩ := he
    apply endpoints hd (x,y) _ _ (h,i)
    intro g
    change d (g*h,i) (g • x,g • y) = _
    rw [hb]
    simp [mul_smul,hi,mul_assoc]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For constant outdegree, normalize the vertex coefficients and transfer
the weighted relation using the boundary and edge relations. -/
theorem descended [Fintype L] {k m : ℤ}
    (hi : ∀ x l, {v | Relation.EqvGen (A.edge x) (1,l) v}.Infinite)
    (c : Chain Γ L (X × Y)) (d : Chain Γ E (X × Y))
    (hb : A.Boundary c d) (hd : d ∈ chainDifferences Γ E (X × Y))
    (hm : m • (1 : C(X × Y, ℤ)) - (∑ᶠ v, c v * (k • (1 : C(X × Y, ℤ)))) ∈
      differences Γ (X × Y)) : Descended Γ X Y L k m := by
  refine ⟨normal c, fun x l => ⟨_, hi x l, fun v hv y => ?_⟩, ?_⟩
  · have he := A.component hb (normal_zero hd) (x := x) (v := (1,l)) (w := v) hv y
    simpa [atVertex] using he
  · have h := weighted c (fun _ => k • (1 : C(X × Y, ℤ))) (by intros; simp)
    have h' := (differences Γ (X × Y)).add_mem hm h
    rw [sub_add_sub_cancel] at h'
    simpa [Finset.smul_sum,mul_comm] using h'

end OrbitEdges
end Paper5.Forest

