import Paper9.MeanCyclic

/-! Put a translated copy of a subgroup Følner set over every
chosen coset. Only finitely many corrections are needed. -/
open Finset
open scoped Pointwise Classical
noncomputable section
namespace Paper9.Amenable
variable {G : Type} [Group G]

variable (H : Subgroup G)

def rep (p : (G ⧸ H) × H) := p.1.out * p.2.val

lemma rep_inj : Function.Injective (rep H) := by
  have f (p : (G ⧸ H) × H) : (QuotientGroup.mk (rep H p) : G ⧸ H) = p.1 :=
    (QuotientGroup.mk_mul_of_mem _ p.2.property).trans (QuotientGroup.out_eq' _)
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  have h : x = y := by rw [← show _ = x from f (x,a),e,f]
  subst y
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))

def toCoset (t : G) (q : G ⧸ H) : G ⧸ H := QuotientGroup.mk (t*q.out)

def adjust (p : G × (G ⧸ H)) : H :=
  ⟨(toCoset H p.1 p.2).out⁻¹ * (p.1 * p.2.out),
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (toCoset H p.1 p.2))⟩

def OnCosets := ∀ T : Finset G, 1 ∈ T → ∀ ε : ℝ, 0 < ε →
  ∃ A B : Finset (G ⧸ H), A.Nonempty ∧ (B.card : ℝ) < (1+ε)*A.card ∧
    ∀ t ∈ T, ∀ q ∈ A, toCoset H t q ∈ B

theorem lift (h : Amenable H) (q : OnCosets H) : Amenable G := by
  intro T one ε pos
  let : DecidableEq ↥H := Classical.decEq _
  obtain ⟨A,B,a,b,s⟩ := q T one ε pos
  have bn : B.Nonempty := ⟨_,s _ one _ a.choose_spec⟩
  have bp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr bn)
  let D := insert (1 : H) ((T ×ˢ A).image (adjust H))
  let δ := ((1+ε)*A.card - B.card) / B.card
  obtain ⟨F,f,u⟩ := h D (mem_insert_self _ _) δ (div_pos (sub_pos.mpr b) bp)
  refine ⟨(A ×ˢ F).image (rep H),(a.product f).image _,?_⟩
  have sub : T * (A ×ˢ F).image (rep H) ⊆ (B ×ˢ (D*F)).image (rep H) := by
    intro x hx
    obtain ⟨t,m,y,n,rfl⟩ := mem_mul.mp hx
    obtain ⟨⟨r,k⟩,j,rfl⟩ := mem_image.mp n
    obtain ⟨hr,hk⟩ := mem_product.mp j
    have d : adjust H (t,r) ∈ D :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨m,hr⟩))
    refine mem_image.mpr ⟨(toCoset H t r,adjust H (t,r)*k),
      mem_product.mpr ⟨s _ m _ hr,mem_mul.mpr ⟨_,d,_,hk,rfl⟩⟩,?_⟩
    simp [rep,adjust,← mul_assoc]
  apply lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub))
  rw [Finset.card_image_of_injective _ (rep_inj H),Finset.card_image_of_injective _ (rep_inj H),
    card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  refine (mul_lt_mul_of_pos_left u bp).trans_eq ?_
  rw [← mul_assoc,← mul_assoc]
  have eq : (B.card : ℝ) * (1+δ) = (1+ε)*A.card := by
    rw [mul_add,mul_one,show δ = _ from rfl,mul_div_cancel₀ _ bp.ne']
    ring
  rw [eq]

theorem index [H.FiniteIndex] (h : Amenable H) : Amenable G := by
  let := Fintype.ofFinite (G ⧸ H)
  apply lift H h
  intro T _ ε pos
  exact ⟨univ,univ,univ_nonempty,lt_mul_of_one_lt_left (by positivity)
    (by linarith),fun _ _ _ _ => mem_univ _⟩

theorem extension [H.Normal] (h : Amenable H) (ha : Amenable (G ⧸ H)) : Amenable G := by
  apply lift H h
  intro T one ε pos
  let : DecidableEq (G ⧸ H) := Classical.decEq _
  let U := T.image (QuotientGroup.mk' H)
  obtain ⟨A,a,s⟩ := ha U (mem_image.mpr ⟨_,one,map_one _⟩) ε pos
  refine ⟨A,U*A,a,s,fun t m r n => ?_⟩
  refine mem_mul.mpr ⟨_,mem_image_of_mem (QuotientGroup.mk' H) m,_,n,?_⟩
  rw [toCoset,QuotientGroup.mk_mul,QuotientGroup.out_eq']
  rfl

end Paper9.Amenable
