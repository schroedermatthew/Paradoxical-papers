import Paper1.Tarski
import Paper5.Coind
import Paper5.ColorGood

/-! # The edge form of the Følner criterion in §11.1

First transfer a finite doubling set in the subgroup across all left cosets.
Then bound the number of points leaving a set under each of its words by
the number of crossing edges for the given generators.
-/

noncomputable section
namespace Paper5.Cayley
open Classical Finset
open scoped Pointwise

variable {G : Type*} [Group G] {S : Finset G}

/-- Sum the expansion inequality in the left cosets, using inversion
in each coset to turn left multiplication into right multiplication. -/
theorem coset_expansion {H : Subgroup G} (K : Finset H)
    (symm : ∀ s ∈ K, s⁻¹ ∈ K) (expand : ∀ F : Finset H, 2 * F.card ≤ (K • F).card)
    (U : Finset G) : 2 * U.card ≤ (U * K.image H.subtype).card := by
  let π : G → G ⧸ H := QuotientGroup.mk
  let V := U * K.image H.subtype
  have into : (V : Set G).MapsTo π (U.image π) := by
    intro x hx
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_mul.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨u,hu,(QuotientGroup.mk_mul_of_mem u s.property).symm⟩
  rw [card_eq_sum_card_image π U, card_eq_sum_card_fiberwise into, Finset.mul_sum]
  apply sum_le_sum
  intro q _
  let A := U.filter fun x => π x = q
  let B := V.filter fun x => π x = q
  let fromH : H → G := fun h => q.out * (h : G)⁻¹
  let toH : G → H := fun x => (Coind.tail H x)⁻¹
  have back (x) (hx : x ∈ A) : fromH (toH x) = x := by
    have eq : π x = q := (mem_filter.mp hx).2
    subst q
    simp [fromH,toH,Coind.tail,π]
  have inj : Function.Injective fromH := by
    intro a b h
    exact H.subtype_injective (inv_injective (mul_left_cancel h))
  have c : (A.image toH).card = A.card := by
    apply card_image_iff.mpr
    intro x hx y hy h
    exact (back x hx).symm.trans ((congrArg fromH h).trans (back y hy))
  have sub : (K • A.image toH).image fromH ⊆ B := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_smul.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have e : fromH (s • toH x) = x * ((s⁻¹ : H) : G) := by
      change q.out * ((s * toH x : H) : G)⁻¹ = _
      rw [Subgroup.coe_mul,mul_inv_rev,← mul_assoc]
      exact congrArg (· * (s : G)⁻¹) (back x hx)
    rw [e]
    obtain ⟨hu,hq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_mul.mpr ⟨x,hu,_,mem_image_of_mem _ (symm _ hs),rfl⟩,?_⟩
    exact (QuotientGroup.mk_mul_of_mem x (s⁻¹).property).trans hq
  have he := expand (A.image toH)
  rw [c] at he
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj] at hc
  exact he.trans hc

/-- Starting points in U which leave U under a fixed right translation. -/
def leaving (U : Finset G) (s : G) := U.filter fun x => x*s ∉ U

theorem leaving_mul (U : Finset G) (s t : G) :
    (leaving U (s*t)).card ≤ (leaving U s).card + (leaving U t).card := by
  have sub : leaving U (s*t) ⊆ leaving U s ∪ (leaving U t).image (· * s⁻¹) := by
    intro x hx
    obtain ⟨hu,he⟩ := mem_filter.mp hx
    by_cases e : x*s ∈ U
    · exact mem_union_right _ (mem_image.mpr
        ⟨x*s,mem_filter.mpr ⟨e,by rwa [mul_assoc]⟩,mul_inv_cancel_right _ _⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hu,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem leaving_generator (U : Finset G) {s : G} (hs : s ∈ S) :
    (leaving U s).card ≤ (arcs S U (U : Set G)ᶜ).card := by
  apply card_le_card_of_injOn (fun x => (x,s))
  · intro x hx
    obtain ⟨hu,he⟩ := mem_filter.mp hx
    exact (mem_arcs _ _ _ _ _).mpr ⟨⟨hu,hs⟩,he⟩
  exact fun _ _ _ _ h => (Prod.mk.inj h).1

/-- Track a word and its inverse together so that both use the same bound. -/
theorem leaving_word (symm : ∀ s ∈ S, s⁻¹ ∈ S) {g : G}
    (hg : g ∈ Subgroup.closure (S : Set G)) :
    ∃ n : ℕ, ∀ U : Finset G,
      (leaving U g).card ≤ n * (arcs S U (U : Set G)ᶜ).card ∧
      (leaving U g⁻¹).card ≤ n * (arcs S U (U : Set G)ᶜ).card := by
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    refine ⟨1,fun U => ?_⟩
    rw [one_mul]
    exact ⟨leaving_generator U hs,leaving_generator U (symm _ hs)⟩
  | one => exact ⟨0,fun U => by simp [leaving]⟩
  | mul s t _ _ a b =>
    obtain ⟨n,hn⟩ := a
    obtain ⟨m,hm⟩ := b
    refine ⟨n+m,fun U => ?_⟩
    rw [add_mul,mul_inv_rev]
    refine ⟨(leaving_mul _ _ _).trans (Nat.add_le_add (hn U).1 (hm U).1),?_⟩
    rw [add_comm]
    exact (leaving_mul _ _ _).trans (Nat.add_le_add (hm U).2 (hn U).2)
  | inv s _ a =>
    obtain ⟨n,hn⟩ := a
    exact ⟨n,fun U => by rw [inv_inv]; exact (hn U).symm⟩

/-- §11.1. The graph of any finite symmetric generating set of a
nonamenable subgroup has a positive uniform edge expansion constant. -/
theorem generator_expansion [Countable G] (S : Finset G) (_ne : (1 : G) ∉ S)
    (symm : ∀ s ∈ S, s⁻¹ ∈ S) (hna : ¬Paper1.IsAmenable (Subgroup.closure (S : Set G))) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : Finset G, η * U.card ≤ boundary S U := by
  let H := Subgroup.closure (S : Set G)
  obtain ⟨K,_,hs,he⟩ := Paper1.exists_symmetric_expansion hna 2
  choose n hn using fun g : H => leaving_word symm g.property
  let N := ∑ g ∈ K, n g
  refine ⟨1 / ((N : ℝ) + 1),by positivity,fun U => ?_⟩
  let A := fun g : H => (leaving U g.val).image (· * g.val)
  let D := (arcs S U (U : Set G)ᶜ).card
  have sub : U * K.image H.subtype ⊆ U ∪ K.biUnion A := by
    intro x hx
    obtain ⟨u,hu,s,hs',rfl⟩ := mem_mul.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hs'
    by_cases h : u * g.val ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨g,hg,mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,rfl⟩⟩)
  have c : (K.biUnion A).card ≤ N * D := by
    unfold N
    rw [Finset.sum_mul]
    exact card_biUnion_le.trans (sum_le_sum fun g _ => card_image_le.trans (hn g U).1)
  have e := (coset_expansion K hs he U).trans
    ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _)))
  have t : U.card ≤ (N+1) * D := by rw [add_mul,one_mul]; omega
  rw [div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity),mul_comm]
  change (U.card : ℝ) ≤ ((N : ℝ) + 1) * (D : ℝ)
  exact_mod_cast t

end Paper5.Cayley
