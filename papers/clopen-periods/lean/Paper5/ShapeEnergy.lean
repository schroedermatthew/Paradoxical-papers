import Paper5.ShapeOuter

/-! # The energy bound for the entire marked region (§12.1) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n : ℕ} {C l η : ℝ}

theorem mem_copy (g x : G) (A : Finset G) :
    x ∈ copySet g A ↔ g⁻¹*x ∈ A := by
  rw [copySet,mem_image]
  exact ⟨fun ⟨u,hu,e⟩ => by rw [← e,inv_mul_cancel_left]; exact hu,
    fun h => ⟨_,h,mul_inv_cancel_left _ _⟩⟩

theorem edges_copy (g : G) (U : Finset G) (P : Set G) :
    edges S (copySet g U) {x | g⁻¹*x ∈ P} = edges S U P := by
  let f := fun p : G × G => (g*p.1,p.2)
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (mul_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have e : arcs S (copySet g U) {x | g⁻¹*x ∈ P} = (arcs S U P).image f := by
    ext ⟨x,s⟩
    rw [mem_arcs,mem_copy,mem_image]
    constructor
    · rintro ⟨⟨hu,hs⟩,hp⟩
      exact ⟨(g⁻¹*x,s),(mem_arcs _ _ _ _ _).mpr
        ⟨⟨hu,hs⟩,by rw [mul_assoc]; exact hp⟩,Prod.ext (mul_inv_cancel_left _ _) rfl⟩
    · rintro ⟨⟨y,t⟩,hy,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simpa [mul_assoc] using (mem_arcs _ _ _ _ _).mp hy
  rw [edges,e,card_image_of_injective _ hi]
  rfl

theorem good_copy {A : Finset G} (h : Good S C l A) (g : G) :
    Good S C l (copySet g A) := by
  intro U hu
  let F := copySet g⁻¹ U
  have hf : ∀ x ∈ F, x ∉ A := by
    intro x hx ha
    exact hu (g*x) (by simpa [F,mem_copy] using hx)
      ((mem_copy _ _ _).mpr (by simpa))
  have eq : U = copySet g F := by ext x; simp [F,mem_copy]
  have card : U.card = F.card := (congrArg Finset.card eq).trans (card_image_of_injective _ (mul_right_injective g))
  have edge : edges S U (copySet g A) = edges S F A := by
    have e : (copySet g A : Set G) = {x | g⁻¹*x ∈ A} := Set.ext fun x => mem_copy _ _ _
    rw [e,eq]
    exact edges_copy _ _ _
  have b : boundary S U = boundary S F := by
    have e : (U : Set G)ᶜ = {x | g⁻¹*x ∈ (F : Set G)ᶜ} := by
      ext x
      exact not_congr ((show x ∈ U ↔ x ∈ copySet g F from by rw [eq]).trans (mem_copy _ _ _))
    rw [boundary,e,eq]
    exact edges_copy _ _ _
  rw [spareBoundary,card,b,edge]
  exact h F hf

theorem good_occupied (hr : Ready D J C l n) (hm : Marked D J M n)
    (hC : 0 ≤ C) (hp : 0 < l) (hl : l < C * η)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U) :
    Good S C (l - loss J n) (occupied J M n) := by
  rw [by_outer hr hm]
  refine lemma14c D.toDistance hC hp hl hexp n (layer J M n) (fun i => (J i).δ)
    (fun i => (J i).b) ?_ hr.pos ?_ ?_
  · rintro i hi B ⟨g,_,rfl⟩
    exact good_copy (hr.good _ hi) _
  · exact fun i hi => (div_le_iff₀' (hr.pos i hi)).mpr (hr.b_bound i hi)
  · rintro i j le hj A ⟨g,hg,rfl⟩ B ⟨h,hh,rfl⟩ ne x hx y hy
    have diff : (g,i) ≠ (h,j) :=
      fun e => ne (by rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2])
    exact (hr.b_gap i hg.1).trans_lt (outer_far hm hg hh le diff x hx y hy)

end Paper5.Reduction.Shapes
