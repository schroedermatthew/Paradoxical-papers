import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Paper8.LabelsDefs
import Paper8.LabelsExpansion

/-! §9.2. For each return move, allow all corrected labels. To verify
Hall's condition we bound the expanded set directly by the product of
the correction set and the union of the allowed labels. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]
    (π : G →* Q) {F D : Finset G} {A : Finset Q} {r : ℕ}

private theorem count_rows (hf : repetitions π F ≤ r) (s : Finset F) :
    s.card ≤ r * (s.image fun x => π x.val).card := by
  apply card_le_mul_card_image
  intro q _
  have sub : (s.filter (fun x => π x.val = q)).image Subtype.val ⊆
      F.filter (fun x => π x = q) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at h
  exact h.trans ((repetitions_le_iff π F r).mp hf q)

/-- Each a is lifted to a group move, with one correction from D on
the left. Multiplying through by this correction costs at most |D|. -/
theorem choose_distinct (hd : D.Nonempty)
    (ha : ∀ E : Finset Q, r * D.card * E.card ≤ (A * E).card)
    (p : A → G) (hp : ∀ a : A, ∃ d ∈ D, π (p a) = π d * a.val)
    (hf : repetitions π F ≤ r) :
    ∃ j : F → A, Function.Injective (fun f : F => π (p (j f) * f.val)) := by
  let opt (f : F) := univ.image (fun a : A => π (p a * f.val))
  have hall (s : Finset F) : s.card ≤ (s.biUnion opt).card := by
    let E := s.image fun x => π x.val
    let uncorrect (z : G × Q) := (π z.1)⁻¹ * z.2
    have sub : A * E ⊆ (D ×ˢ s.biUnion opt).image uncorrect := by
      intro x hx
      obtain ⟨a,h₁,y,h₂,rfl⟩ := mem_mul.mp hx
      obtain ⟨f,hf',rfl⟩ := mem_image.mp h₂
      let i : A := ⟨a,h₁⟩
      obtain ⟨d,hd',he⟩ := hp i
      have hy : π (p i * f.val) ∈ s.biUnion opt :=
        mem_biUnion.mpr ⟨f,hf',mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
      refine mem_image.mpr ⟨(d,π (p i * f.val)),mem_product.mpr ⟨hd',hy⟩,?_⟩
      change (π d)⁻¹ * π (p i * f.val) = _
      rw [map_mul, he, mul_assoc, inv_mul_cancel_left]
    apply Nat.le_of_mul_le_mul_left _ hd.card_pos
    calc
      D.card * s.card ≤ D.card * (r * E.card) := Nat.mul_le_mul_left _ (count_rows π hf s)
      _ = r * D.card * E.card := by ac_rfl
      _ ≤ (A * E).card := ha E
      _ ≤ (D ×ˢ s.biUnion opt).card := (card_le_card sub).trans card_image_le
      _ = _ := card_product _ _
  obtain ⟨rep,hinj,hrep⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  choose j _ hj using fun f => mem_image.mp (hrep f)
  exact ⟨j, (show (fun f : F => π (p (j f) * f.val)) = rep from funext hj).symm ▸ hinj⟩

/-- Each original piece retains its domain. The corrections move its
image into V and the corrected products have pairwise distinct labels. -/
theorem relabel {U V : Set X}
    (hc : ReturnCover F U) (hd : D.Nonempty)
    (ha : ∀ E : Finset Q, r * D.card * E.card ≤ (A * E).card)
    (p : A → G) (hp : ∀ a : A, ∃ d ∈ D, π (p a) = π d * a.val)
    (hV : ∀ a : A, ∀ x ∈ U, p a • x ∈ V) (hf : repetitions π F ≤ r) :
    ∃ F' : Finset G, ReturnCover F' V ∧ Set.InjOn π (↑F' : Set G) := by
  obtain ⟨j,hj⟩ := choose_distinct π hd ha p hp hf
  let g (f : F) := p (j f) * f.val
  refine ⟨univ.image g, ?_, ?_⟩
  · intro x
    obtain ⟨f,hf',he⟩ := hc x
    let i : F := ⟨f,hf'⟩
    refine ⟨g i, mem_image_of_mem g (mem_univ _), ?_⟩
    unfold g
    rw [mul_smul]
    exact hV _ _ he
  · intro x hx y hy h
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hy
    exact congrArg g (hj h)

end Paper8
