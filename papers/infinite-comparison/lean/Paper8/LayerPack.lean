import Paper8.LayerBudget
import Paper8.OrbitOpen
import Paper8.OrbitPacking
import Paper8.NormalOrbits

/-! §§7.1 and 7.3. The same finite count handles a layer over finite
orbits and an arbitrarily large finite normal orbit. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer

variable {G Q R X : Type} [Group G] [Group Q] [Group R] [MulAction G X]
    {Z T F : Finset G} {s : G} {l p : ℕ}

def OrbitSize (A : Subgroup G) (X : Type) [MulAction G X] (b : ℕ) : Prop :=
  ∀ x : X, ∃ R : Finset X, (↑R : Set X) = MulAction.orbit A x ∧ R.card = b

/-- Pack the recorded readings by disjoint translates. Each translate
is recoverable from the destination, and then cancellation recovers both
components of the original reading. -/
theorem packing (ρ : G →* R) (x : X) (W : Set X) (D Z : Finset G)
    (w : Fin l → G) (hw : ∀ i, w i ∈ Z)
    (sep : ∀ i k, ∀ y ∈ W, ∀ z ∈ W, w i • y = w k • z → i = k) :
    l * (readings ρ D W x).card ≤ (readings ρ (Z * D) Set.univ x).card := by
  let f (a : Fin l × (R × X)) := (ρ (w a.1) * a.2.1, w a.1 • a.2.2)
  have sub : (univ ×ˢ readings ρ D W x).image f ⊆ readings ρ (Z * D) Set.univ x := by
    intro z hz
    obtain ⟨⟨i,y⟩,he,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨g,hg,rfl⟩,_⟩ := mem_readings.mp (mem_product.mp he).2
    exact mem_readings.mpr ⟨⟨_,mem_mul.mpr ⟨_,hw i,_,hg,rfl⟩,by simp [f,mul_smul]⟩,trivial⟩
  have inj : Set.InjOn f (↑((univ : Finset (Fin l)) ×ˢ readings ρ D W x) : Set (Fin l × (R × X))) := by
    rintro ⟨i,y⟩ hy ⟨k,z⟩ hz h
    have h₁ : ρ (w i) * y.1 = ρ (w k) * z.1 := congrArg Prod.fst h
    have h₂ : w i • y.2 = w k • z.2 := congrArg Prod.snd h
    obtain rfl := sep i k _ (mem_readings.mp (mem_product.mp hy).2).2 _
      (mem_readings.mp (mem_product.mp hz).2).2 h₂
    exact Prod.ext rfl (Prod.ext (mul_left_cancel h₁) (smul_left_cancel _ h₂))
  have h := card_le_card sub
  rwa [card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin] at h

/-- Each quotient class gives at most b points if the kernel orbits
have size b. The reference point in a class is chosen separately. -/
lemma reading_bound (ρ : G →* R) {b : ℕ} (hm : OrbitSize ρ.ker X b) (D : Finset G) (x : X) :
    (readings ρ D Set.univ x).card ≤ (D.image ρ).card * b := by
  choose F he hc using hm
  choose rep hrep using fun q : ↥(D.image ρ) => (mem_image.mp q.property).imp
    (fun _ h => h.2)
  let row (q : ↥(D.image ρ)) := (F (rep q • x)).image fun z => (q.val,z)
  have sub : readings ρ D Set.univ x ⊆ univ.biUnion row := by
    intro a ha
    obtain ⟨⟨g,hg,rfl⟩,_⟩ := mem_readings.mp ha
    let q : ↥(D.image ρ) := ⟨_,mem_image_of_mem ρ hg⟩
    have hk : g * (rep q)⁻¹ ∈ ρ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hrep]
      exact mul_inv_cancel _
    have hy : g • x ∈ F (rep q • x) := by
      change _ ∈ (↑(F _) : Set X)
      rw [he]
      exact MulAction.mem_orbit_iff.mpr ⟨⟨_,hk⟩,show (g * (rep q)⁻¹) • rep q • x = _
        by simp [mul_smul]⟩
    exact mem_biUnion.mpr ⟨q,mem_univ _,mem_image_of_mem _ hy⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun q _ => (card_image_le (f := fun z => (q.val,z))
    (s := F (rep q • x))).trans_eq (hc _)).trans_eq (by simp)

end Paper8.Layer
