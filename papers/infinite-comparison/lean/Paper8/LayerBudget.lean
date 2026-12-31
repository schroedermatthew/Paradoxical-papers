import Paper8.LayerGreedy
import Paper8.LayerMass

/-! §7. Sum over the original differences s. The pointwise bound in
each chart is charged only to the at most p active indices for π(s). -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G R Q X I : Type} [Group G] [Group R] [Group Q] [MulAction G X]
    {F T : Finset G} {C : Set X} {ρ : G →* R} {π : G →* Q} {p l n b : ℕ}

lemma present {s g : G} : g ∈ T⁻¹ * {s} * T ↔ ∃ a ∈ T, ∃ b ∈ T, a⁻¹ * s * b = g := by
  constructor
  · intro h
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_mul.mp h
    obtain ⟨w,hw,t,ht,rfl⟩ := mem_mul.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_inv.mp hw
    rw [mem_singleton.mp ht]
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,mem_inv.mpr ⟨a,ha,rfl⟩,_,mem_singleton_self _,rfl⟩,_,hb,rfl⟩

lemma decompose {g : G} (hg : g ∈ (F * T)⁻¹ * (F * T)) :
    ∃ s ∈ F⁻¹ * F, g ∈ T⁻¹ * {s} * T := by
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hg
  obtain ⟨d,hd,rfl⟩ := mem_inv.mp hv
  obtain ⟨f,hf,a,ha,rfl⟩ := mem_mul.mp hd
  obtain ⟨f',hf',b,hb,rfl⟩ := mem_mul.mp hw
  exact ⟨_,mem_mul.mpr ⟨_,mem_inv.mpr ⟨f,hf,rfl⟩,_,hf',rfl⟩,
    present.mpr ⟨_,ha,_,hb,by simp only [mul_inv_rev,mul_assoc]⟩⟩

lemma destinations (hf : ReturnCover F C) (ρ : G →* R) (T : Finset G) (x : X) :
    (readings ρ T Set.univ x).card ≤ F.card * (readings ρ (F * T) C x).card := by
  let undo (z : G × (R × X)) := ((ρ z.1)⁻¹ * z.2.1,z.1⁻¹ • z.2.2)
  have sub : readings ρ T Set.univ x ⊆ (F ×ˢ readings ρ (F * T) C x).image undo := by
    intro z hz
    obtain ⟨⟨t,ht,rfl⟩,_⟩ := mem_readings.mp hz
    obtain ⟨f,hmem,hit⟩ := hf (t • x)
    have hm : (ρ (f*t),(f*t) • x) ∈ readings ρ (F * T) C x :=
      mem_readings.mpr ⟨⟨_,mem_mul.mpr ⟨_,hmem,_,ht,rfl⟩,rfl⟩,by simpa [mul_smul] using hit⟩
    exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hmem,hm⟩,by simp [undo,mul_smul]⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product _ _))

variable [Fintype I]

/-- Sum the bounds over s, counting an index only when its mass is high. -/
lemma cost (hT : ∀ t ∈ T, π t = 1) (W : I → Set X) (x : X)
    (active : Q → Finset I) (size : ∀ q, (active q).card ≤ p)
    (hits : ∀ i g, g ∈ (F * T)⁻¹ * (F * T) → g • x ∈ W i → i ∈ active (π g))
    (bound : ∀ i, ∀ s ∈ F⁻¹ * F, l * (readings ρ (T⁻¹ * {s} * T) (W i) x).card ≤ n) :
    l * (∑ i, (readings ρ ((F * T)⁻¹ * (F * T)) (W i) x).card) ≤
      (F⁻¹ * F).card * (p * n) := by
  let B (i : I) (s : G) := if i ∈ active (π s) then
    readings ρ (T⁻¹ * {s} * T) (W i) x else ∅
  have each (i : I) : readings ρ ((F * T)⁻¹ * (F * T)) (W i) x ⊆
      (F⁻¹ * F).biUnion (B i) := by
    intro z hz
    obtain ⟨⟨g,hg,rfl⟩,hy⟩ := mem_readings.mp hz
    obtain ⟨s,hs,he⟩ := decompose hg
    have eq : π g = π s := by
      obtain ⟨a,ha,b,hb,rfl⟩ := present.mp he
      simp [hT _ ha,hT _ hb]
    have hi := hits i g hg hy
    rw [eq] at hi
    exact mem_biUnion.mpr ⟨s,hs,by unfold B; rw [ite_eq_left hi]; exact mem_readings.mpr ⟨⟨_,he,rfl⟩,hy⟩⟩
  calc
    _ ≤ l * (∑ i, ∑ s ∈ F⁻¹ * F, (B i s).card) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => (card_le_card (each i)).trans card_biUnion_le)
    _ = ∑ s ∈ F⁻¹ * F, ∑ i, l * (B i s).card := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ _s ∈ F⁻¹ * F, p * n := by
      apply sum_le_sum
      intro s hs
      have small (i : I) : l * (B i s).card ≤ if i ∈ active (π s) then n else 0 := by
        by_cases hi : i ∈ active (π s)
        · simpa only [B,ite_eq_left hi] using bound i s hs
        · simp [B,hi]
      refine (sum_le_sum (fun i _ => small i)).trans ?_
      rw [← sum_filter]
      simpa using Nat.mul_le_mul_right n (size (π s))
    _ = _ := by simp

/-- Compare the source budget and the guaranteed return count. -/
lemma budget (hf : ReturnCover F C) (hT : ∀ t ∈ T, π t = 1)
    (W : I → Set X) (x : X) (active : Q → Finset I) (size : ∀ q, (active q).card ≤ p)
    (hits : ∀ i g, g ∈ (F * T)⁻¹ * (F * T) → g • x ∈ W i → i ∈ active (π g))
    (bound : ∀ i, ∀ s ∈ F⁻¹ * F, l * (readings ρ (T⁻¹ * {s} * T) (W i) x).card ≤ n)
    (lower : b ≤ (readings ρ T Set.univ x).card)
    (strict : F.card * ((F⁻¹ * F).card * (p * n)) < l * b) :
    (∑ i, (readings ρ ((F * T)⁻¹ * (F * T)) (W i) x).card) <
      (readings ρ (F * T) C x).card := by
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  apply Nat.lt_of_mul_lt_mul_left (a := F.card)
  apply (Nat.mul_le_mul_left F.card (cost hT W x active size hits bound)).trans_lt
  rw [mul_left_comm F.card l]
  exact strict.trans_le (Nat.mul_le_mul_left _ (lower.trans (destinations hf ρ T x)))

end Paper8.Layer
