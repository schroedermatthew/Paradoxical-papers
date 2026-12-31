import Mathlib.Tactic.Group
import Paper8.UniformCovers
import Paper8.GrowthPacking

/-! §4.2. Translate the whole word list at once. Conjugation preserves
the number of generators, so the growth exponent is unchanged even
though the tested neighborhood and all its moves have changed. -/

open Finset
open scoped Classical
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

private theorem conjugate_words {S : Finset G} (a : G) {g : G}
    (hg : g ∈ Subgroup.closure (S : Set G)) :
    MulAut.conj a g ∈ Subgroup.closure (↑(S.image (MulAut.conj a)) : Set G) := by
  rw [coe_image]
  let f := (MulAut.conj a).toMonoidHom
  change f g ∈ Subgroup.closure (f '' (S : Set G))
  rw [← MonoidHom.map_closure]
  exact Subgroup.mem_map_of_mem f hg

theorem translate_separation {L : ℕ} (a r : G) (w : Fin L → G) {U : Set X}
    (hd : ∀ i k : Fin L, ∀ y ∈ U, ∀ z ∈ U,
      (a * w i * a⁻¹) • y = (a * w k * a⁻¹) • z → i=k) :
    ∀ i k : Fin L, ∀ y ∈ (fun x => r • x) '' U, ∀ z ∈ (fun x => r • x) '' U,
      MulAut.conj (r*a) (w i) • y = MulAut.conj (r*a) (w k) • z → i=k := by
  rintro i k _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
  have eq (v : G) (x : X) :
      MulAut.conj (r*a) v • r • x = r • (a*v*a⁻¹) • x := by
    rw [← mul_smul,← mul_smul,MulAut.conj_apply]
    congr 1
    group
  rw [eq,eq] at he
  exact hd i k y hy z hz (smul_left_cancel _ he)

variable [MetricSpace X] [ContinuousConstSMul G X]

theorem translated_cover (π : G →* Q) {b : ℕ → ℕ} (hg : PolyKernel π b)
    {F : Finset G} {C O : Set X} (hf : ReturnCover F C)
    (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    {S : Finset G} (hs : ∀ s ∈ S, π s = 1) {L : ℕ}
    (hL : 4^(b (F.card^2+S.card)+1)*F.card < L) (w : Fin L → G)
    (hw : ∀ i, w i ∈ Subgroup.closure (S : Set G))
    {P U : Set X} (hp : IsCompact P) (hu : IsOpen U) (sub : P ⊆ U) (a : G)
    (hd : ∀ i k : Fin L, ∀ y ∈ U, ∀ z ∈ U,
      (a * w i * a⁻¹) • y = (a * w k * a⁻¹) • z → i=k) (r : G) :
    HasLabeledCover π (F.image π) ((fun x => r • x) '' P) O := by
  let f := MulAut.conj (r*a)
  let T := S.image f
  have ht (t) (h : t ∈ T) : π t = 1 := by
    obtain ⟨s,hmem,rfl⟩ := mem_image.mp h
    simp [f,MulAut.conj_apply,hs _ hmem]
  have size : T.card = S.card := card_image_of_injective _ f.injective
  have bound : 4^(b (F.card^2+T.card)+1)*F.card < L := by rwa [size]
  obtain ⟨D,labels,count⟩ := growth_packing π hg hf ht bound (fun i => f (w i))
    (fun i => conjugate_words _ (hw i)) (translate_separation a r w hd)
  exact quotient_cover π (hp.image (continuous_const_smul r)) (isOpenMap_smul r _ hu)
    (Set.image_mono sub) hc ho hco labels (fun x _ => count x)

end Paper8
