import Paper8.FiberBound
import Paper8.FiberReduction
import Paper8.GreedyApply

/-! §8.2. A common bound for the stabilizer makes the move count in
Lemma 1 strict on the fiber. The multiplicity at a projected destination
is controlled by remembering the chosen return element. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8
variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

namespace Fiber

/-- Use the first n shifts from the sequence of §8.1. -/
def first (D : Finset G) (t : ℕ → G) (n : ℕ) : Finset G :=
  univ.image fun p : D × Fin n => p.1.val * t p.2.val

private theorem hits {D B : Finset G} {C : Set X} (hd : ReturnCover D C)
    {t : ℕ → G} {y : Y} (ht : Apart D y t)
    (hb : ∀ b ∈ B, b ∈ MulAction.stabilizer G y) (n : ℕ) (x : X) :
    n * B.card ≤ D.card * (((first D t n) * B).filter (fun g => g • x ∈ C)).card := by
  let I := Fin n × B
  let R := ((first D t n) * B).filter (fun g => g • x ∈ C)
  choose d hD hC using fun a : I => hd (t a.1.val • a.2.val • x)
  let g (a : I) := d a * t a.1.val * a.2.val
  have mem (a : I) : g a ∈ R := by
    refine mem_filter.mpr ⟨mem_mul.mpr ⟨_,?_,_,a.2.property,rfl⟩,?_⟩
    · exact mem_image.mpr ⟨(⟨d a,hD a⟩,a.1),mem_univ _,rfl⟩
    · simpa only [g,mul_smul] using hC a
  have point (a : I) : g a • y = d a • t a.1.val • y := by
    unfold g
    rw [mul_smul,mul_smul,show a.2.val • y = y from hb _ a.2.property]
  let record (a : I) : D × R := (⟨d a,hD a⟩,⟨g a,mem a⟩)
  have inj : Function.Injective record := by
    intro a b h
    have de : d a = d b := congrArg (fun p => p.1.val) h
    have ge : g a = g b := congrArg (fun p => p.2.val) h
    have ie : a.1 = b.1 := Fin.ext (ht _ _ _ (hD a) _ (hD b) (by rw [← point,← point,ge]))
    unfold g at ge
    rw [ie,de] at ge
    exact Prod.ext ie (Subtype.ext (mul_left_cancel ge))
  simpa only [I,R,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective record inj

/-- The intersection of all first-stage differences with the stabilizer
already equals the same-index test in §8.2 by separation. -/
private theorem losses {A B : Finset G} {y : Y}
    (hb : ∀ b ∈ B, b ∈ MulAction.stabilizer G y) :
    let H := MulAction.stabilizer G y
    (((A * B)⁻¹ * (A * B)).filter fun g => g ∈ H) ⊆
      B⁻¹ * ((A⁻¹ * A).filter fun s => s ∈ H) * B := by
  intro H g h
  obtain ⟨hm,hg⟩ := mem_filter.mp h
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_inv.mp hz
  obtain ⟨d,hd,b,hb₁,rfl⟩ := mem_mul.mp hx
  obtain ⟨e,he,c,hc,rfl⟩ := mem_mul.mp hw
  have hs : d⁻¹ * e ∈ H := by
    have hh := H.mul_mem (H.mul_mem (hb b hb₁) hg) (H.inv_mem (hb c hc))
    simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hh
  rw [mul_inv_rev,← mul_assoc, mul_assoc b⁻¹]
  exact mem_mul.mpr ⟨_,mem_mul.mpr ⟨b⁻¹,by simpa using hb₁,_,mem_filter.mpr
    ⟨mem_mul.mpr ⟨d⁻¹,by simpa using hd,_,he,rfl⟩,hs⟩,rfl⟩,_,hc,rfl⟩

theorem count {D : Finset G} {C : Set X} (hd : ReturnCover D C)
    {t : ℕ → G} {y : Y} (ht : Apart D y t)
    (h : StabilizerBound (MulAction.stabilizer G y)) :
    ∃ L : Finset G, ∀ x : X, ((L⁻¹ * L).filter fun g => g • y = y).card <
      (L.filter fun d => d • x ∈ C).card := by
  let H := MulAction.stabilizer G y
  obtain ⟨J,hJ⟩ := h.ambient
  let n := D.card * J + 1
  let A := first D t n
  obtain ⟨B,hne,hb,small⟩ := hJ ((A⁻¹ * A).filter fun s => s ∈ H)
    (fun _ hm => (mem_filter.mp hm).2)
  refine ⟨A * B, fun x => ?_⟩
  have eq : ((A * B)⁻¹ * (A * B)).filter (fun g => g • y = y) =
      ((A * B)⁻¹ * (A * B)).filter (fun g => g ∈ H) := by
    ext
    simp only [mem_filter,H,MulAction.mem_stabilizer_iff]
  rw [eq]
  refine ((card_le_card (losses (A := A) hb)).trans small).trans_lt ?_
  apply Nat.lt_of_mul_lt_mul_left (a := D.card)
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (card_pos.mpr hne)).trans_le
    (hits hd ht hb n x)

variable [MetricSpace X] [MetricSpace Y] [ContinuousConstSMul G X]
    [CompactSpace X] {ρ : X → Y} {y : Y}

theorem stabilizer_cover (hc : Continuous ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    {D : Finset G} {C V : Set X} (hd : ReturnCover D C)
    (hC : IsCompact C) (hv : IsOpen V) (sub : C ⊆ V)
    {t : ℕ → G} (ht : Apart D y t)
    (h : StabilizerBound (MulAction.stabilizer G y)) :
    ComparesOn G (ρ ⁻¹' {y}) V := by
  obtain ⟨L,hL⟩ := count hd ht h
  let bad := ((L⁻¹ * L).filter fun g => g • y ≠ y).image fun g => g • y
  let U := ρ ⁻¹' (↑bad : Set Y)ᶜ
  let P := ρ ⁻¹' ({y} : Set Y)
  have op : IsOpen U := bad.finite_toSet.isClosed.isOpen_compl.preimage hc
  have hp : IsCompact P := (isClosed_singleton.preimage hc).isCompact
  have incl : P ⊆ U := by
    intro x hx hbad
    obtain ⟨g,hg,e⟩ := mem_image.mp hbad
    exact (mem_filter.mp hg).2 (e.trans hx)
  have pieces : Greedy.Pieces (fun _ : Unit => L) (fun _ _ => ())
      (fun _ => P) (fun _ => U) V := by
    apply lemma1 _ _ (fun _ => hp) (fun _ => op) (fun _ => incl) hC hv sub
    rintro ⟨⟩ x hx
    rw [Fintype.sum_unique,same_label_diffs]
    refine lt_of_le_of_lt (card_le_card ?_) (hL x)
    intro g hg
    obtain ⟨hm,hgU⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hm,?_⟩
    by_contra ne
    exact hgU (mem_image.mpr ⟨g,mem_filter.mpr ⟨hm,ne⟩,by rw [he,show ρ x = y from hx]⟩)
  obtain ⟨W,hw,cov,sep⟩ := pieces
  refine ⟨L,inferInstance,fun d => W () d.val,Subtype.val,fun d => (hw () _ d.property).1,
    ?_,fun d => (hw () _ d.property).2.2,?_⟩
  · intro x hx
    obtain ⟨g,hm,hi⟩ := cov () x hx
    exact ⟨⟨g,hm⟩,hi⟩
  · intro a b x z hx hz eq
    exact Subtype.ext (sep () _ a.property () _ b.property rfl x hx z hz eq).2

end Fiber

/-- Theorem B(1). The stabilizer acts at just the chosen fiber. -/
theorem theoremB_1 [MetricSpace X] [MetricSpace Y] [Infinite Y]
    [ContinuousConstSMul G X] [CompactSpace X] (hm : MulAction.IsMinimal G X)
    {ρ : X → Y} (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x) {y : Y}
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    (h : StabilizerBound (MulAction.stabilizer G y)) {V : Set X}
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨C,D,hC,sub,hd⟩ := compact_return hm hv hne
  obtain ⟨t,ht⟩ := Fiber.apart_sequence hm hc hs he D y
  exact Fiber.reduce hc he hy (Fiber.stabilizer_cover hc he hd hC hv sub ht h)

end Paper8
