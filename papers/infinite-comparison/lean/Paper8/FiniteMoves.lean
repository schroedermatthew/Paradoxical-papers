import Mathlib.Tactic.Group
import Paper8.PointCover
import Paper8.Growth

/-! §5.1. Count source points by same-label differences of the return
set. Count destinations by retaining the chosen return element as one
extra coordinate. Both bounds allow nontrivial stabilizers. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.FiniteMoves

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]
  {F T Z : Finset G} {C U : Set X} {u : G} {π : G →* Q}

def moves (F T : Finset G) (u : G) : Finset G :=
  (F ×ˢ T).image fun a => a.1 * u * a.2 * u⁻¹

lemma mem_moves {d : G} :
    d ∈ moves F T u ↔ ∃ f ∈ F, ∃ t ∈ T, f * u * t * u⁻¹ = d := by
  simp only [moves,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨f,t,⟨hf,ht⟩,he⟩
    exact ⟨f,hf,t,ht,he⟩
  · rintro ⟨f,hf,t,ht,h⟩
    exact ⟨f,t,⟨hf,ht⟩,h⟩

lemma move_label (ht : ∀ t ∈ T, π t = 1) {t : G} (ht' : t ∈ T) (f u : G) :
    π (f * u * t * u⁻¹) = π f := by
  simp [ht _ ht',mul_assoc]

/-- For each t we record one return f and its labeled destination.
The pair determines t, even if two different f give the same label. -/
lemma targets (π : G →* Q) (hf : ReturnCover F C) (u : G) (y : X)
    (sep : ∀ t ∈ T, ∀ t' ∈ T, t • y = t' • y → t = t') :
    T.card ≤ F.card * (targetPairs π (moves F T u) C (u • y)).card := by
  let R := targetPairs π (moves F T u) C (u • y)
  choose f mem hit using fun t : T => hf (u • t.val • y)
  let d (t : T) := f t * u * t.val * u⁻¹
  have dest (t : T) : d t • u • y = f t • u • t.val • y := by
    simp [d,mul_smul]
  have pair (t : T) : (π (d t),d t • u • y) ∈ R := by
    apply mem_image_of_mem (fun a : G => (π a, a • u • y))
    exact mem_filter.mpr ⟨mem_moves.mpr ⟨_,mem t,_,t.property,rfl⟩,by rw [dest]; exact hit t⟩
  let record (t : T) : F × R := (⟨f t,mem t⟩,⟨_,pair t⟩)
  have inj : Function.Injective record := by
    intro t t' he
    have eq : f t = f t' := congrArg (fun a => a.1.val) he
    have hy : d t • u • y = d t' • u • y := congrArg (fun a => a.2.val.2) he
    rw [dest,dest,eq] at hy
    exact Subtype.ext (sep _ t.property _ t'.property
      (smul_left_cancel u (smul_left_cancel _ hy)))
  simpa only [Fintype.card_coe,Fintype.card_prod] using Fintype.card_le_of_injective record inj

/-- Each difference of moves with equal labels has the indicated
normal form. The finite set Z is unchanged as u varies. -/
lemma representation (ht : ∀ t ∈ T, π t = 1)
    (hz : ∀ s ∈ kernelDiff π F, ∀ t ∈ T,
      (u⁻¹ * s * u) * t * (u⁻¹ * s * u)⁻¹ ∈ Z)
    {g : G} (hg : g ∈ kernelDiff π (moves F T u)) :
    ∃ s ∈ kernelDiff π F, ∃ b ∈ T⁻¹ * Z, g * u = u * b * (u⁻¹ * s * u) := by
  obtain ⟨d,hd,e,he,hl,rfl⟩ := mem_kernelDiff.mp hg
  obtain ⟨f,hf,t,hmem,rfl⟩ := mem_moves.mp hd
  obtain ⟨f',hf',t',hmem',rfl⟩ := mem_moves.mp he
  rw [move_label ht hmem,move_label ht hmem'] at hl
  have hs : f⁻¹ * f' ∈ kernelDiff π F := mem_kernelDiff.mpr ⟨f,hf,f',hf',hl,rfl⟩
  refine ⟨_,hs,_,mem_mul.mpr ⟨t⁻¹,by simpa using hmem,_,hz _ hs _ hmem',rfl⟩,?_⟩
  group

/-- For a fixed s, every admissible return of the intermediate point
by B is the same point in U. Thus s alone records the source. -/
lemma sources (ht : ∀ t ∈ T, π t = 1)
    (hz : ∀ s ∈ kernelDiff π F, ∀ t ∈ T,
      (u⁻¹ * s * u) * t * (u⁻¹ * s * u)⁻¹ ∈ Z)
    (uniq : ∀ z : X, ∀ b ∈ T⁻¹ * Z, ∀ b' ∈ T⁻¹ * Z,
      b • z ∈ U → b' • z ∈ U → b • z = b' • z) (y : X) :
    (sourcePoints π (moves F T u) ((fun x => u • x) '' U) (u • y)).card ≤
      (kernelDiff π F).card := by
  let R := sourcePoints π (moves F T u) ((fun x => u • x) '' U) (u • y)
  let z (s : G) := (u⁻¹ * s * u) • y
  have code (a : R) : ∃ s : kernelDiff π F, ∃ b ∈ T⁻¹ * Z,
      b • z s.val ∈ U ∧ u • b • z s.val = a.val := by
    obtain ⟨hg,x,hx,he⟩ := mem_filter.mp a.property
    obtain ⟨g,hm,heq⟩ := mem_image.mp hg
    obtain ⟨s,hs,b,hb,eq⟩ := representation ht hz hm
    have hv : u • b • z s = a.val := by
      unfold z
      rw [← mul_smul, ← mul_smul, ← eq,mul_smul]
      exact heq
    exact ⟨⟨s,hs⟩,b,hb,(smul_left_cancel u (he.trans hv.symm)) ▸ hx,hv⟩
  choose s b hb hin eq using code
  have inj : Function.Injective s := by
    intro a a' he
    have ha := hin a
    have ea := eq a
    rw [he] at ha ea
    rw [uniq _ _ (hb a) _ (hb a') ha (hin a')] at ea
    exact Subtype.ext (ea.symm.trans (eq a'))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective s inj

/-- The point test is strict since |F| cubed is less than |T|.
The labels of all the moves lie in the same fixed set π(F). -/
theorem cover [MetricSpace X] [ContinuousConstSMul G X]
    (hf : ReturnCover F C) {O P : Set X} (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    (ht : ∀ t ∈ T, π t = 1) (size : F.card ^ 3 < T.card)
    (hz : ∀ s ∈ kernelDiff π F, ∀ t ∈ T,
      (u⁻¹ * s * u) * t * (u⁻¹ * s * u)⁻¹ ∈ Z)
    (hu : IsOpen U) (hp : IsCompact P) (sub : P ⊆ U)
    (sep : ∀ y ∈ U, ∀ t ∈ T, ∀ t' ∈ T, t • y = t' • y → t = t')
    (uniq : ∀ z : X, ∀ b ∈ T⁻¹ * Z, ∀ b' ∈ T⁻¹ * Z,
      b • z ∈ U → b' • z ∈ U → b • z = b' • z) :
    HasLabeledCover π (F.image π) ((fun x => u • x) '' P) O := by
  refine point_quotient_cover π (D := moves F T u) (hp.image (continuous_const_smul u))
    (isOpenMap_smul u _ hu) (Set.image_mono sub) hc ho hco ?_ ?_
  · intro d hd
    obtain ⟨f,hmem,t,hmem',rfl⟩ := mem_moves.mp hd
    rw [move_label ht hmem']
    exact mem_image_of_mem _ hmem
  · rintro _ ⟨y,hy,rfl⟩
    refine ((sources ht hz uniq y).trans (Growth.diff_card π F)).trans_lt ?_
    apply Nat.lt_of_mul_lt_mul_left (a := F.card)
    rw [← pow_succ']
    exact size.trans_le (targets π hf u y (sep y (sub hy)))

end Paper8.FiniteMoves
