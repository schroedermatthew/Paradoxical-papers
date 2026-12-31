import Paper8.GreedyApply

/-! §5. Apply the point test of Lemma 1 with one source and quotient
labels. Coincident points contribute once to each label. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

def sourcePoints (π : G →* Q) (D : Finset G) (U : Set X) (x : X) : Finset X :=
  ((kernelDiff π D).image fun g => g • x).filter fun y => y ∈ U

def targetPairs (π : G →* Q) (D : Finset G) (C : Set X) (x : X) : Finset (Q × X) :=
  (D.filter fun d => d • x ∈ C).image fun d => (π d, d • x)

theorem point_quotient_cover [MetricSpace X] [ContinuousConstSMul G X]
    (π : G →* Q) {E : Finset Q} {D : Finset G}
    {A U C O : Set X} (hA : IsCompact A) (hU : IsOpen U) (sub : A ⊆ U)
    (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    (labels : ∀ d ∈ D, π d ∈ E)
    (cnt : ∀ x ∈ A, (sourcePoints π D U x).card < (targetPairs π D C x).card) :
    HasLabeledCover π E A O := by
  have pieces : Greedy.Pieces (fun _ : Unit => D) (fun _ => π)
      (fun _ => A) (fun _ => U) O := by
    apply lemma1_points _ _ (fun _ => hA) (fun _ => hU) (fun _ => sub) hc ho hco
    rintro ⟨⟩ x hx
    rw [Fintype.sum_unique]
    exact cnt x hx
  obtain ⟨W,hw,cover,sep⟩ := pieces
  refine ⟨⟨D,inferInstance,fun d => W () d.val,Subtype.val,
    fun d => (hw () d.val d.property).1,?_,
    fun d => (hw () d.val d.property).2.2,fun d => labels d.val d.property,?_⟩⟩
  · intro x hx
    obtain ⟨d,hd,he⟩ := cover () x hx
    exact ⟨⟨d,hd⟩,he⟩
  · intro a b x y hx hy hl he
    exact Subtype.ext (sep () _ a.property () _ b.property hl x hx y hy he).2

end Paper8
