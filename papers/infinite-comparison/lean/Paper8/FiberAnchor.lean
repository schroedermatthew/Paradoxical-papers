import Paper8.FiberPacking
import Paper8.FiberSlice

/-! §8.4. Lift the competition graph to a finite set of group
coordinates relative to a common anchor, following Paper 5 §2.3.
Each coordinate belongs to exactly one of the three payment sets. -/

open Set
open scoped Classical
noncomputable section
namespace Paper8.Fiber.Selection.Triple
variable {H Z I L : Type} [Group H] [TopologicalSpace Z] [MulAction H Z]
    [TopologicalSpace I] [DiscreteTopology I] [ContinuousConstSMul H Z]
    (p : Triple H Z I L) (T : Finset H)

def source (z : Z) (a : I × T) : I × Z := (a.1,a.2.val • z)

def matrix (z : Z) : Table (I × T) := fun a i c j =>
  pair (c.2.val * a.2.val⁻¹) (p.data (source T z a) i) (p.data (source T z c) j)

variable [Fintype I]

lemma matrix_lc : IsLocallyConstant (matrix p T) := by
  have h (a : I × T) : Continuous (fun z : Z => source T z a) :=
    continuous_const.prodMk (continuous_const_smul _)
  refine vector_lc _ fun a => vector_lc _ fun i =>
    vector_lc _ fun c => vector_lc _ fun j => ?_
  exact ((p.fixed i).comp_continuous (h a)).comp₂
    ((p.fixed j).comp_continuous (h c)) (pair _)

def tab (x : I × Z) (s : T) := Table.pay (p.matrix T (s.val⁻¹ • x.2)) (x.1,s)

def bills (x : I × Z) (i : Port) := {g : H | ∃ s : T, s.val = g ∧ p.tab T x s = i}

lemma bills_lc (i : Port) : IsLocallyConstant fun x => p.bills T x i := by
  have h : IsLocallyConstant (p.tab T) := by
    refine vector_lc _ fun s => ?_
    have l : IsLocallyConstant (Prod.fst : I × Z → I) :=
      (IsLocallyConstant.iff_continuous _).mpr continuous_fst
    exact l.comp₂ ((p.matrix_lc T).comp_continuous
      ((continuous_const_smul s.val⁻¹).comp continuous_snd))
      (fun a t => Table.pay t (a,s))
  exact h.comp (fun f => {g | ∃ s : T, s.val = g ∧ f s = i})

omit [TopologicalSpace I] [DiscreteTopology I] [ContinuousConstSMul H Z] [Fintype I] in
lemma distinct (x : I × Z) (i j : Port) (g : H)
    (a : g ∈ p.bills T x i) (b : g ∈ p.bills T x j) : i = j := by
  obtain ⟨s,rfl,rfl⟩ := a
  obtain ⟨r,e,rfl⟩ := b
  rw [Subtype.ext e]

variable [CompactSpace Z]

theorem payment (M : (p.graph).State) (hc : M.clean (Fintype.card (I × T) + 1))
    {x y : I × Z} {i j} (hx : M.idle x) (e : p.rival x i y j)
    {s t : H} (hs : s ∈ T) (ht : t ∈ T) (he : t = p.delta x i y j * s) :
    s ∈ p.bills T x i ∨ t ∈ p.bills T y j := by
  let z := s⁻¹ • x.2
  let a : I × T := (x.1,⟨s,hs⟩)
  let c : I × T := (y.1,⟨t,ht⟩)
  have h₁ : source T z a = x := Prod.ext rfl (smul_inv_smul _ _)
  have h₂ : t⁻¹ • y.2 = z := by
    rw [he,mul_inv_rev,mul_smul,← p.send e,inv_smul_smul]
  have h₃ : source T z c = y := Prod.ext rfl (by
    change t • z = y.2
    rw [← h₂,smul_inv_smul])
  let R := p.matrix T z
  have symm {v i w j} (h : R v i w j) : R w j v i := by
    exact ⟨h.1.symm,h.2.1.symm,by simpa using congrArg Inv.inv h.2.2⟩
  have proj {v i w j} (h : R v i w j) :
      p.graph.edge (source T z v) i (source T z w) j := by
    apply p.of_pair h
    simp [source,mul_smul]
  have link : R a i c j := by
    unfold R matrix
    rw [h₁,h₃]
    exact ⟨e.1,e.2.1,by
      change p.delta x i y j = t * s⁻¹
      rw [he,mul_inv_cancel_right]⟩
  have h := Table.charged (source T z) symm proj M hc (h₁.symm ▸ hx) link
  rcases h with h|h
  · exact Or.inl ⟨⟨_,hs⟩,rfl,h⟩
  · refine Or.inr ⟨⟨_,ht⟩,rfl,?_⟩
    unfold tab
    simp only [h₂]
    exact h

end Paper8.Fiber.Selection.Triple
