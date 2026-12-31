import Paper6.InsertActualSolutions
import Paper6.FlowEquations
import Paper6.BoardFill

/-! # §§4.4, 7.1. The concrete Case I row and its period

The projection retaining row k+1 carries both the continuous fixed
values and the arrow values used in equation (11). This argument
applies at any stage and in particular at the limit.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5 Paper5.Reduction

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) [ContinuousConstSMul Γ B] (C : ℕ → ℕ)

local notation "G" => A.network S hs H inc stay
local notation "P" => A.rulesI hs H inc stay C

/-- The same proof of (18) supplies all finite-stage completions and
the Borel filling on the marked factor. -/
theorem fillerI (D : Proper (S ∪ A.T.image Inv.inv)) {h q : ℕ} (big : 6 < m-ℓ)
    (room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h)
    (cap : ∀ k, k+1 ≤ C k) (large : q+1+h+ℓ+2 ≤ m-ℓ-h) :
    Filler (A.setupI hs H inc stay D C big room) := by
  intro X _ _ _ _ _ J E ws t hf u k
  exact A.solutionsI hs H inc stay D C u hf (cap k) large

omit [ContinuousConstSMul Γ B] in
theorem row_period {X : Type} [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (p : C(X,B)) (hp : ∀ (g : Γ) x, p (g • x) = g • p x) (k : ℕ)
    (f : C(X,Field S m C k)) (eq : ∀ (g : Γ) x, f (g • x) = g • f x)
    (ok : ∀ x, A.legalI hs H inc stay (p x) k (f x)) :
    period Γ X ∣ k + 1 := by
  let R (e : Traversal Γ S m) : C(X,ℤ) :=
    ⟨fun x => readI (f x) e,(read_continuous e).comp f.continuous⟩
  let F (s : Γ) : C(X,ℤ) := if h : s ∈ S then R (.inl (1,⟨s,h⟩)) else 0
  let U := fun i => R (.inr (1,i,true))
  have skew (s : Γ) (h : s ∈ S) (x : X) : F s⁻¹ (s⁻¹ • x) = -F s x := by
    simp only [F,dite_eq_left (hs s h),dite_eq_left h,R,ContinuousMap.coe_mk,eq,
      read_shift,inv_inv,move,mul_one]
    simpa only [network,flip,one_mul] using ((ok x).1 (.inl (1,⟨s,h⟩))).2
  rw [← Int.natCast_dvd_natCast,period_dvd_iff]
  apply equation11_I (A.pullback p hp) S hs F skew U
  intro x
  have e : ∑ s ∈ S, F s x = ∑ s : S, readI (f x) (.inl (1,s)) := by
    rw [← sum_attach S (fun s => F s x)]
    exact sum_congr rfl fun s _ => by simp only [F,dite_eq_left s.property,R,ContinuousMap.coe_mk]
  have div := (A.root_div hs H inc stay _ (ok x).1).symm.trans ((ok x).2.2 1)
  rw [e,Graph.div,A.pull_incoming p hp]
  simp only [U,R,ContinuousMap.coe_mk,source,eq,read_shift,inv_inv,move,mul_one,Nat.cast_add,Nat.cast_one]
  exact div

/-- Equation (11) for each retained row, read on the actual projected
arrays. No statement about a choice of omitted rows is used. -/
theorem periodI (X : SubMulAction Γ (P).space) (I : Rows) (j : ℕ+) (hj : j ∈ I) :
    period Γ (model X I) ∣ j.val := by
  let p : C(model X I,B) := ⟨fun x => x.val.1.1,continuous_subtypeVal.fst.fst⟩
  let f : C(model X I,Field S m C (ix j)) :=
    ⟨fun x => x.val.2.2 ⟨j,hj⟩,(continuous_apply _).comp continuous_subtypeVal.snd.snd⟩
  have ok (x : model X I) : A.legalI hs H inc stay (p x) (ix j) (f x) := by
    rcases x with ⟨_,y,rfl⟩
    exact y.val.property (ix j)
  have dv := A.row_period hs H inc stay C p (fun _ _ => rfl) (ix j) f (fun _ _ => rfl) ok
  exact (Nat.sub_add_cancel j.property : ix j + 1 = j.val) ▸ dv

end Paper6.Flow.Graph
