import Paper6.BoardView
import Paper6.FlowEquations
import Paper5.ExteriorRose

/-! # The row equations as closed invariant conditions (§§4.3–4.4)

The copy bit false denotes q and true denotes q+1. A slot is a copy
bit, a finite layer and a positive generator or an extra arrow label.
Use row index k for the family of height k+1. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5 Paper5.Exterior Paper6.Board Paper6.Flow

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {m n ℓ : ℕ} (A : Graph Γ X n ℓ) (d : Basis Γ m) (q : ℕ)

def format (m n : ℕ) : Format where
  slot k := Bool × Fin (k+1) × (Index m ⊕ Fin n)
  finite _ := inferInstance
  C _ := 1

def target (q : ℕ) (b : Bool) : ℤ := if b then (q:ℤ)+1 else q

abbrev Row (Γ : Type) (m n k : ℕ) := Track Γ (Ltr (format m n) k)

def endpoint (x : X) (k : ℕ) (v : Γ) (e : (format m n).slot k) : Γ :=
  Sum.elim (fun j => v*d.pos j) (A.endAt x v) e.2.2

theorem endpoint_shift (g : Γ) (x : X) (k : ℕ) (v : Γ) (e : (format m n).slot k) :
    endpoint A d (g • x) k (g*v) e = g * endpoint A d x k v e := by
  rcases e with ⟨b,i,j|t⟩
  · exact mul_assoc _ _ _
  exact A.equivariant g x v t

theorem endpoint_local [ContinuousConstSMul Γ X] (k : ℕ) (v : Γ) (e : (format m n).slot k) :
    IsLocallyConstant fun x => endpoint A d x k v e := by
  rcases e with ⟨b,i,j|t⟩
  · exact IsLocallyConstant.const _
  exact ((A.lc t).comp_continuous (continuous_const_smul v⁻¹)).comp fun s => v*s⁻¹

def rowGraph (k : ℕ) : Graph Γ (X × Row Γ m n k) n ℓ :=
  A.pullback ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)

def entry (k : ℕ) (e : (format m n).slot k) : C(X × Row Γ m n k,ℤ) :=
  ⟨fun y => (y.2 1 e).val,
    continuous_subtypeVal.comp ((continuous_apply e).comp ((Track.read 1).comp continuous_snd))⟩

def fixed (k : ℕ) (b : Bool) (i : Fin (k+1)) (j : Index m) : C(X × Row Γ m n k,ℤ) :=
  entry k (b,i,.inl j)

def arrow (k : ℕ) (b : Bool) (i : Fin (k+1)) (t : Fin n) : C(X × Row Γ m n k,ℤ) :=
  entry k (b,i,.inr t)

def allowed (k : ℕ) (b : Bool) (i : Fin (k+1)) (y : X × Row Γ m n k) : Prop :=
  layerDiv (rowGraph A k) d.pos (fixed k b) (arrow k b) i y = target q b ∧
    ∀ t, A.step t y.1 = 1 → arrow k b i t y = 0

def legal (x : X) (k : ℕ) (f : Row Γ m n k) : Prop :=
  ∀ (g : Γ) b i, allowed A d q k b i (g • (x,f))

variable [ContinuousConstSMul Γ X]

theorem allowed_closed (k : ℕ) (b : Bool) (i : Fin (k+1)) :
    IsClosed {y | allowed A d q k b i y} := by
  let F := fixed (X := X) (Γ := Γ) (m := m) (n := n) k b
  let a := arrow (X := X) (Γ := Γ) (m := m) (n := n) k b
  let H : C(X × Row Γ m n k,ℤ) :=
    (∑ j, (F i j - pull (d.pos j) (F (prev (k+1) i) j))) + (rowGraph A k).arrowSum (a i)
  have eq (y) : H y = layerDiv (rowGraph A k) d.pos F a i y := by
    simp only [H,layerDiv,add_apply,sum_apply,sub_apply,pull_apply,Graph.arrowSum_apply]
  simp only [allowed,Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · change IsClosed {y | layerDiv (rowGraph A k) d.pos F a i y = target q b}
    simp_rw [← eq]
    exact isClosed_eq H.continuous continuous_const
  change IsClosed {y : X × Row Γ m n k | ∀ t, A.step t y.1 = 1 → a i t y = 0}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun t => ?_
  have off := (((A.lc t).isClopen_fiber 1).compl.preimage
    (continuous_fst (Y := Row Γ m n k))).isClosed
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact off.union
    (isClosed_eq (a i t).continuous (continuous_const (y := (0:ℤ))))

/-- Case II of §4.3. Every site satisfies both copy equations and
every formal loop has zero value. -/
def rules : Rules Γ X (format m n) where
  endAt := endpoint A d
  legal := legal A d q
  closed k := by
    change IsClosed {y : X × Row Γ m n k | ∀ (g : Γ) b i, allowed A d q k b i (g • y)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun b => isClosed_iInter fun i =>
      (allowed_closed A d q k b i).preimage (continuous_const_smul g)
  shift := by
    intro g x k f h v b i
    change allowed A d q k b i (v • g • (x,f))
    rw [← mul_smul]
    exact h _ _ _

end Paper6.Lift
