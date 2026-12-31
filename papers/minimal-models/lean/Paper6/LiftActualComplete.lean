import Paper6.LiftActualPack

/-! # (18) on the actual Case II board, including the reserved slot (§7.1) -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {k m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}

namespace Copies
variable (u : Bool → PreRow A d (k+1) q)
  (count : ∀ b, (u b).Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
  (p : ∀ b, (u b).p = target q b)

def arrows (count : ∀ b, (u b).Counts D hs ha h)
    (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
    (bit : Bool) (b : Bool) (i : Fin (k+1)) :=
  ((u b).prescription (count b) big i).complete (fun _ => bit)

theorem arrows_ok (bit : Bool) : Solves u count big (arrows u count big bit) :=
  fun b i => ((u b).prescription (count b) big i).solves (fun _ => bit)

theorem arrows_eq (bit b : Bool) (i : Fin (k+1)) (x : X) (g v : Γ) (t : Fin n) :
    arrows u count big bit b i (g • x) (g*v) t = arrows u count big bit b i x v t := by
  simp [arrows,Graph.Prescription.complete,Graph.Exterior.row_eqv,mul_smul]

def solution (bit : Bool) :=
  pack u count big (arrows u count big bit) (arrows_ok u count big bit)

include p in
theorem solves (bit : Bool) (x : X) :
    legal A d q x k (solution u count big bit x) ∧ Keeps u x (solution u count big bit x) :=
  ⟨pack_legal u count big _ (arrows_ok u count big bit) p (arrows_eq u count big bit) x,
    pack_keeps u count big _ (arrows_ok u count big bit) x⟩

theorem reserved (bit b : Bool) (i : Fin (k+1)) (x : X) (hx : x ∉ (u b).P) :
    let t := (A.available (u b).P x).min' (((u b).outside (count b) big i).nonempty x hx)
    (solution u count big bit x 1 (b,i,.inr t)).val = bit.toNat := by
  let T := (u b).outside (count b) big i
  let F := (u b).prescription (count b) big i
  intro t
  change F.initial ((1:Γ)⁻¹ • x) t + T.problem.solution (fun _ => bit) ((1:Γ)⁻¹ • x) t = _
  rw [inv_one,one_smul,F.blank x t (min'_mem _ _),zero_add]
  exact T.problem.solution_reserved (fun _ => bit) x (T.nonempty x hx)

theorem two (x : X) (hx : x ∉ (u false).P) :
    solution u count big false x ≠ solution u count big true x := by
  intro he
  have l := reserved u count big false false 0 x hx
  have r := reserved u count big true false 0 x hx
  rw [he] at l
  exact (by decide : (0:ℤ) ≠ 1) (l.symm.trans r)

include p count big in
/-- (18) simultaneously in all displayed slots of a full row. -/
theorem equation18 [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X]
    (mbl : ∀ b, (u b).BorelInput) :
    ∃ r : X → Row Γ m n k, (∀ x, legal A d q x k (r x) ∧ Keeps u x (r x)) ∧
      (∀ v, Measurable fun x => r x v) ∧ ∀ (g : Γ) x, r (g • x) = g • r x := by
  choose a ma ea ok _ using fun b i => (u b).layer_completion (count b) big (mbl b) i
  refine ⟨pack u count big a ok,fun x => ⟨pack_legal u count big a ok p ea x,
    pack_keeps u count big a ok x⟩,?_,pack_eqv u count big a ok ea⟩
  intro v
  refine Measurable.of_eval fun s => ?_
  apply Measurable.subtype_mk
  rcases s with ⟨b,i,j|t⟩
  · exact ((mbl b).fixed i j).comp (continuous_const_smul v⁻¹).measurable
  exact (measurable_pi_apply t).comp ((measurable_pi_apply v).comp (ma b i))

end Copies

def zeroInput (A : Graph Γ X n ℓ) (d : Basis Γ m) (q k : ℕ) (b : Bool) :
    PreRow A d (k+1) q where
  P := ∅
  p := target q b
  copy := by cases b <;> simp [target]
  f _ _ _ := 0
  a _ _ _ := 0
  boundF := by simp
  boundA := by simp
  loops := by simp
  zeroF := by simp
  zeroA := by simp
  inside := by simp

/-- §6. The stage with no marks is nonempty before the first witness is
chosen. Use the same completion with empty protection for every family. -/
theorem start [ContinuousConstSMul Γ X] [Nonempty X] (A : Graph Γ X n ℓ)
    (d : Basis Γ m) (q : ℕ) (D : Proper S) (hs : d.S ⊆ S) (ha : ∀ s ∈ A.T, s⁻¹ ∈ S)
    (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h) : Nonempty (rules A d q).space := by
  let x := Classical.arbitrary X
  have c (k : ℕ) (b : Bool) : (zeroInput A d q k b).Counts D hs ha h := by
    intro y v _
    simp [EdgeCounts.into,sitesOf,zeroInput]
  let f (k : ℕ) := Copies.solution (zeroInput A d q k) (c k) big false x
  refine ⟨⟨((x,fun _ _ => false),(fun _ _ _ => false),f),fun k => ?_⟩⟩
  exact (Copies.solves (zeroInput A d q k) (c k) big (fun _ => rfl) false x).1

end Paper6.Lift
