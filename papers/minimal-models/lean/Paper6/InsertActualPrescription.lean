import Paper6.InsertActualDiv

/-! # §7.1. The Case I prescription and its residual

Use the extra arrows of the pullback to the marked base. Under the
count in (14) and the slot equations, their available coordinates
satisfy every inequality required by the reserved-bit algorithm.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [TopologicalSpace X] [MulAction Γ X]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (p : C(X,B)) (hp : ∀ (g : Γ) x, p (g • x) = g • p x)

theorem pull_incoming (x : X) :
    (A.pullback p hp).incoming x = A.incoming (p x) := by
  ext e
  exact ((A.pullback p hp).mem_incoming x e).trans
    ((by rw [A.pull_end p hp] : (A.pullback p hp).endAt x e.2.val e.1 = 1 ↔
      A.endAt (p x) e.2.val e.1 = 1).trans (A.mem_incoming (p x) e).symm)

variable {A p} {hs : ∀ s ∈ S, s⁻¹ ∈ S} {H : Subgroup Γ} {inc : ∀ s ∈ S, s ∈ H}
  {stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H} {P : Set X}
  {C : ℕ → ℕ} {k h q : ℕ} {f : X → Traversal Γ S m → ℤ}

local notation "G" => A.network S hs H inc stay
local notation "U" => A.pullback p hp

namespace PartialI

variable (r : A.PartialI hs H inc stay p P C k h f)
  (cap : k + 1 ≤ C k) (large : q + 1 + h + ℓ + 2 ≤ m - ℓ - h)

include r in
theorem at_shift (x : X) (g : Γ) (e : Traversal Γ S m) :
    f (g⁻¹ • x) e = f x (move g e) := by
  simpa using (r.eqv (g⁻¹ • x) g e).symm

include r hp in
theorem blank (x : X) (i : Fin m) (hi : i ∈ (U).available P x) :
    f x (.inr (1,i,true)) = 0 := by
  obtain ⟨_,hx,_,hd⟩ := mem_filter.mp hi
  apply r.zero x hx _ (((G _).mem _ _).mpr rfl)
  change (A.endAt (p x) 1 i)⁻¹ • x ∉ P
  simpa [endAt,pullback] using hd

/-- From the incident count to a valid exterior update problem. -/
def exterior (hp : ∀ (g : Γ) x, p (g • x) = g • p x)
    (r : A.PartialI hs H inc stay p P C k h f)
    (cap : k + 1 ≤ C k) (large : q + 1 + h + ℓ + 2 ≤ m - ℓ - h) :
    (A.pullback p hp).Exterior P := by
  refine (A.pullback p hp).exteriorOfIncident S hs H inc (A.pull_stay H p hp stay)
    P q h (k := (k:ℤ)+1) (C := C k) (by exact_mod_cast (show 1 ≤ C k from le_trans (Nat.succ_pos _) cap))
    (by rw [abs_of_nonneg (by omega)]; exact_mod_cast cap) large ?_ f
    (fun x e => (r.hf x e).1) ?_ ?_
  · intro x hx
    unfold protectedTargets
    rw [A.pull_network hs H inc stay p hp]
    exact r.bound _ hx
  · intro x hx
    rw [A.pull_network hs H inc stay p hp]
    exact r.inside _ hx
  intro x hx
  rw [A.pull_network hs H inc stay p hp]
  exact r.zero _ hx

theorem residual : ∀ x, (exterior hp r cap large).r x =
    (k:ℤ)+1 - ((∑ s : S, f x (.inl (1,s))) + ((∑ i, f x (.inr (1,i,true))) -
      ∑ d ∈ (U).incoming x, f ((U).source d x) (.inr (1,d.1,true)))) := by
  intro x
  change (k:ℤ)+1 - ((U).network S hs H inc (A.pull_stay H p hp stay) x).divergence
    (f x) 1 = _
  rw [A.pull_network hs H inc stay p hp,A.root_div hs H inc stay _ (r.hf x),
    A.pull_incoming p hp]
  simp only [source,r.at_shift,move,mul_one]
  rfl

/-- (18) now has its actual initial arrow assignment and fixed-edge sum. -/
def prescription (hp : ∀ (g : Γ) x, p (g • x) = g • p x)
    (r : A.PartialI hs H inc stay p P C k h f)
    (cap : k + 1 ≤ C k) (large : q + 1 + h + ℓ + 2 ≤ m - ℓ - h) :
    Prescription (exterior hp r cap large) where
  fixed x := ∑ s : S, f x (.inl (1,s))
  initial x i := f x (.inr (1,i,true))
  target := (k:ℤ)+1
  bound x i := (r.hf x (.inr (1,i,true))).1
  blank := blank hp r
  residual := residual hp r cap large

section Borel
variable [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul Γ X]

omit [ContinuousConstSMul Γ X] [BorelSpace X] in
theorem initial_measurable (hf : Measurable f) :
    Measurable (prescription hp r cap large).initial :=
  Measurable.of_eval fun i => (measurable_pi_apply (.inr (1,i,true) : Traversal Γ S m)).comp hf

omit [ContinuousConstSMul Γ X] in
theorem residual_measurable [ContinuousConstSMul Γ B] (hf : Measurable f) :
    Measurable (exterior hp r cap large).r := by
  have hv (x : X) : (exterior hp r cap large).r x =
      (k:ℤ)+1 - ∑ e ∈ (G (p x)).out 1, f x e := by
    change (k:ℤ)+1 - ((U).network S hs H inc (A.pull_stay H p hp stay) x).divergence
      (f x) 1 = _
    rw [A.pull_network hs H inc stay p hp]
    rfl
  rw [show (exterior hp r cap large).r = _ from funext hv]
  have eq (x : X) : ∑ e ∈ (G (p x)).out 1, f x e =
      ∑ e ∈ A.candidates S 1, if A.tail S (p x) e = 1 then f x e else 0 := sum_filter _ _
  simp_rw [eq]
  refine measurable_const.sub (Finset.measurable_fun_sum _ fun e _ => ?_)
  exact Measurable.ite (((A.tail_local S e).comp_continuous p.continuous).isClopen_fiber
    1).isOpen.measurableSet ((measurable_pi_apply _).comp hf) measurable_const

end Borel
end PartialI
end Paper6.Flow.Graph
