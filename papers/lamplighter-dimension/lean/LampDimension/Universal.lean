import LampDimension.Equality
import LampDimension.Orders

/-! # §6. Theorem D for every Borel action with height-zero stabilizers -/
open LampSpeed.Phase MajorityClock
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

def a : W := ⟨Finsupp.single 0 1,0⟩
def short := ShortWord a (T 1)

theorem short_height {s : ℕ} {g : W} (h : short s g) :
    -(s:ℤ) ≤ g.height ∧ g.height ≤ s := by
  obtain ⟨w,l,ok,rfl⟩ := h
  suffices b : -(w.length:ℤ) ≤ w.prod.height ∧ w.prod.height ≤ w.length by omega
  clear l
  induction w with
  | nil => simp
  | cons u w ih =>
    have hu : -1 ≤ u.height ∧ u.height ≤ 1 := by
      rcases ok u (by simp) with rfl|rfl|rfl|rfl <;> decide
    have b := ih (fun v hv => ok v (by simp [hv]))
    rw [List.prod_cons,List.length_cons,mul_height]
    omega

theorem T_repeat (r : ℤ) (k : ℕ) : (T r)^k = T (k*r) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,T_add]

theorem short_T {r : ℤ} {s : ℕ} (l : -(s:ℤ) ≤ r) (u : r ≤ s) : short s (T r) := by
  let d : ℤ := if r < 0 then -1 else 1
  refine ⟨List.replicate r.natAbs (T d),by rw [List.length_replicate]; omega,?_,?_⟩
  · intro g h
    have e : g = T d := (List.mem_replicate.mp h).2
    rw [e]
    right; right
    unfold d
    split
    · right
      have a : T (-1) * T 1 = 1 := by rw [← T_add]; norm_num; rfl
      exact eq_inv_of_mul_eq_one_left a
    exact Or.inl rfl
  · rw [List.prod_replicate,T_repeat]
    congr 1
    unfold d
    split
    · simp [abs_of_neg ‹r < 0›]
    · simp [abs_of_nonneg (show 0 ≤ r by omega)]

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [MulAction W X]
    [MeasurableConstSMul W X]

def localMoves (s : ℕ) (x y : X) (k : ℤ) :=
  ∃ g : W, short s g ∧ g • x = y ∧ g.height = k

theorem arbitraryAccuracy (stab : ∀ (x : X) (g : W), g • x = x → g.height = 0)
    (s : ℕ) : ArbitraryAccuracy (localMoves (X := X) s) := by
  have comm (x y : W) (hx : x.height = 0) (hy : y.height = 0) : x*y = y*x := by
    apply Lamp.ext <;> simp [mul_lamps,hx,hy,add_comm]
  intro δ hδ _
  obtain ⟨U,one,inside⟩ := finiteWindow a (T 1) s
  obtain ⟨m,H,pos,f,mf,hf⟩ := majorityOnFinite Lamp.height mul_height (T 1) rfl
    comm stab U one δ hδ
  refine ⟨m,pos,fun i x => (f i x).val,fun i =>
    (measurable_of_finite (fun z : Fin (H+1) => (z.val:ℤ))).comp (mf i),?_⟩
  intro x
  obtain ⟨I,large,he⟩ := hf x
  rw [Fintype.card_fin]
  refine large.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rintro _ _ ⟨g,hg,rfl,rfl⟩
  exact he i hi _ (inside g hg)

def Universal (s P : ℕ) (ε : ℝ) :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction W Y]
    [MeasurableConstSMul W Y], (∀ (x : Y) (g : W), g • x = x → g.height = 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → Y → ℤ,
      (∀ i, InRange P (f i)) ∧ ListReads (localMoves s) ε f

theorem universal_of_lt {s P : ℕ} {ε : ℝ} (p : 0 < P) (e : ε < 1)
    (strict : 2*(s:ℝ) < ε*P) : Universal s P ε := by
  intro Y _ _ _ _ stab
  have bounded : ∀ (x y : Y) k, localMoves s x y k → -(s:ℤ) ≤ k ∧ k ≤ s := by
    rintro x _ _ ⟨g,hg,rfl,rfl⟩
    exact short_height hg
  obtain ⟨m,hm,f,b,h⟩ := theoremD_sufficient p e strict bounded (arbitraryAccuracy stab s)
  let E := Fintype.equivFin (Fin m × Fin P)
  let : Nonempty (Fin m × Fin P) := ⟨(⟨0,hm⟩,⟨0,p⟩)⟩
  refine ⟨_,Fintype.card_pos,fun i => f (E.symm i),fun i => b _,fun i => h.borel _,?_⟩
  intro x
  rw [Fintype.card_fin,number_sum]
  have z := h.majority x
  rw [number_sum] at z
  rw [← Equiv.sum_comp E]
  simpa only [Equiv.symm_apply_apply] using z

/-- Theorem D. The strict inequality is necessary for a universal guarantee,
and sufficient for all the prescribed Borel actions. -/
theorem theoremD {s P : ℕ} {ε : ℝ} (hs : 0 < s) (p : 0 < P) (e : ε < 1) :
    Universal s P ε ↔ 2*(s:ℝ) < ε*P := by
  refine ⟨fun h => ?_,universal_of_lt p e⟩
  let : StandardBorelSpace free := borel.standardBorel
  let : MulAction W free := {
    smul := act
    one_smul := fun x => Subtype.ext (shift_one _)
    mul_smul := fun g h x => Subtype.ext (shift_mul g h x.val) }
  let : MeasurableConstSMul W free := ⟨act_measurable⟩
  obtain ⟨m,hm,f,b,hf⟩ := h free (fun x g he => by rw [act_free x g he]; rfl)
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact theoremD_necessary hs p e (fun x r l u => ⟨T r,short_T l u,rfl,rfl⟩) hf b

end LampDimension
