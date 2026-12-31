import Paper5.GroveCone
import Paper5.GroveLinks
import Paper5.GroveBalance

/-! # Recovering the ends from the bits in (8), §5.2 -/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L) (x : X)
local notation "W" => V Γ L

structure Balanced (p : W → W → ℤ) : Prop where
  bits : ∀ v w, p v w = 0 ∨ p v w = 1
  absent : ∀ v w, ¬F.edge x v w → p v w = 0
  eqn : ∀ v, ∑ w ∈ F.nbr v, (p v w - p w v) = F.r x v

def Points (p : W → W → ℤ) (v w : W) : Prop :=
  (F.edge x v w ∧ p v w = 0) ∨ (F.edge x w v ∧ p w v = 1)

def CommonTail (r s : ℕ → W) := ∃ i j, ∀ k : ℕ, r (i+k) = s (j+k)

/-- Represent an end by the ray starting at each vertex. -/
structure Rays (p : W → W → ℤ) (R : W → ℕ → W) : Prop where
  start : ∀ v, R v 0 = v
  idle : ∀ v, ¬F.active x v → ∀ i, R v i = v
  along : ∀ v, F.active x v → ∀ i, F.Points x p (R v i) (R v (i+1))
  simple : ∀ v, F.active x v → Function.Injective (R v)
  coherent : ∀ v w, F.Linked x v w → CommonTail (R v) (R w)

variable {F x} {p : V Γ L → V Γ L → ℤ} {v : V Γ L}

theorem Balanced.single (h : F.Balanced x p) (hv : F.active x v) :
    ∃! w, F.Points x p v w := by
  let D := (F.nbr v).filter (F.Points x p v)
  have eq (w : W) : p v w - p w v = (if F.edge x v w then (1:ℤ) else 0) -
      (if F.Points x p v w then 1 else 0) := by
    by_cases e : F.edge x v w
    · rcases h.bits v w with a|a <;>
        simp [Points,e,F.asymm e,h.absent w v (F.asymm e),a]
    by_cases b : F.edge x w v
    · rcases h.bits w v with a|a <;> simp [Points,e,b,h.absent v w e,a]
    simp [Points,e,b,h.absent v w e,h.absent w v b]
  have he := h.eqn v
  simp_rw [eq] at he
  rw [sum_sub_distrib,F.rank_sum,ite_eq_left hv,sub_right_inj,←sum_filter,sum_const,
    nsmul_eq_mul,mul_one] at he
  obtain ⟨j,hj⟩ := card_eq_one.mp (show D.card = 1 by exact_mod_cast he)
  have mem (i) : F.Points x p v i ↔ i = j := by
    rw [← mem_singleton,←hj,mem_filter]
    exact ⟨fun hi => ⟨F.bound (hi.imp And.left And.left),hi⟩,And.right⟩
  exact ⟨j,(mem j).mpr rfl,fun i => (mem i).mp⟩

theorem Balanced.realize (h : F.Balanced x p) :
    ∃ z : F.Whole, z.val.val.1 = x ∧ ∀ v w, F.bit (v,w) z.val = p v w := by
  let a (v : W) := if hv : F.active x v then some (h.single hv).exists.choose else none
  have arr (v w : W) : a v = some w ↔ F.Points x p v w := by
    by_cases hv : F.active x v
    · simp only [a,dite_eq_left hv,Option.some.injEq]
      exact ⟨fun e => e ▸ (h.single hv).exists.choose_spec,fun hw =>
        (h.single hv).unique (h.single hv).exists.choose_spec hw⟩
    simp only [a,dite_eq_right hv,reduceCtorEq, false_iff]
    exact fun hw => hv (F.adj_active (hw.imp And.left And.left))
  have cl (v) : F.ClosedAt x a v := by
    refine ⟨fun w hw => ((arr v w).mp hw).imp And.left And.left,fun w hw => ?_⟩
    rw [arr,Ne,arr]
    rcases hw with e|e
    · rcases h.bits v w with b|b <;> simp [Points,e,F.asymm e,b]
    rcases h.bits w v with b|b <;> simp [Points,e,F.asymm e,b]
  let z : F.Stopped := ⟨(x,a),cl⟩
  have free : ∀ v, v ∉ F.stops z := by
    rintro v ⟨hv,hn⟩
    change a v = none at hn
    simp [a,show F.active x v from hv] at hn
  refine ⟨⟨z,free⟩,rfl,fun v w => ?_⟩
  rw [F.bit_apply]
  change (if F.edge x v w ∧ a v ≠ some w then (1:ℤ) else 0) = p v w
  by_cases e : F.edge x v w
  · rcases h.bits v w with b|b <;> simp [Ne,arr,Points,e,F.asymm e,b]
  simp [e,h.absent v w e]

/-- The converse of (8). In every component all the rays have a common end. -/
theorem Balanced.ends (h : F.Balanced x p) : ∃! R, F.Rays x p R := by
  obtain ⟨z,rfl,hbit⟩ := h.realize
  let a := z.val.val.2
  let d (v : W) := (a v).getD v
  let R (v : W) (i : ℕ) := d^[i] v
  have arr (v) (hv : F.active z.val.val.1 v) : a v = some (d v) := by
    have hn : a v ≠ none := fun e => z.property v ⟨hv,e⟩
    unfold d
    cases he : a v with
    | none => exact (hn he).elim
    | some w => rfl
  have nextv (v i) : R v (i+1) = d (R v i) := Function.iterate_succ_apply' d i v
  have live (v) (hv : F.active z.val.val.1 v) (i) : F.active z.val.val.1 (R v i) := by
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [nextv]
      exact F.adj_active (F.adj_symm ((z.val.property _).1 _ (arr _ ih)))
  have step (v) (hv : F.active z.val.val.1 v) (i) :
      F.Step z.val.val.1 a (R v (i+1)) (R v i) := by
    rw [nextv]
    have he := arr _ (live v hv i)
    have ha := (z.val.property _).1 _ he
    exact ⟨F.adj_symm ha,((z.val.property _).2 _ ha).mp he⟩
  have along (v) (hv : F.active z.val.val.1 v) (i) :
      F.Points z.val.val.1 p (R v i) (R v (i+1)) := by
    have he := (step v hv i).head z.val.property
    rcases (step v hv i).1 with e|e
    · exact Or.inr ⟨e,by rw [←hbit,F.bit_apply,ite_eq_left ⟨e,(step v hv i).2⟩]⟩
    exact Or.inl ⟨e,by rw [←hbit,F.bit_apply,ite_eq_right (fun h => h.2 he)]⟩
  have inj (v) (hv : F.active z.val.val.1 v) : Function.Injective (R v) := by
    have lt (i j : ℕ) (e : i < j) : R v i ≠ R v j := by
      have below : F.Below z.val.val.1 a (R v j) (R v (i+1)) := by
        induction j, e using Nat.le_induction with
        | base => exact .self
        | succ j _ ih => exact (Below.step (step v hv j) .self).join ih
      intro he
      rw [←he] at below
      exact Below.cycle z.val.property (step v hv i) below
    intro i j e
    exact le_antisymm (le_of_not_gt (fun h => lt j i h e.symm)) (le_of_not_gt (fun h => lt i j h e))
  have meet (v w) (link : F.Linked z.val.val.1 v w) : ∃ i j, R v i = R w j := by
    induction link with
    | self => exact ⟨0,0,rfl⟩
    | @edge u w _ adj ih =>
      obtain ⟨i,j,eq⟩ := ih
      by_cases e : a u = some w
      · have t : d u = w := by simp [d,e]
        cases j with
        | zero => exact ⟨i+1,0,by rw [nextv,eq]; exact t⟩
        | succ j => exact ⟨i,j,eq.trans (by rw [←t]; exact Function.iterate_succ_apply d j u)⟩
      have t : d w = u := by simp [d,show a w = some u from Step.head ⟨adj,e⟩ z.val.property]
      exact ⟨i,j+1,eq.trans (by rw [show R w (j+1) = R (d w) j from
        Function.iterate_succ_apply d j w,t])⟩
  have same (v w) (link : F.Linked z.val.val.1 v w) : CommonTail (R v) (R w) := by
    obtain ⟨i,j,e⟩ := meet v w link
    refine ⟨i,j,fun k => ?_⟩
    induction k with
    | zero => exact e
    | succ k ih => rw [←Nat.add_assoc,←Nat.add_assoc,nextv,nextv,ih]
  have idle (v) (hv : ¬F.active z.val.val.1 v) (i) : R v i = v := by
    have t : a v = none := by
      cases e : a v with
      | none => rfl
      | some w => exact (hv (F.adj_active ((z.val.property _).1 _ e))).elim
    induction i with
    | zero => rfl
    | succ i ih => rw [nextv,ih]; simp [d,t]
  refine ⟨R,⟨fun _ => rfl,idle,along,inj,same⟩,fun S hs => ?_⟩
  funext v i
  by_cases hv : F.active z.val.val.1 v
  · induction i with
    | zero => exact hs.start v
    | succ i ih =>
      have e := hs.along v hv i
      rw [ih] at e
      exact (h.single (live v hv i)).unique e (along v hv i)
  exact (hs.idle v hv i).trans (idle v hv i).symm

end Paper5.Grove.Family
