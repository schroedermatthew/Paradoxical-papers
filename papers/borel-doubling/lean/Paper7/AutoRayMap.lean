import Paper7.AutoOrder
import Paper7.OrderActions

/-!
# Paper 7, §10.1. From a ray to a two-sided orbit

Index the ray from zero. List the odd indices in decreasing order, then
zero, then the positive even indices in increasing order. The signed clock
increases by one under this successor. No move costs more than two ray steps.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Auto

variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}

/-- A Borel transversal for a Borel automorphism, using equality after
possibly different numbers of forward iterates as the orbit relation. -/
def Transversal (F : X ≃ᵐ X) (D : Set X) : Prop :=
  MeasurableSet D ∧ ∀ x, ∃! y, y ∈ D ∧ Meet F x y

/-- The precise infinite-orbit assertion. -/
def InfiniteOrbits (F : X ≃ᵐ X) : Prop :=
  ∀ x : X, (Set.range fun n : ℕ => F^[n] x).Infinite

namespace RayMap

variable (r : Lists.Rays R)

/-- At a root we use the point itself as a dummy predecessor. -/
def pred (x : X) : X := if h : x ∈ range r.next then h.choose else x

theorem pred_next (x : X) : pred r (r.next x) = x := by
  have h : r.next x ∈ range r.next := mem_range_self _
  rw [pred, dite_eq_left h]
  exact r.inj h.choose_spec

theorem pred_zero {x : X} (h : r.height x = 0) : pred r x = x := by
  have hn : x ∉ range r.next := by
    rintro ⟨y,rfl⟩
    rw [r.rise] at h
    omega
  rw [pred, dite_eq_right hn]

theorem next_pred {x : X} (h : r.height x ≠ 0) : r.next (pred r x) = x := by
  rw [pred, dite_eq_left (r.prev x h)]
  exact (r.prev x h).choose_spec

theorem pred_height (x : X) : r.height (pred r x) = r.height x - 1 := by
  by_cases h : r.height x = 0
  · rw [pred_zero r h,h]
  obtain ⟨y,rfl⟩ := r.prev x h
  rw [pred_next,r.rise,Nat.add_sub_cancel]

theorem pred_measurable [StandardBorelSpace X] : Measurable (pred r) := by
  intro A hA
  have h := r.borel.measurableEmbedding r.inj
  have e : (pred r) ⁻¹' A = r.next '' A ∪ (A \ range r.next) := by
    ext x
    by_cases hx : x ∈ range r.next
    · obtain ⟨y,rfl⟩ := hx
      rw [mem_preimage,pred_next]
      exact ⟨fun hy => Or.inl ⟨y,hy,rfl⟩,by
        rintro (⟨z,hz,he⟩|⟨_,hn⟩)
        · exact r.inj he ▸ hz
        · exact (hn (mem_range_self _)).elim⟩
    · rw [mem_preimage,pred,dite_eq_right hx]
      exact ⟨fun hy => Or.inr ⟨hy,hx⟩,by
        rintro (⟨z,_,he⟩|⟨hy,_⟩)
        · exact (hx ⟨z,he⟩).elim
        · exact hy⟩
  rw [e]
  exact (h.measurableSet_image' hA).union (hA.diff h.measurableSet_range)

def forward (x : X) : X :=
  if r.height x % 2 = 0 then r.next (r.next x) else pred r (pred r x)

def backward (x : X) : X :=
  if r.height x % 2 ≠ 0 then r.next (r.next x)
  else if r.height x = 0 then r.next x else pred r (pred r x)

theorem back_forward (x : X) : backward r (forward r x) = x := by
  unfold forward
  split
  · rename_i he
    rw [backward,r.rise,r.rise,ite_eq_right (by omega),ite_eq_right (by omega),pred_next,pred_next]
  · rename_i ho
    by_cases h : r.height x = 1
    · have hh : r.height (pred r x) = 0 := by rw [pred_height,h]
      rw [pred_zero r hh,backward,hh,ite_eq_right (by decide),ite_eq_left rfl]
      exact next_pred r (by omega)
    · rw [backward,pred_height,pred_height,ite_eq_left (by omega),
        next_pred r (x := pred r x) (by rw [pred_height]; omega),next_pred r (by omega)]

theorem forward_back (x : X) : forward r (backward r x) = x := by
  unfold backward
  split
  · rename_i ho
    rw [forward,r.rise,r.rise,ite_eq_right (by omega),pred_next,pred_next]
  · rename_i he
    split
    · rename_i h
      rw [forward,r.rise,h,ite_eq_right (by decide),pred_next,pred_zero r h]
    · rename_i h
      rw [forward,pred_height,pred_height,ite_eq_left (by omega),
        next_pred r (x := pred r x) (by rw [pred_height]; omega),next_pred r h]

def auto [StandardBorelSpace X] : X ≃ᵐ X where
  toFun := forward r
  invFun := backward r
  left_inv := back_forward r
  right_inv := forward_back r
  measurable_toFun := Measurable.ite
    (r.measurable_height (Set.to_countable {n | n % 2 = 0}).measurableSet)
    (r.borel.comp r.borel) ((pred_measurable r).comp (pred_measurable r))
  measurable_invFun := Measurable.ite
    (r.measurable_height (Set.to_countable {n | n % 2 ≠ 0}).measurableSet)
    (r.borel.comp r.borel)
    (Measurable.ite (r.measurable_height (MeasurableSet.singleton 0)) r.borel
      ((pred_measurable r).comp (pred_measurable r)))

def clock (x : X) : ℤ :=
  if r.height x % 2 = 0 then (r.height x : ℤ) / 2 else -(((r.height x : ℤ) + 1) / 2)

theorem tick (x : X) : clock r (forward r x) = clock r x + 1 := by
  unfold forward clock
  split
  · rw [r.rise,r.rise]
    split_ifs <;> omega
  · rw [pred_height,pred_height]
    split_ifs <;> omega

theorem ticks (x : X) (n : ℕ) : clock r ((forward r)^[n] x) = clock r x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',tick,ih]; omega

theorem infinite [StandardBorelSpace X] : InfiniteOrbits (auto r) := by
  intro x
  apply Set.infinite_range_of_injective
  intro m n h
  have e := congrArg (clock r) h
  change clock r ((forward r)^[m] x) = clock r ((forward r)^[n] x) at e
  rw [ticks,ticks] at e
  omega

theorem reaches_zero (x : X) : ∃ y, r.height y = 0 ∧ Meet (forward r) x y := by
  induction x using WellFounded.induction (measure r.height).wf with
  | h x ih =>
    by_cases he : r.height x = 0
    · exact ⟨x,he,Meet.refl _⟩
    by_cases h : r.height x % 2 = 0
    · have hlt : r.height (backward r x) < r.height x := by
        rw [backward,ite_eq_right (by omega),ite_eq_right he,pred_height,pred_height]
        omega
      obtain ⟨y,hy,hxy⟩ := ih _ hlt
      have hm : Meet (forward r) (backward r x) x := ⟨1,0,forward_back r x⟩
      exact ⟨y,hy,hm.symm.trans hxy⟩
    · have hlt : r.height (forward r x) < r.height x := by
        rw [forward,ite_eq_right h,pred_height,pred_height]
        omega
      obtain ⟨y,hy,hxy⟩ := ih _ hlt
      exact ⟨y,hy,(Meet.edge x).trans hxy⟩

/-- Each two-sided orbit has precisely one original ray root. -/
theorem transversal [StandardBorelSpace X] : Transversal (auto r) {x | r.height x = 0} := by
  refine ⟨r.measurable_height (MeasurableSet.singleton 0),fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := reaches_zero r x
  refine ⟨y,⟨hy,hxy⟩,?_⟩
  rintro z ⟨hz,hxz⟩
  change r.height z = 0 at hz
  have h : Meet (forward r) z y := hxz.symm.trans hxy
  obtain ⟨m,n,h⟩ := h
  have ht := congrArg (clock r) h
  rw [ticks,ticks] at ht
  have he : m = n := by simpa [clock,hz,hy] using ht
  subst n
  exact ((auto r).injective.iterate m) h

end RayMap

open Paper7.Ordering

/-- §10.1, condition (2) implies (3) with a factor two in displacement. -/
theorem transversal_of_rays [StandardBorelSpace X] {k : ℕ}
    (r : Lists.Rays (Steps R k)) :
    ∃ (F : X ≃ᵐ X) (D : Set X), InfiniteOrbits F ∧ Transversal F D ∧
      ∀ x, Steps R (2*k) x (F x) := by
  refine ⟨RayMap.auto r,_,RayMap.infinite r,RayMap.transversal r,fun x => ?_⟩
  have hp (y) : Steps R k y (RayMap.pred r y) := by
    by_cases h : r.height y = 0
    · rw [RayMap.pred_zero r h]
      exact (Steps.stay _).weaken (Nat.zero_le _)
    have h' := (r.step (RayMap.pred r y)).rev
    rwa [RayMap.next_pred r h] at h'
  change Steps R _ x (RayMap.forward r x)
  rw [RayMap.forward]
  split
  · exact (r.step x).join (r.step _) (by omega)
  · exact (hp x).join (hp _) (by omega)

end Paper7.Auto

