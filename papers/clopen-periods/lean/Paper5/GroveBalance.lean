import Paper5.GrovePin

/-! # Vertex equations in the stopped forest

The sum of outgoing bits less incoming bits equals the rank, plus
one exactly when the vertex is an active stop.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
open Finset

variable (F : Family Γ X L)

def r (x : X) (v : W) : ℤ :=
  if F.active x v then (((F.nbr v).filter (F.edge x v)).card : ℤ) - 1 else 0

theorem rank_sum (x : X) (v : W) : F.r x v =
    (∑ w ∈ F.nbr v, if F.edge x v w then (1 : ℤ) else 0) -
    (if F.active x v then 1 else 0) := by
  rw [← Finset.sum_filter]
  by_cases h : F.active x v
  · simp [r,h]
  have e : (F.nbr v).filter (F.edge x v) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun w _ hw => h ⟨w,hw⟩
  simp [r,h,e]

def rank (v : W) : C(X,ℤ) where
  toFun x := F.r x v
  continuous_toFun := by
    have e : (fun x => F.r x v) = ⇑((∑ w ∈ F.nbr v, charFn ⟨_,F.cl v w⟩) -
        charFn ⟨_,F.cl_active v⟩) := by
      funext x
      rw [F.rank_sum,sub_apply,sum_apply]
      simp only [charFn_apply]
      rfl
    rw [e]
    exact ContinuousMap.continuous _

theorem rank_apply (x : X) (v : W) : F.rank v x = F.r x v := rfl

theorem incident_bit (z : F.Stopped) (v w : W) :
    F.bit (v,w) z - F.bit (w,v) z =
      (if F.edge z.val.1 v w then (1 : ℤ) else 0) -
      (if z.val.2 v = some w then 1 else 0) := by
  rw [F.bit_apply,F.bit_apply]
  dsimp only
  by_cases h : F.edge z.val.1 v w
  · by_cases e : z.val.2 v = some w <;> simp [h,e,F.asymm h]
  by_cases h' : F.edge z.val.1 w v
  · have he := (z.property v).2 w (.inr h')
    simp [h,h',he]
  have e : z.val.2 v ≠ some w := fun t => ((z.property _).1 w t).elim h h'
  simp [h,h',e]

theorem balance (z : F.Stopped) (v : W) (U : Finset W) (hu : F.nbr v ⊆ U) :
    ∑ w ∈ U, (F.bit (v,w) z - F.bit (w,v) z) =
      F.r z.val.1 v + if v ∈ F.stops z then 1 else 0 := by
  simp_rw [F.incident_bit]
  rw [sum_sub_distrib,F.rank_sum]
  have eq : (∑ w ∈ F.nbr v, if F.edge z.val.1 v w then (1 : ℤ) else 0) =
      ∑ w ∈ U, if F.edge z.val.1 v w then (1 : ℤ) else 0 :=
    sum_subset hu fun w _ hn => ite_eq_right (fun h => hn (F.bound (.inl h)))
  rw [eq]
  cases e : z.val.2 v with
  | none => by_cases ha : F.active z.val.1 v <;> simp [stops,e,ha]
  | some w =>
    have h := (z.property v).1 _ e
    have hw := hu (F.bound h)
    simp [stops,e,F.adj_active h,hw]

end Paper5.Grove.Family
