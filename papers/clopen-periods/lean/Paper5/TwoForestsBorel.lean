import Paper5.TwoForestsProp
import Paper5.Vertex

/-!
# Equivariant Borel selection in the two forests (§8.4)

A bit at a vertex records the bit of its unique incoming edge, or zero
at a source. Thus each outgoing bit is read at the head of the edge.
-/

noncomputable section
namespace Paper5.Arrows
open Classical TopologicalSpace Filter Topology

variable {Γ X V C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [MulAction Γ V] {n k : ℕ}

namespace Net

variable (D : Net Γ X V C)

def reset (x : X) (v : V) : Bool := if Critical (D.edge x) v then true else false

theorem reset_ok (x : X) : Permitted (D.edge x) (D.reset x) := by
  intro s hs he
  have hi : Inside (D.edge x) s := fun v hv => ⟨_, he v hv⟩
  have hn (v) (hv : v ∈ s) : ¬Critical (D.edge x) v := by
    intro hc
    obtain ⟨c,h⟩ := he v hv
    rw [reset,ite_eq_left hc] at h
    exact Critical.excludes (D.inj x) hc hi h
  obtain ⟨v,hv⟩ := hs
  apply hn _ hv
  refine ⟨s,hv,fun w hw => ?_⟩
  simpa only [reset,ite_eq_right (hn w hw)] using he w hw

def select (x : X) : D.Choices := ⟨(x,D.reset x),D.reset_ok x⟩

theorem select_eqv (g : Γ) (x : X) : D.select (g • x) = g • D.select x := by
  have shift (g : Γ) (x : X) (v : V) (h : Critical (D.edge x) v) :
      Critical (D.edge (g • x)) (g • v) := by
    obtain ⟨s,hv,he⟩ := h
    exact ⟨s.image (g • ·), Finset.mem_image_of_mem _ hv,
      (D.cycle_iff g x (fun _ => false) s).mpr he⟩
  apply Subtype.ext
  refine Prod.ext rfl (funext fun v => ?_)
  change D.reset (g • x) v = D.reset x (g⁻¹ • v)
  have e : Critical (D.edge (g • x)) v ↔ Critical (D.edge x) (g⁻¹ • v) :=
    ⟨fun h => by simpa using shift g⁻¹ _ _ h,fun h => by simpa using shift g _ _ h⟩
  simp only [reset,e]

theorem select_measurable [Finite C] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Measurable D.select := by
  apply Measurable.subtype_mk
  refine measurable_id.prodMk (Measurable.of_eval fun v => ?_)
  have h : IsOpen {x | Critical (D.edge x) v} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨s,hv,he⟩
    filter_upwards [D.edgeNear x s] with y hy
    exact ⟨s,hv,fun w hw => (he w hw).imp fun c hc => by rw [hy _ hw]; exact hc⟩
  exact Measurable.ite h.measurableSet measurable_const measurable_const

end Net

namespace Family
variable (A : Family Γ X n k)
local notation "W" => Site Γ (Levels n)

def ray : ℕ → X → W → Prop
  | 0,x,v => ¬∃ w c, A.edge x w c = v
  | m+1,x,v => ∃ w, ray m x w ∧ A.edge x w 0 = v

def onRay (x : X) (v : W) := ∃ m, A.ray m x v

def bits (x : X) (v : W) : Bool := if A.onRay x v then false else true

theorem bits_eqv (g : Γ) (x : X) (v : W) : A.bits (g • x) (g • v) = A.bits x v := by
  have shift (g : Γ) (x : X) (m : ℕ) (v : W) : A.ray m x v → A.ray m (g • x) (g • v) := by
    induction m generalizing v with
    | zero =>
      rw [ray,ray]
      rintro h ⟨w,c,e⟩
      exact h ⟨g⁻¹ • w,c,by simpa [← A.eqv] using congrArg (g⁻¹ • ·) e⟩
    | succ m ih =>
      rw [ray,ray]
      rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,ih w hw,A.eqv _ _ _ _⟩
  have h : A.onRay (g • x) (g • v) ↔ A.onRay x v := by
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨m,by simpa using shift g⁻¹ _ m _ hm⟩
    · rintro ⟨m,hm⟩
      exact ⟨m,shift g x m v hm⟩
  simp only [bits,h]

theorem bits_measurable [Countable Γ] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Measurable A.bits := by
  have h (v w : W) (c) : MeasurableSet {x | A.edge x w c = v} :=
    ((A.lc w c).isOpen_fiber v).measurableSet
  have hr (m : ℕ) (v : W) : MeasurableSet {x | A.ray m x v} := by
    induction m generalizing v with
    | zero =>
      simp only [ray]
      change MeasurableSet {x | ∃ w c, A.edge x w c = v}ᶜ
      simp only [Set.ofPred_exists]
      exact (MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun c => h v w c).compl
    | succ m ih =>
      simp only [ray,Set.ofPred_exists,Set.ofPred_and]
      exact MeasurableSet.iUnion fun w => (ih w).inter (h v w _)
  refine Measurable.of_eval fun v => ?_
  have hm : MeasurableSet {x | A.onRay x v} := by
    simp only [onRay,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun m => hr m v
  exact Measurable.ite hm measurable_const measurable_const

def Valid (x : X) (b : W → Bool) : Prop :=
  (∀ v, b v = true → ∃ w c, A.edge x w c = v) ∧
  ∀ v, (∑ c, ((b (A.edge x v c)).toNat : ℤ)) - (b v).toNat = k

theorem bits_valid (x : X) : A.Valid x (A.bits x) := by
  constructor
  · intro v hv
    by_contra hn
    have h : A.onRay x v := ⟨0,by rw [ray]; exact hn⟩
    simp [bits,h] at hv
  intro v
  have h (c) : A.onRay x (A.edge x v c) ↔ A.onRay x v ∧ c = 0 := by
    constructor
    · rintro ⟨m,hm⟩
      cases m with
      | zero => rw [ray] at hm; exact (hm ⟨v,c,rfl⟩).elim
      | succ m =>
        rw [ray] at hm
        obtain ⟨w,hw,e⟩ := hm
        obtain ⟨rfl,rfl⟩ := A.inj _ _ _ _ _ e
        exact ⟨⟨m,hw⟩,rfl⟩
    · rintro ⟨⟨m,hm⟩,rfl⟩
      exact ⟨m+1,by rw [ray]; exact ⟨v,hm,rfl⟩⟩
  by_cases hv : A.onRay x v
  · have e (c : Fin (k+1)) : ((A.bits x (A.edge x v c)).toNat : ℤ) =
        1 - (if c = 0 then 1 else 0) := by
      by_cases hc : c = 0 <;> simp [bits,h,hv,hc]
    simp [e,Finset.sum_sub_distrib,show A.bits x v = false by simp [bits,hv]]
  · simp [bits,h,hv]

end Family
end Paper5.Arrows
