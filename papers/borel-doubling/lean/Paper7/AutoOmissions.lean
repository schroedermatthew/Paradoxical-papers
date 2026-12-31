import Paper7.AutoRayMap

/-!
# Paper 7, §10.1. From a transversal to omissions

Shift forward on the nonnegative part of each two-sided orbit and fix its
complement. A transversal point cannot be hit by this map, since it would
either be preceded by a different representative or be periodic.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Auto
open Paper7.Ordering

variable {G I X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

theorem InfiniteOrbits.no_period {F : X ≃ᵐ X} (h : InfiniteOrbits F) (x : X)
    {n : ℕ} (hn : 0 < n) : F^[n] x ≠ x := by
  intro e
  have hp : Function.IsPeriodicPt F n x := e
  apply h x
  refine (Set.finite_range (fun i : Fin n => F^[i.val] x)).subset ?_
  rintro _ ⟨m,rfl⟩
  exact ⟨⟨m%n,Nat.mod_lt m hn⟩,hp.iterate_mod_apply m⟩

namespace Shift

variable (F : X ≃ᵐ X) (D : Set X)

def positive : Set X := ⋃ n : ℕ, F^[n] '' D

def shift (x : X) : X := if x ∈ positive F D then F x else x

theorem measurable_positive (h : MeasurableSet D) : MeasurableSet (positive F D) := by
  apply MeasurableSet.iUnion
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ', image_comp]
    exact F.measurableEmbedding.measurableSet_image' ih

theorem measurable_shift (h : MeasurableSet D) : Measurable (shift F D) :=
  Measurable.ite (measurable_positive F D h) F.measurable measurable_id

theorem starts {x : X} (hx : x ∈ D) : x ∈ positive F D :=
  Set.mem_iUnion.mpr ⟨0,x,hx,rfl⟩

theorem stays {x : X} (hx : x ∈ positive F D) : F x ∈ positive F D := by
  obtain ⟨n,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,y,hy,iterate_succ_apply' _ _ _⟩

theorem injective_shift : Injective (shift F D) := by
  intro x y he
  unfold shift at he
  split_ifs at he with hx hy hy
  · exact F.injective he
  · exact (hy (he ▸ stays F D hx)).elim
  · exact (hx (he.symm ▸ stays F D hy)).elim
  · exact he

theorem omits_section (hi : InfiniteOrbits F) (hd : Transversal F D) {x : X} (hx : x ∈ D) :
    x ∉ range (shift F D) := by
  rintro ⟨y,he⟩
  unfold shift at he
  split at he
  · rename_i hy
    obtain ⟨n,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    have h : F^[n+1] z = x := by rw [iterate_succ_apply',he]
    have hzx : z = x := (hd.2 x).unique ⟨hz,0,n+1,h.symm⟩ ⟨hx,Meet.refl x⟩
    exact hi.no_period z (Nat.succ_pos n) (h.trans hzx.symm)
  · rename_i hy
    exact hy (starts F D (he.symm ▸ hx))

end Shift

omit [MeasurableSpace X] in
theorem steps_orbit {s : I → G} {k : ℕ} {x y : X} (h : Steps (Generator s) k x y) :
    ∃ g : G, g • x = y := by
  induction h with
  | stay => exact ⟨1,one_smul _ _⟩
  | edge he =>
    obtain ⟨i,hi⟩ := he
    exact ⟨s i,hi⟩
  | rev _ ih =>
    obtain ⟨g,rfl⟩ := ih
    exact ⟨g⁻¹,inv_smul_smul _ _⟩
  | join _ _ _ ih ih' =>
    obtain ⟨g,rfl⟩ := ih
    obtain ⟨g',rfl⟩ := ih'
    exact ⟨g'*g,mul_smul _ _ _⟩

omit [MeasurableSpace X] in
theorem meet_orbit {s : I → G} {k : ℕ} {f : X → X}
    (hb : ∀ x, Steps (Generator s) k x (f x)) {x y : X} (h : Meet f x y) :
    ∃ g : G, g • x = y := by
  have hit (z : X) (m : ℕ) : ∃ g : G, g • z = f^[m] z := by
    induction m with
    | zero => exact ⟨1,one_smul _ _⟩
    | succ m ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨u,hu⟩ := steps_orbit (hb (f^[m] z))
      exact ⟨u*g,by rw [iterate_succ_apply',mul_smul,hg,hu]⟩
  obtain ⟨m,n,he⟩ := h
  obtain ⟨g,hg⟩ := hit x m
  obtain ⟨u,hu⟩ := hit y n
  exact ⟨u⁻¹*g,by rw [mul_smul,hg,he,← hu,inv_smul_smul]⟩

/-- §10.1, condition (3) implies (1) with the same displacement bound. -/
theorem omissions_of_transversal {s : I → G} {k : ℕ}
    (F : X ≃ᵐ X) (D : Set X) (hi : InfiniteOrbits F) (hd : Transversal F D)
    (hb : ∀ x, Steps (Generator s) k x (F x)) :
    ∃ f : X → X, Measurable f ∧ Injective f ∧ (∀ x, Steps (Generator s) k x (f x)) ∧
      ∀ x, ∃ g : G, g • x ∉ range f := by
  refine ⟨Shift.shift F D, Shift.measurable_shift F D hd.1, Shift.injective_shift F D, ?_, ?_⟩
  · intro x
    rw [Shift.shift]
    split
    · exact hb _
    · exact (Steps.stay _).weaken (Nat.zero_le _)
  · intro x
    obtain ⟨y,⟨hy,hxy⟩,_⟩ := hd.2 x
    obtain ⟨g,hg⟩ := meet_orbit hb hxy
    exact ⟨g,by rw [hg]; exact Shift.omits_section F D hi hd hy⟩

end Paper7.Auto

