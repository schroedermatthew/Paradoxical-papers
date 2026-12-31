import ExceptionalSets.Layer

/-! §4.2. At a scale change remember each of the two families of prefix maps.
Reversal stays within the same residue ball. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {c i : ℕ}

def Mark (s k : ℕ) (D : ℤ_[p] → ℤ_[p] → Prop) :=
  ∃ u : Bool × Fin k → ℤ_[p] → ℤ_[p], (∀ j, Isometry (u j)) ∧
    ∀ x y, D x y → ∃ j, y ∈ ball s (u j x)

theorem Layer.protect (L : Layer T β c i D) :
    ∃ E, Layer T β c i E ∧ (∀ x y, E x y → D x y) ∧ Mark (stage c i) (budget p c i) E := by
  obtain ⟨st,d,f,nz,vd,h,⟨ha,u,hu,pw⟩,⟨hb,v,hv,pt⟩⟩ := L
  let U : Bool × Fin (budget p c i) → ℤ_[p] → ℤ_[p] :=
    fun j => if j.1 then u j.2 else v j.2
  have met (j) : Isometry (U j) := by
    unfold U
    split
    · exact hu _
    · exact hv _
  let E := fun x y => D x y ∧ ∃ j, y ∈ ball (stage c i) (U j x)
  refine ⟨E,⟨?_,d,f,nz,vd,h,⟨ha,u,hu,?_⟩,⟨hb,v,hv,?_⟩⟩,
    fun _ _ e => e.1,U,met,fun _ _ e => e.2⟩
  · rintro x y z near ⟨a,j,b⟩
    rw [same_ball ((metric_ball (met j)).mpr near)] at b
    exact ⟨st near a,j,b⟩
  · intro x
    obtain ⟨w,a,inj,ok,e⟩ := pw x
    refine ⟨w,a,inj,ok,fun y hy => ⟨(e y hy).1,fun j hj => ?_⟩⟩
    obtain ⟨b,t,q⟩ := (e y hy).2 j hj
    exact ⟨b,⟨t,(true,⟨_,b⟩),by rw [q]; exact rfl⟩,q⟩
  · intro x
    obtain ⟨w,a,inj,ok,e⟩ := pt x
    refine ⟨w,a,inj,ok,fun y hy => ⟨(e y hy).1,fun j hj => ?_⟩⟩
    obtain ⟨b,t,q⟩ := (e y hy).2 j hj
    exact ⟨b,⟨t,(false,⟨_,b⟩),by rw [q]; exact rfl⟩,q⟩

theorem Move.base (j : Bool) (met : Isometry (T j)) :
    Move T (Program.free p) 0 (fun _ _ => True) (T j) 2 := by
  refine ⟨met,fun i => if i = 0 then id else T j,fun i => ?_,fun x => ?_⟩
  · dsimp only
    split
    · exact isometry_id
    · exact met
  refine ⟨Path.single j met,id,injOn_id _,fun _ _ => trivial,fun y _ => ⟨rfl,fun i hi => ?_⟩⟩
  refine ⟨Nat.lt_succ_of_le hi,trivial,?_⟩
  simp only [Path.single,id_eq]
  split <;> rfl

theorem first_layer (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (c : ℕ) :
    Layer (normalized u β b) β c 0 (fun _ _ => True) := by
  have a := Move.base (T := normalized u β b) false (affine_iso 1 u.val)
  have t := Move.base (T := normalized u β b) true (affine_iso β b)
  have le : 2 ≤ budget p c 0 := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  have v : u.val.valuation = 0 := by
    by_contra h
    have dv := dvd_prec u.ne_zero (show 1 ≤ u.val.valuation by omega)
    rw [pow_one,← PadicInt.norm_lt_one_iff_dvd,PadicInt.norm_units] at dv
    exact lt_irrefl _ dv
  refine ⟨fun _ _ _ _ _ => trivial,u.val,affine β b,u.ne_zero,v,⟨?_,?_⟩,?_,t.weaken le⟩
  · intro x
    rw [residue,stage,pow_zero]
    exact one_dvd _
  · intro x y _
    simp [affine,mul_sub]
  · have eq : (fun x => x+u.val) = ⇑(normalized u β b false) := by
      funext x; simp [normalized,affine]
    rw [eq]; exact a.weaken le

end ExceptionalSets
