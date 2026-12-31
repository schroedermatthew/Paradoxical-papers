import Paper9.DirectLevels

/-! Section 5.1. The explicit binary exhaustion for a single Prüfer
group. The union over eligible levels covers both possible cases of the
largest constant level, including the value infinity. -/

open Set
namespace Paper9
namespace PrueferLevels

variable {G : Type} [CommGroup G] (T : PrueferLevels G)

def stage (n : ℕ) (x y : G → Bool) : Prop :=
  ∃ j, (j ≤ n ∨ T.flat x j) ∧ ∃ g ∈ T.H j, binaryShift g x = y

lemma cutoff_class {x : G → Bool} {j : ℕ} (hj : T.flat x j) (hu : ¬ T.flat x (j+1))
    (n : ℕ) (y : G → Bool) :
    T.stage n x y ↔ ∃ g ∈ T.H (max n j), binaryShift g x = y := by
  constructor
  · rintro ⟨i,hi,g,hg,e⟩
    refine ⟨g,T.mono ?_ hg,e⟩
    rcases hi with h|h
    · exact h.trans (le_max_left _ _)
    · have hle : i ≤ j := le_of_not_gt fun gt => hu (T.flat_mono gt h)
      exact hle.trans (le_max_right _ _)
  · intro h
    refine ⟨max n j,?_,h⟩
    rcases le_total n j with e|e
    · exact Or.inr (by rw [max_eq_right e]; exact hj)
    · exact Or.inl (max_le le_rfl e)

lemma constant_class {x : G → Bool} (hc : ∀ j, T.flat x j) (n : ℕ) (y : G → Bool) :
    T.stage n x y ↔ x = y := by
  constructor
  · rintro ⟨_,_,g,_,rfl⟩
    funext t
    let j := max (T.index t) (T.index (g⁻¹*t))
    exact hc j t (T.mono (le_max_left _ _) (T.mem_index _))
      _ (T.mono (le_max_right _ _) (T.mem_index _))
  · rintro rfl
    exact ⟨0,Or.inl (Nat.zero_le _),1,(T.H 0).one_mem,binaryShift_one _⟩

lemma finite_class (n : ℕ) (x : G → Bool) : {y | T.stage n x y}.Finite := by
  classical
  by_cases he : ∃ i, ¬ T.flat x i
  · have hn := Nat.find_spec he
    cases e : Nat.find he with
    | zero =>
      rw [e] at hn
      exact False.elim (hn (by simp [flat,H]))
    | succ j =>
      have hj : T.flat x j :=
        by_contra fun h => Nat.find_min he (by rw [e]; exact Nat.lt_succ_self j) h
      rw [e] at hn
      let m := max n j
      have hm : (T.H m : Set G).Finite := finite_coe_iff.mp (T.finite _)
      exact (hm.image fun g => binaryShift g x).subset fun y h =>
        (T.cutoff_class hj hn n y).mp h
  · push Not at he
    exact (finite_singleton x).subset fun y hy => ((T.constant_class he n y).mp hy).symm

/-- The stabilizer of a binary configuration. -/
def fixedBy (x : G → Bool) : Subgroup G where
  carrier := {g | binaryShift g x = x}
  one_mem' := binaryShift_one x
  mul_mem' := by
    intro g h (hg : binaryShift g x = x) (hh : binaryShift h x = x)
    change binaryShift (g*h) x = x
    rw [binaryShift_mul,hh,hg]
  inv_mem' := by
    intro g (hg : binaryShift g x = x)
    change binaryShift g⁻¹ x = x
    calc
      _ = binaryShift g⁻¹ (binaryShift g x) := by rw [hg]
      _ = x := by rw [← binaryShift_mul,inv_mul_cancel,binaryShift_one]

lemma flat_of_fixes {j : ℕ} {x : G → Bool} (h : T.H j ≤ fixedBy x) : T.flat x j := by
  have e (a : G) (ha : a ∈ T.H j) : x 1 = x a := by
    have he : binaryShift a x = x := h ha
    simpa only [binaryShift,inv_mul_cancel] using congrFun he a
  exact fun a ha b hb => (e a ha).symm.trans (e b hb)

/-- The G-clopen test, including the possibility that the same image
has a different witness from a strictly lower level. -/
theorem shift_test (n : ℕ) (x : G → Bool) (g : G) :
    T.stage n x (binaryShift g x) ↔ T.index g ≤ n ∨ T.flat x (T.index g) := by
  constructor
  · rintro ⟨j,hj,a,ha,e⟩
    rcases le_or_gt (T.index g) j with h|h
    · exact hj.imp (fun hj => h.trans hj) (T.flat_mono h)
    have hfix : a⁻¹*g ∈ fixedBy x := by
      change binaryShift (a⁻¹*g) x = x
      rw [binaryShift_mul,← e,← binaryShift_mul,inv_mul_cancel,binaryShift_one]
    exact Or.inr (T.flat_of_fixes (T.generates h ha hfix))
  · exact fun h => ⟨T.index g,h,g,T.mem_index g,rfl⟩

theorem stage_clopen (n : ℕ) (g : G) :
    IsClopen {x | T.stage n x (binaryShift g x)} := by
  simp_rw [T.shift_test]
  by_cases he : T.index g ≤ n
  · simp [he,isClopen_univ]
  · simpa only [he,false_or] using T.flat_clopen (T.index g)

lemma stage_symm {n : ℕ} {x y : G → Bool} (h : T.stage n x y) : T.stage n y x := by
  obtain ⟨j,hj,g,hg,rfl⟩ := h
  exact ⟨j,hj.imp_right (T.flat_shift hg),g⁻¹,(T.H j).inv_mem hg,
    by rw [← binaryShift_mul,inv_mul_cancel,binaryShift_one]⟩

lemma stage_trans {n : ℕ} {x y z : G → Bool} (e : T.stage n x y) (f : T.stage n y z) :
    T.stage n x z := by
  obtain ⟨i,hi,g,hg,rfl⟩ := e
  obtain ⟨j,hj,h,hh,rfl⟩ := f
  rcases le_total j i with le|le
  · exact ⟨i,hi,h*g,(T.H i).mul_mem (T.mono le hh) hg,binaryShift_mul _ _ _⟩
  · have hgj := T.mono le hg
    refine ⟨j,?_,h*g,(T.H j).mul_mem hh hgj,binaryShift_mul _ _ _⟩
    apply hj.imp_right
    intro hc
    simpa only [← binaryShift_mul,inv_mul_cancel,binaryShift_one] using
      T.flat_shift ((T.H j).inv_mem hgj) hc

theorem stage_properties (n : ℕ) : FiniteClopen binaryShift (T.stage n) where
  symm := fun _ _ h => T.stage_symm h
  trans := fun _ _ _ h e => T.stage_trans h e
  orbit := by
    rintro x y ⟨_,_,g,_,e⟩
    exact ⟨g,e⟩
  finite := T.finite_class n
  clopen := T.stage_clopen n

theorem exhaustion (T : PrueferLevels G) : Binary G := by
  refine ⟨T.stage,T.stage_properties,?_,?_⟩
  · rintro n x y ⟨j,hj,e⟩
    exact ⟨j,hj.imp_left Nat.le_succ_of_le,e⟩
  · intro x y
    constructor
    · rintro ⟨n,h⟩
      exact (T.stage_properties n).orbit h
    · rintro ⟨g,rfl⟩
      exact ⟨T.index g,(T.shift_test _ _ _).mpr (Or.inl le_rfl)⟩

end PrueferLevels

/-- Section 5.1, proved by the direct formula without Lemmas 10 or 11. -/
theorem IsPruefer.binary {G : Type} [CommGroup G] (h : IsPruefer G) : Binary G := by
  obtain ⟨p,hp,u,ord,root,cover⟩ := h
  exact PrueferLevels.exhaustion ⟨p,hp,u,ord,root,cover⟩

end Paper9
