import SparseErrors.Reverse

/-! # Arbitrary priority tests on actions fixing every point -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Accounting

namespace Priority

/-- If all labelings fail then the allowed denominator can be only one. -/
theorem escape {I : Type} [Fintype I] [Nonempty I] (F : I → Prop) (h : ℕ)
    (b : h * (Finset.univ.filter F).card ≤ Fintype.card I) : ∃ i, F i → h ≤ 1 := by
  by_cases e : ∃ i, ¬ F i
  · obtain ⟨i,hi⟩ := e
    exact ⟨i,fun v => (hi v).elim⟩
  have all : Finset.univ.filter F = Finset.univ := by
    ext i
    simp [show F i from not_not.mp fun hi => e ⟨i,hi⟩]
  rw [all,Finset.card_univ] at b
  exact ⟨Classical.arbitrary _,fun _ => Nat.le_of_mul_le_mul_right
    (b.trans_eq (one_mul _).symm) Fintype.card_pos⟩

/-- Nonvacuity for every group and every standard Borel space with trivial action.
Tests may read many independent slots at their single site. -/
theorem fixing_trivial [MeasurableEq X] (triv : ∀ (g : G) (x : X), g • x = x) :
    Fixing G X := by
  intro R one J h pos hh A ma F mf prob
  let P := Fin R.card → Fin J
  let d : Fin J := ⟨0,pos⟩
  let : Nonempty (Fin J) := ⟨d⟩
  let val (p : P) (i : ℕ) := if v : i < R.card then p ⟨i,v⟩ else d
  let ok (p : P) (x : X) := F x (fun t => val p t.val.2) → h ≤ 1
  have test (p) : Measurable (ok p) :=
    (mf (fun t => val p t.2) (fun i => (show Measurable (fun _ : X => (val p i).val) from measurable_const))).imp (show Measurable (fun _ : X => h ≤ 1) from measurable_const)
  have here (x z : X) (l : ℕ) : (z,l) ∈ keys R x ↔ z = x ∧ l < R.card := by
    rw [key_iff]
    simp only [count,triv]
    by_cases e : z = x
    · simp [e]
    simp [e,Ne.symm e]
  have ex (x : X) : ∃ i, ok i x := by
    obtain ⟨w,hw⟩ := escape (F x) h (prob x)
    let p : P := fun l => w ⟨(x,l.val),(here x x _).mpr ⟨rfl,l.prop⟩⟩
    have e : (fun t : ↥(keys R x) => val p t.val.2) = w := by
      funext t
      obtain ⟨⟨z,l⟩,m⟩ := t
      obtain ⟨rfl,hl⟩ := (here x z l).mp m
      simp [val,p,hl]
    refine ⟨p,?_⟩
    unfold ok
    rw [e]
    exact hw
  let : MeasurableSpace P := ⊤
  obtain ⟨f,mf',hf⟩ := first (fun i _ => i) (fun _ => measurable_const) ok test ex
  let u (t : X × ℕ) := val (f t.1) t.2
  have mu (i : ℕ) : Measurable fun x => (u (x,i)).val :=
    (show Measurable (fun p : P => (val p i).val) from fun _ _ => trivial).comp mf'
  let C := {x | x ∈ A ∧ F x (fun t => u t.val)}
  have mC : MeasurableSet C := ma.inter (mf u mu).setOf
  let p := fun x => if x ∈ C then (1 : ℝ) else 0
  have gp : Good p := Good.branch (p := fun x => x ∈ C) mC Good.one Good.zero
  have one' : 1 ∈ R⁻¹ * R :=
    Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨1,one,rfl⟩,1,one,inv_mul_cancel _⟩
  let W : Approximation X (R⁻¹ * R) := {
    rel := Eq
    eqv := ⟨Eq.refl,Eq.symm,Eq.trans⟩
    borel := (measurable_fst.eq measurable_snd).setOf
    moves := fun x y e => ⟨1,one',(one_smul G x).trans e⟩
    one := one'
    symm := by
      intro g hg
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨w,hw,rfl⟩ := Finset.mem_inv.mp ha
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨b,hb,rfl⟩,w,hw,by simp⟩ }
  refine ⟨u,mu,fun _ => p,fun _ => gp,fun _ x => ?_,fun x => ?_,fun _ => rfl,
    fun _ _ => ⟨W,fun _ => le_rfl⟩⟩
  · dsimp only [p]
    split <;> simp
  · by_cases e : x ∈ C
    · obtain ⟨i,hi,eq⟩ := hf x
      have yes : F x (fun t => u t.val) := e.2
      have a : (fun t : ↥(keys R x) => u t.val) = fun t => val i t.val.2 := by
        funext t
        have z := ((here x _ _).mp t.prop).1
        unfold u
        rw [z,eq]
      rw [a] at yes
      have h1 := Nat.le_antisymm (hi yes) hh
      simp [p,e,show x ∈ A from e.1,h1]
    simp only [p,ite_eq_right e]
    apply div_nonneg
    · split <;> simp
    exact Nat.cast_nonneg h

end Priority
end SparseErrors
