import LampDimension.HorizontalMarkers

/-! # §4.3. A fixed finite palette for horizontal boxes, allowing stabilizers -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli

def step (a : ℕ) := 6*a+1
def reach (a : ℕ) := 4*step a
def limit (a : ℕ) := 2*a+reach a

abbrev Shade (m : ℕ) := Band m → ↥(Icc (-4:ℤ) 4)
abbrev palette (m : ℕ) := Fin (Fintype.card (Shade m))

private theorem div_bounds (a : ℕ) (x : ℤ) (h : |x| ≤ reach a) :
    x / (step a:ℤ) ∈ Icc (-4:ℤ) 4 := by
  have p : 0 < (step a:ℤ) := by unfold step;omega
  have b := abs_le.mp h
  rw [reach,Nat.cast_mul] at b
  norm_num at b
  rw [mem_Icc]
  constructor
  · exact (Int.le_ediv_iff_mul_le p).mpr (by omega)
  have q : x / (step a:ℤ) < 5 := (Int.ediv_lt_iff_lt_mul p).mpr (by omega)
  omega

private theorem div_gap {a x y : ℤ} (p : 0 < a) (h : x/a = y/a) : |x-y| ≤ a := by
  have a1 := Int.emod_add_mul_ediv x a
  have a2 := Int.emod_add_mul_ediv y a
  rw [h] at a1
  have := Int.emod_nonneg x p.ne'
  have := Int.emod_nonneg y p.ne'
  have := Int.emod_lt_of_pos x p
  have := Int.emod_lt_of_pos y p
  rw [abs_le]
  omega

def Fits (a : ℕ) {m : ℕ} (i : palette m) (g : W) :=
  ∀ j : Band m, g.lamps j.val / (step a:ℤ) =
    ((Fintype.equivFin (Shade m)).symm i j).val

theorem tagged {m a : ℕ} {g : W} (h : g ∈ box m (reach a)) :
    ∃ i : palette m, Fits a i g := by
  let f : Shade m := fun j => ⟨_,div_bounds a _ ((mem_box_iff.mp h).2.2 j.val)⟩
  exact ⟨Fintype.equivFin _ f,fun j => by rw [Equiv.symm_apply_apply]⟩

private theorem transfer {m a : ℕ} {i : palette m} {g h z : W}
    (g0 : g ∈ box m (reach a)) (h0 : h ∈ box m (reach a)) (z0 : z ∈ box m (6*a))
    (gi : Fits a i g) (hi : Fits a i h) :
    h*z*g⁻¹ ∈ box m (reach a) := by
  have b := mem_box_iff.mp (mul (mul h0 z0) (inv g0))
  refine mem_box_iff.mpr ⟨b.1,b.2.1,fun j => ?_⟩
  by_cases w : j ∈ Icc (-(m:ℤ)) m
  swap
  · rw [mem_Icc] at w
    rw [b.2.1 j (by omega),abs_zero]
    positivity
  have e : h.lamps j / (step a:ℤ) = g.lamps j / (step a:ℤ) :=
    (hi ⟨j,w⟩).trans (gi ⟨j,w⟩).symm
  have c := abs_le.mp (div_gap (by unfold step;omega) e)
  have d := abs_le.mp ((mem_box_iff.mp z0).2.2 j)
  have ht := (mem_box_iff.mp h0).1
  have zt := (mem_box_iff.mp z0).1
  have gt := (mem_box_iff.mp g0).1
  have v : (g⁻¹).lamps = -g.lamps := by
    change -translate ((1:ℤ)*(-g.height)) g.lamps = _
    simp [gt]
  simp only [mul_lamps,mul_height,ht,zt,add_zero,mul_zero,translate_zero,v,
    add_apply,neg_apply]
  rw [abs_le]
  unfold reach step at *
  omega

variable {X : Type} [MulAction W X] [MeasurableSpace X]

structure Patch (m a : ℕ) (X : Type) [MulAction W X] [MeasurableSpace X] where
  A : Set X
  borel : MeasurableSet A
  p : X → X
  mp : Measurable p
  close : ∀ x ∈ A, Near m (reach a) x (p x)
  same : ∀ x ∈ A, ∀ y ∈ A, Near m (6*a) x y → p x = p y

theorem cover [MeasurableConstSMul W X] [StandardBorelSpace X] (m a : ℕ) :
    ∃ P : palette m → Patch m a X, ∀ x, ∃ i, x ∈ (P i).A := by
  obtain ⟨D,b,near,sep⟩ := markers (X := X) m (reach a)
  let S (i : palette m) := (box m (reach a)).filter (Fits a i)
  let A (i) := {x | ∃ g ∈ S i, g • x ∈ D}
  choose p test ok using fun i => choose_near (S i) b
  have borel (i) : MeasurableSet (A i) := (Measurable.exists fun g : W =>
    measurable_const.and (b.mem.comp (measurable_const_smul g))).setOf
  have close (i) (x : X) (h : x ∈ A i) : Near m (reach a) x (p i x) := by
    obtain ⟨g,hg,e⟩ := (ok i x h).2
    exact ⟨_,(mem_filter.mp hg).1,e⟩
  have same (i) (x) (hx : x ∈ A i) (y) (hy : y ∈ A i) (e : Near m (6*a) x y) :
      p i x = p i y := by
    obtain ⟨g,hg,eg⟩ := (ok i x hx).2
    obtain ⟨h,hh,eh⟩ := (ok i y hy).2
    obtain ⟨z,hz,ez⟩ := e
    obtain ⟨g0,gi⟩ := mem_filter.mp hg
    obtain ⟨h0,hi⟩ := mem_filter.mp hh
    refine sep _ (ok i x hx).1 _ (ok i y hy).1 ⟨_,transfer g0 h0 hz gi hi,?_⟩
    rw [← eg,← eh,mul_smul,inv_smul_smul,mul_smul,ez]
  refine ⟨fun i => ⟨A i,borel i,p i,test i,close i,same i⟩,fun x => ?_⟩
  obtain ⟨g,hg,v⟩ := near x
  obtain ⟨i,hi⟩ := tagged hg
  exact ⟨i,g,mem_filter.mpr ⟨hg,hi⟩,v⟩

end LampDimension.Horizontal
