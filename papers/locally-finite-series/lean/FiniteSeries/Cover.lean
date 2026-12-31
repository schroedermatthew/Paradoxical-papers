import FiniteSeries.Basic

/-! # §4.1. The first radius with an unchanged list of cells -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable (D : Balls G) (R : Part X)

theorem cells_mono (x : X) : Monotone (fun n => D.cells R n x) :=
  fun _ _ h => Finset.image_subset_image (D.mono h)

theorem cells_mem (s : ℕ) (x : X) : Quotient.mk R.toSetoid x ∈ D.cells R s x :=
  Finset.mem_image.mpr ⟨1,D.one s,by rw [one_smul]⟩

theorem cells_sub {x y : X} {s : ℕ} (h : D.Near s x y) (n : ℕ) :
    D.cells R n y ⊆ D.cells R (n+s) x := by
  obtain ⟨g,hg,rfl⟩ := h
  intro c hc
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨k*g,D.mul hk hg,by rw [mul_smul]⟩

def flat (a i : ℕ) (x : X) :=
  D.cells R ((i+1)*a) x ⊆ D.cells R (i*a) x

theorem exists_flat {a m : ℕ} (x : X) (h : (D.cells R (m*a) x).card ≤ m) :
    ∃ i : Fin m, D.flat R a i x := by
  by_contra! no
  have big (n : ℕ) (hn : n ≤ m) : n < (D.cells R (n*a) x).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨_,D.cells_mem R _ _⟩
    | succ n ih =>
      exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card
        ⟨D.cells_mono R x (Nat.mul_le_mul_right a (Nat.le_succ n)),no ⟨n,hn⟩⟩)
  exact (big m le_rfl).not_ge h

theorem measurable_flat [MeasurableConstSMul G X] (a i : ℕ) : Measurable (D.flat R a i) := by
  have eq : D.flat R a i = fun x => ∀ g : ↥(D.B ((i+1)*a)),
      ∃ t : ↥(D.B (i*a)), R.r (t.val • x) (g.val • x) := by
    funext x
    apply propext
    constructor
    · intro e g
      obtain ⟨t,ht,et⟩ := Finset.mem_image.mp (e (Finset.mem_image.mpr ⟨g.val,g.prop,rfl⟩))
      exact ⟨⟨_,ht⟩,Quotient.exact et⟩
    · intro h z hz
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨t,ht⟩ := h ⟨_,hg⟩
      exact Finset.mem_image.mpr ⟨_,t.prop,Quotient.sound ht⟩
  rw [eq]
  exact Measurable.forall fun g => Measurable.exists fun t =>
    R.test.comp ((measurable_const_smul t.val).prodMk (measurable_const_smul g.val))

/-- The common list of cells witnesses bounded a-components. -/
structure Cover (X : Type) [MulAction G X] [MeasurableSpace X] (m a : ℕ) where
  U : Fin m → X → Prop
  meas : ∀ i, Measurable (U i)
  total : ∀ x, ∃ i, U i x
  Z : Type
  label : Fin m → X → Z
  keep : ∀ i x y, U i x → U i y → D.Near a x y → label i x = label i y
  d : ℕ
  small : ∀ i x y, U i x → U i y → label i x = label i y → D.Near d x y

variable [MeasurableConstSMul G X]

/-- Consecutive lists stabilize somewhere before the overlap bound.
Adjacent points of the same piece have the same list. -/
theorem cover {m : ℕ} (o : D.Overlap X m) (a : ℕ) : Nonempty (D.Cover X m a) := by
  obtain ⟨P,d,hp,hcard⟩ := o (m*a)
  obtain ⟨f,b,hf,_⟩ := first_piece (m := m) (fun i => D.flat P a i)
    (fun i => D.measurable_flat P _ _) (fun x => D.exists_flat P x (hcard x))
  refine ⟨⟨fun i x => f x = i,b,fun _ => ⟨_,rfl⟩,Finset (Quotient P.toSetoid),
    fun i x => D.cells P (i.val*a) x,?_,2*m*a+d,?_⟩⟩
  · intro i x y hx hy e
    have sub (x y : X) (h : f x = i) (g : D.Near a x y) :
        D.cells P (i.val*a) y ⊆ D.cells P (i.val*a) x := by
      have flat := hf x
      rw [h] at flat
      apply Finset.Subset.trans _ flat
      rw [Nat.succ_mul]
      exact D.cells_sub P g _
    exact Finset.Subset.antisymm (sub y x hy e.symm) (sub x y hx e)
  · intro i x y _ _ eq
    have mem := D.cells_mem P (i.val*a) x
    rw [eq] at mem
    obtain ⟨g,hg,hg'⟩ := Finset.mem_image.mp mem
    have ne : D.Near (i.val*a) y (g • y) := ⟨g,hg,rfl⟩
    have l := Nat.mul_le_mul_right a i.isLt.le
    apply (ne.trans (hp _ _ (Quotient.exact hg'))).symm.mono
    rw [Nat.mul_assoc]
    omega
end Balls
end FiniteSeries
