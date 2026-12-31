import SparseErrors.Squares

/-! # §5.1. Transfer to the adjacent square below the horizontal axis -/

noncomputable section
namespace SparseErrors.Axis
open scoped Classical Pointwise
open Set Filter Topology

def region (b : Bool) : Set Plane := {x | b = true → x.2 ≤ 0}

def dest (b : Bool) (x : Plane) : Plane := if b = true ∧ x.2 = 0 then (x.1,-1) else x

def moves (n : ℕ) : Finset Move :=
  let D := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (D ×ˢ D).image Multiplicative.ofAdd

def potential (n r : ℕ) (y : Plane) :=
  rim n r y ∪ (side n y.1 ×ˢ ({0} : Finset ℤ))

theorem potential_card (n r y) : (potential n r y).card ≤ (4*r+1)*n := by
  unfold potential
  apply le_trans (Finset.card_union_le _ _)
  rw [Finset.card_product,side_card,Finset.card_singleton,Nat.mul_one,
    Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (rim_card _ _ _) le_rfl

variable {n : ℕ}

theorem dest_ok (hn : 0 < n) (b) (x : Plane) (hx : x ∈ region b) (y : Plane)
    (hy : y ∈ square n (dest b x)) : y ∈ region b ∧ y ∈ (moves n).image (· • x) := by
  obtain ⟨u,v⟩ := Finset.mem_product.mp hy
  obtain ⟨i,j⟩ := Finset.mem_product.mp (show dest b x ∈ square n (dest b x) from (eqv hn).refl _)
  constructor
  · intro hb
    have neg : (dest b x).2 < 0 := by
      have := hx hb
      unfold dest
      split
      · exact (by decide : (-1 : ℤ) < 0)
      · simp_all
        omega
    have pn : (0 : ℤ) < n := Nat.cast_pos.mpr hn
    have lt (a : ℤ) : a / n < 0 ↔ a < 0 := by rw [Int.ediv_lt_iff_lt_mul pn,zero_mul]
    exact ((lt _).mp (((side_iff hn _ _).mp v) ▸ (lt _).mpr neg)).le
  · refine Finset.mem_image.mpr ⟨Multiplicative.ofAdd (y-x),?_,sub_add_cancel _ _⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
    all_goals
      simp only [side,Finset.mem_Ico,Finset.mem_Icc,Prod.fst_sub,Prod.snd_sub] at *
      unfold dest at *
      split_ifs at * <;> omega

private theorem translate {Y : Type} {a b : DecidableEq Y} {s : Finset Move} {f : Move → Y}
    {y : Y} (h : y ∈ @Finset.image Move Y a f s) : y ∈ @Finset.image Move Y b f s := by
  cases Subsingleton.elim a b
  exact h

theorem level (T : Finset Move) (b : Bool) (h : ℕ) (ph : 0 < h)
    (hn : 0 < n) (w : h*(4*T.sup size+1) ≤ n) :
    ∃ m, BorelTransfer (moves n) (region b ∩ errors (grid n) T) (region b) h m := by
  let : MeasurableConstSMul Move Plane := ⟨fun _ => measurable_of_countable _⟩
  apply uniform_transfer (Set.Countable.measurableSet (Set.to_countable _)) Set.inter_subset_left
    _ _ ph (fun x => square n (dest b x)) (potential n (T.sup size)) (measurable_of_countable _)
  · exact fun _ _ => ⟨_,(eqv hn).refl _⟩
  intro x hx y hy
  obtain ⟨u,v⟩ := dest_ok hn b x hx.1 y hy
  refine ⟨u,translate v,?_,?_⟩
  · obtain ⟨g,hg,bad⟩ := hx.2
    unfold dest at hy
    split at hy
    · rename_i he
      have a := (Finset.mem_product.mp hy).1
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨(side_iff hn _ _).mpr ((side_iff hn _ _).mp a).symm,
          Finset.mem_singleton.mpr he.2⟩)
    exact Finset.mem_union_left _ (leaves_square _ _ _ _ g ((eqv hn).symm hy)
      (Finset.le_sup hg) (fun a => bad ((eqv hn).trans hy a)))
  rw [square_card]
  apply le_trans (Nat.mul_le_mul_left _ (potential_card _ _ _))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right n w

/-- Transfers at a sufficiently large dyadic stage, restricted to all
misses in the limiting four-class relation. -/
theorem example5 (T : Finset Move) (b : Bool) (h : ℕ) (ph : 0 < h) :
    ∃ i m, BorelTransfer (moves (2^i)) (region b ∩ errors same T) (region b) h m := by
  let i := h*(4*T.sup size+1)
  obtain ⟨m,t⟩ := level T b h ph (Nat.pow_pos (by decide : 0 < 2) (n := i))
    (Nat.lt_two_pow_self (n := i)).le
  refine ⟨i,_,t.restrict ?_ (Set.Countable.measurableSet (Set.to_countable _)) ph le_rfl⟩
  exact Set.inter_subset_inter_right _ (errors_mono
    (fun x y e => (dyadic.covers _ _).mpr ⟨i,e⟩) Finset.Subset.rfl)

end SparseErrors.Axis
