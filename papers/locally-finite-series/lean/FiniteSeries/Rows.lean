import FiniteSeries.Fast

/-! # §6.2. The row calculation for arbitrary finite images of the reflection layer -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Rows
open Paint DihedralGroup

variable {Q : Type} [Group Q] {π : G →* Q}
    {L : Subgroup G} [L.Normal]

def move (t : G) (j : ℤ) (x : L) : L :=
  ⟨_,Subgroup.Normal.conj_mem _ x.property (t^j)⟩

theorem add (t : G) (i j : ℤ) (x : L) : move t i (move t j x) = move t (i+j) x := by
  apply Subtype.ext
  simp only [move,zpow_add]
  group

def delta (t : G) (m : ℕ) (x : L) := move t m x * x⁻¹

theorem difference (t : G) (i : ℤ) (m : ℕ) (x : L) :
    move t i (delta t m x) = move t (i+m) x * (move t i x)⁻¹ := by
  rw [← add]
  apply Subtype.ext
  simp only [delta,move,Subgroup.coe_mul,Subgroup.coe_inv]
  group

/-- Orientation at site n in row 2n. Here sr(-1) is r s. -/
structure Sites (t : G) (a b : L) where
  p : ℕ → ℕ
  large : ∀ n, 0 < n → 4*n^2 < logStar (p n)
  e : ∀ n, L →* DihedralGroup (p n)
  left : ∀ n, 0 < n → ∀ z : ℤ, e n (move t z a) = if z = n then sr 0 else 1
  right : ∀ n, 0 < n → ∀ z : ℤ, e n (move t z b) = if z = -↑n then sr (-1) else 1

variable {t : G} {a b : L}

theorem from_sites (s : Sites t a b) (x y : L)
    (u : ∀ n, 0 < n → s.e n (move t n x) = sr 0)
    (v : ∀ n, 0 < n → s.e n (move t (-↑n) y) = sr (-1)) :
    Fast t x.val y.val := by
  intro n hn H f l r
  have h : (move t n x).val ∈ H := by simpa [move,Forward] using l
  have k : (move t (-↑n) y).val ∈ H := by simpa [move,Forward] using r
  exact (s.large n hn).trans_le (star_mono (site L H f (s.e n) _ _ h k (u n hn) (v n hn)))

theorem direct (s : Sites t a b) : Fast t a.val b.val :=
  from_sites s a b (fun n h => by rw [s.left n h,ite_eq_left rfl])
    (fun n h => by rw [s.right n h,ite_eq_left rfl])

theorem translated (s : Sites t a b) (m : ℕ) (p : 0 < m) :
    Fast t (delta t m a).val (delta t m b).val := by
  apply from_sites s
  · intro n h
    rw [difference,map_mul,map_inv,s.left n h,s.left n h,ite_eq_left rfl,
      ite_eq_right (by omega)]
    simp
  intro n h
  rw [difference,map_mul,map_inv,s.right n h,s.right n h,ite_eq_left rfl,
    ite_eq_right (by omega)]
  simp

theorem kill {x : L} {i j : ℕ}
    (e : π (move t i x).val = π (move t j x).val) (l : i ≤ j) :
    (delta t (j-i) x).val ∈ π.ker := by
  unfold delta
  rw [Subgroup.coe_mul,Subgroup.coe_inv,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  have eq : move t (↑i) (move t (↑(j-i)) x) = move t (↑j) x := by
    rw [add,show (i : ℤ) + ↑(j-i) = j by omega]
  rw [← eq] at e
  change π (t^(i : ℤ)*x.val*(t^(i : ℤ))⁻¹) =
    π (t^(i : ℤ)*(move t (↑(j-i)) x).val*(t^(i : ℤ))⁻¹) at e
  simp only [map_mul,map_inv,mul_left_inj,mul_right_inj] at e
  exact e.symm

/-- No restriction on the alternative locally finite kernel is
needed except finiteness of the image of the reflection layer. -/
theorem obstruction (s : Sites t a b) (loc : LocallyFinite π)
    (f : (π '' (↑L : Set G)).Finite) : ¬ Slow ⊥ π.ker := by
  have := f.to_subtype
  let g (n : ℕ) (x : L) : ↥(π '' (↑L : Set G)) :=
    ⟨_,Set.mem_image_of_mem _ (move t n x).property⟩
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (g n a,g n b))
  have aux (i j : ℕ) (l : i < j) (e : (g i a,g i b) = (g j a,g j b)) :
      ¬ Slow ⊥ π.ker := by
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact fast_slow loc (kill (t := t) (x := a) (congrArg Subtype.val p) l.le)
      (kill (t := t) (x := b) (congrArg Subtype.val q) l.le) (translated s _ (by omega))
  rcases lt_or_gt_of_ne ne with l|l
  · exact aux i j l h
  exact aux j i l h.symm

#print axioms direct
#print axioms obstruction

end Rows
end FiniteSeries
