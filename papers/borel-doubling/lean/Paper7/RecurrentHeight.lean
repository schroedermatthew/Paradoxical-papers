import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Paper7.RecurrentLevels

/-! # Paper 7 §5.3. Absolute height on a signed tree

Height is defined on the vertices of the Cayley tree, not on points
of the shift orbit. It is therefore meaningful even when a configuration
has a stabilizer. The weighted path bound yields the target height gap
needed in §7.2.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n i j : ℕ}

abbrev Z (n : ℕ) := Space n (plan n)

def delta (x : Z n) (v : Γ) (a : Slot) : ℤ :=
  let i := level n a
  if a ∈ (x.val (v,i)).out then ((plan n i).height : ℤ)
  else if rev a ∈ (x.val (v,i)).inc then -(↑(plan n i).height : ℤ) else 0

@[simp] theorem rev_rev (a : Slot) : rev (rev a) = a := by simp [rev]

theorem delta_reverse (x : Z n) (v : Γ) (a : Slot) :
    delta x (v * edge a) (rev a) = -delta x v a := by
  let i := level n a
  have pos := (x.property i).linked v a
  have neg := (x.property i).linked (v * edge a) (rev a)
  rw [edge_rev,mul_inv_cancel_right] at neg
  have sep := (x.property i).sep v a
  simp only [delta,rev_rev,rev_level]
  change (if rev a ∈ (x.val (v * edge a,i)).out then ((plan n i).height : ℤ)
    else if a ∈ (x.val (v * edge a,i)).inc then -(↑(plan n i).height : ℤ) else 0) =
    -(if a ∈ (x.val (v,i)).out then ((plan n i).height : ℤ)
      else if rev a ∈ (x.val (v,i)).inc then -(↑(plan n i).height : ℤ) else 0)
  simp only [neg,← pos]
  split_ifs <;> first | omega | exact (sep ‹_› ‹_›).elim

theorem delta_bound (x : Z n) (v : Γ) (a : Slot) :
    |delta x v a| ≤ ((plan n (level n a)).height : ℤ) := by
  simp only [delta,abs_le]
  split_ifs <;> omega

def walkHeight (x : Z n) : Γ → Word → ℤ
  | _, [] => 0
  | v, a::w => delta x v a + walkHeight x (v * edge a) w

theorem add_last (x : Z n) (v : Γ) (w : Word) (a : Slot) :
    walkHeight x v (w ++ [a]) =
      walkHeight x v w + delta x (v * FreeGroup.mk w) a := by
  induction w generalizing v with
  | nil => simp [walkHeight,← FreeGroup.one_eq_mk]
  | cons b w ih =>
    have e : FreeGroup.mk (b::w) = edge b * FreeGroup.mk w := rfl
    rw [List.cons_append,walkHeight,walkHeight,ih,e,mul_assoc,add_assoc]

def heightAt (x : Z n) (v : Γ) : ℤ := walkHeight x 1 v.toWord

@[simp] theorem height_one (x : Z n) : heightAt x 1 = 0 := by simp [heightAt,walkHeight]

theorem height_step (x : Z n) (v : Γ) (a : Slot) :
    heightAt x (v * edge a) = heightAt x v + delta x v a := by
  have e : (v * edge a).toWord =
      if v.toWord.getLast? = some (rev a) then v.toWord.dropLast
      else v.toWord ++ [a] := by
    obtain ⟨c,b⟩ := a
    rw [edge,FreeGroup.toWord_mul_mk_eq,List.concat_eq_append]
    rfl
  rw [heightAt,e]
  split
  · rename_i h
    let w := v.toWord.dropLast
    have eq : w ++ [rev a] = v.toWord := List.dropLast_append_getLast? _ h
    have ev : FreeGroup.mk w = v * edge a := by
      rw [← FreeGroup.mk_toWord (x := v)]
      conv => rhs; lhs; rw [← eq]
      rw [← FreeGroup.mul_mk,show FreeGroup.mk [rev a] = (edge a)⁻¹ from edge_rev a,
        inv_mul_cancel_right]
    have sub : heightAt x v = walkHeight x 1 w - delta x v a := by
      rw [heightAt,← eq,add_last,one_mul,ev,delta_reverse,sub_eq_add_neg]
    rw [sub,sub_add_cancel]
  · rw [add_last,FreeGroup.mk_toWord,one_mul]
    rfl

theorem height_arrow (x : Z n) (v : Γ) {a : Slot} (h : a ∈ (x.val (v,i)).out) :
    heightAt x (v * edge a) = heightAt x v + (plan n i).height := by
  have e := level_eq (((x.property i).valid v).1 h)
  simp only [height_step,delta,e,ite_eq_left h]

theorem height_blank (x : Z n) (v : Γ) (a : Slot)
    (ho : a ∉ (x.val (v,level n a)).out) (hi : rev a ∉ (x.val (v,level n a)).inc) :
    heightAt x (v * edge a) = heightAt x v := by
  simp [height_step,delta,ho,hi]

theorem height_bound (x : Z n) (v : Γ) (w : Word) :
    |heightAt x (v * FreeGroup.mk w) - heightAt x v| ≤ (weight n Rule.height w : ℤ) := by
  induction w generalizing v with
  | nil => simp [← FreeGroup.one_eq_mk,weight]
  | cons a w ih =>
    have h := ih (v * edge a)
    rw [height_step] at h
    have b := delta_bound x v a
    rw [show FreeGroup.mk (a::w) = edge a * FreeGroup.mk w from rfl,← mul_assoc]
    simp only [weight,List.map_cons,List.sum_cons,Nat.cast_add,abs_le] at h b ⊢
    omega

/-- The actual maximum over distinct vertices of the template. -/
def error (x : Z n) (v : Γ) (j : ℕ) :=
  (vertices (plan n j).patch).sup fun g => (heightAt x (v*g) - heightAt x v).natAbs

theorem height_gap (x : Z n) (v : Γ) (lt : i < j) :
    error x v j + 2 + (plan n i).height ≤ (plan n j).height := by
  have floor : 2 + (plan n i).height ≤ (plan n j).height := by
    have := le_scale n Rule.height lt
    rw [(scales n (by omega : 0 < j)).2,Nat.add_mul,one_mul]
    omega
  have bound : error x v j ≤ (plan n j).height - (2 + (plan n i).height) := by
    apply Finset.sup_le
    intro g hg
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
    have a := height_for_star hq lt
    have b := height_bound x v q.1
    rw [abs_le] at b
    omega
  omega

theorem earlier_time (x : Z n) (v : Γ) (t : ℤ) (lt : i < j)
    {g} (hg : g ∈ vertices (plan n j).patch) :
    t - (plan n j).height + heightAt x v - heightAt x (v*g) + (plan n i).height ≤ t-2 := by
  have a := height_gap x v lt
  have b : (heightAt x (v*g) - heightAt x v).natAbs ≤ error x v j := Finset.le_sup
    (f := fun u => (heightAt x (v*u) - heightAt x v).natAbs) hg
  omega

end Paper7.Recurrent
