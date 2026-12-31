import Paper7.RecurrentFamily

/-! # Paper 7, §6.4. Counting the tags of a packing on the free part

One route is used for each source tag and each of the finitely many
possible values of the code. At a fixed endpoint, the destination tag
alone distinguishes all occupied routes by injectivity of dispatch.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n k : ℕ} (u : Code Γ (Y n) (k+1) k)

namespace Dispatch
abbrev Index := Fin (k+1) × ↥(range u)

def start (a : Index u) : Set (Z n) := Subtype.val '' {y | u (y,a.1) = a.2.val}

theorem mem_start (a : Index u) (y : Y n) : y.val ∈ start u a ↔ u (y,a.1) = a.2.val := by
  unfold start
  exact Subtype.val_injective.mem_set_image

theorem start_meas (m : ∀ t, MeasurableSet {p | u p = t}) (a : Index u) :
    MeasurableSet (start u a) :=
  (MeasurableEmbedding.subtypeVal (free_gdelta n).measurableSet).measurableSet_image'
    ((m a.2.val).preimage (measurable_id.prodMk measurable_const))

def word (a : Index u) := (a.2.val.1⁻¹).toWord
def src (a : Index u) (x : Z n) : ℤ := if x ∈ start u a then 1 else 0

variable [Fintype (range u)]

theorem starts (y : Y n) : (∑ a, src u a y.val) = (k : ℤ) + 1 := by
  have one (i : Fin (k+1)) : (∑ j : range u, src u (i,j) y.val) = 1 := by
    let j : range u := ⟨u (y,i),mem_range_self _⟩
    have eq (a : range u) : y.val ∈ start u (i,a) ↔ j = a :=
      (mem_start u _ _).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp only [src,eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_one]

def back (a : Index u) (y : Y n) : Y n × Fin (k+1) := (a.2.val.1⁻¹ • y,a.1)

omit [Fintype (range u)] in
theorem endpoint (a : Index u) (y : Y n) :
    Walk.dest (word u a) (src u a) y.val =
      if u (back u a y) = a.2.val then 1 else 0 := by
  rw [Walk.dest_at,word,FreeGroup.mk_toWord]
  change src u a (a.2.val.1⁻¹ • y).val = _
  simp only [src,mem_start,back]
  rfl

theorem ends (hi : Injective (dispatch u)) (y : Y n) :
    (∑ a, Walk.dest (word u a) (src u a) y.val) ≤ (k : ℤ) := by
  let A := Finset.univ.filter (fun a : Index u => u (back u a y) = a.2.val)
  have val (a : Index u) (ha : a ∈ A) :
      dispatch u (back u a y) = (y,a.2.val.2) := by
    rw [dispatch,(Finset.mem_filter.mp ha).2]
    simp [back]
  have size : A.card ≤ (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_le_card_of_injOn (fun a => a.2.val.2) (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb he
    have e := hi ((val a ha).trans ((congrArg (Prod.mk y) he).trans (val b hb).symm))
    exact Prod.ext (congrArg Prod.snd e) (Subtype.ext
      (((Finset.mem_filter.mp ha).2.symm.trans (congrArg u e)).trans (Finset.mem_filter.mp hb).2))
  rw [Finset.card_univ,Fintype.card_fin] at size
  have eq : (∑ a, Walk.dest (word u a) (src u a) y.val) = (A.card : ℤ) := by
    simp only [endpoint,Finset.sum_boole,A]
  rw [eq]
  exact_mod_cast size

def family (m : ∀ t, MeasurableSet {p | u p = t}) (hi : Injective (dispatch u)) :
    Family n k (Index u) where
  route := word u
  src := src u
  meas a := Measurable.ite (start_meas u m a) measurable_const measurable_const
  bit _ _ := by unfold src;split <;> omega
  starts x hx := starts u ⟨x,hx⟩
  ends x hx := ends u hi ⟨x,hx⟩

end Dispatch

theorem free_scores (h : Packs Γ (Y n) (k+1) k) : Nonempty (FreeScores n k) := by
  obtain ⟨v,hv,m,hi⟩ := h
  let := hv.fintype
  exact ⟨(Dispatch.family v m hi).scores⟩

end Paper7.Recurrent
