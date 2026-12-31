import Paper7.OrderMarkers

/-! # Paper 7, §10.3. Stabilization without bounded position

The intersection of the nested sets contains at most one point per orbit.
Removing it leaves cuts in both directions. The lists are precisely the
segments from one remaining cut up to, but excluding, the next. Every
position tends to infinity. The successor stays equal to F off the ends.
-/

noncomputable section
open Classical Function Set Filter
namespace Paper7.Ordering.Markers
variable {X : Type} [MeasurableSpace X] (F : X ≃ᵐ X)

theorem nested [StandardBorelSpace X]
    (free : ∀ x (j : ℕ), 0 < j → F^[j] x ≠ x) :
    ∃ D : ℕ → Cuts F, (∀ k, Spaced F k (D k).S) ∧
      ∀ x, ∀ᶠ k in atTop, x ∉ (D k).S := by
  let D₀ : Cuts F := ⟨univ,MeasurableSet.univ,fun _ a =>
    ⟨⟨a+1,by omega,trivial⟩,⟨a-1,by omega,trivial⟩⟩⟩
  let D : ℕ → Cuts F := Nat.rec (motive := fun _ => Cuts F) D₀
    (fun k E => (select F free (k+1) E).choose)
  have smaller (k) : (D (k+1)).S ⊆ (D k).S :=
    (select F free (k+1) (D k)).choose_spec.1
  have sep (k) : Spaced F k (D k).S := by
    cases k with
    | zero => intro _ _ _ ha hb; omega
    | succ k => exact (select F free (k+1) (D k)).choose_spec.2
  let A := ⋂ k, (D k).S
  have uniq (x) (i j : ℤ) (hij : i < j) (hi : shift F i x ∈ A) :
      shift F j x ∉ A := by
    intro hj
    let k := (j-i).toNat
    have hm := sep k _ (mem_iInter.mp hi k) (j-i) (by omega) (by unfold k; omega)
    rw [← shift_add,sub_add_cancel] at hm
    exact hm (mem_iInter.mp hj k)
  have hits (k) : Both F ((D k).S \ A) := by
    intro x a
    constructor
    · obtain ⟨i,hi,hm⟩ := ((D k).both x a).1
      by_cases h : shift F i x ∈ A
      · obtain ⟨j,hj,hn⟩ := ((D k).both x i).1
        exact ⟨j,lt_trans hi hj,hn,uniq x i j hj h⟩
      exact ⟨i,hi,hm,h⟩
    · obtain ⟨i,hi,hm⟩ := ((D k).both x a).2
      by_cases h : shift F i x ∈ A
      · obtain ⟨j,hj,hn⟩ := ((D k).both x i).2
        exact ⟨j,lt_trans hj hi,hn,fun hh => uniq x j i hj hh h⟩
      exact ⟨i,hi,hm,h⟩
  have hA : MeasurableSet A := MeasurableSet.iInter fun k => (D k).measurable
  refine ⟨fun k => ⟨_,(D k).measurable.diff hA,hits k⟩,
    fun k x hx i hi hk hy => sep k x hx.1 i hi hk hy.1,fun x => ?_⟩
  by_cases hx : x ∈ A
  · exact Eventually.of_forall fun k h => h.2 hx
  have hd : ∃ j, x ∉ (D j).S := not_forall.mp (fun h => hx (mem_iInter.mpr h))
  obtain ⟨j,hj⟩ := hd
  filter_upwards [eventually_ge_atTop j] with k hk
  have anti : Antitone (fun i => (D i).S) := antitone_nat_of_succ_le smaller
  exact fun h => hj (anti hk h.1)

namespace Cuts
variable (D : Cuts F)

theorem past (x) : ∃ n : ℕ, shift F (-(n : ℤ)) x ∈ D.S := by
  obtain ⟨i,hi,h⟩ := (D.both x 0).2
  exact ⟨(-i).toNat,by rwa [show -(((-i).toNat : ℕ) : ℤ) = i by omega]⟩

theorem later (x) : ∃ n : ℕ, shift F ((n : ℤ)+1) x ∈ D.S := by
  obtain ⟨i,hi,h⟩ := (D.both x 0).1
  exact ⟨(i-1).toNat,by rwa [show (((i-1).toNat : ℕ) : ℤ)+1 = i by omega]⟩

def pos (x) := Nat.find (D.past F x)
def tail (x) := Nat.find (D.later F x)
def size (x) := D.pos F x + D.tail F x + 1

theorem pos_borel : Measurable (D.pos F) :=
  measurable_find (D.past F) (fun _ => shift_borel F _ D.measurable)

theorem tail_borel : Measurable (D.tail F) :=
  measurable_find (D.later F) (fun _ => shift_borel F _ D.measurable)

theorem pos_zero (x) : D.pos F x = 0 ↔ x ∈ D.S := by
  rw [pos,Nat.find_eq_zero]
  simp only [Nat.cast_zero,neg_zero,shift_zero]

theorem tail_zero (x) : D.tail F x = 0 ↔ F x ∈ D.S := by
  rw [tail,Nat.find_eq_zero]
  simp only [Nat.cast_zero,zero_add]
  exact Iff.rfl

theorem pos_rise (x) (h : F x ∉ D.S) : D.pos F (F x) = D.pos F x + 1 := by
  have aux (i : ℕ) : shift F (-((i+1 : ℕ) : ℤ)) (F x) = shift F (-(i : ℤ)) x := by
    change shift F _ (shift F 1 x) = _
    rw [← shift_add,show -((i+1 : ℕ) : ℤ) + 1 = -(i : ℤ) by omega]
  have h₁ : shift F (-(D.pos F x : ℤ)) x ∈ D.S := Nat.find_spec (D.past F x)
  have h₂ : shift F (-(D.pos F (F x) : ℤ)) (F x) ∈ D.S := Nat.find_spec (D.past F (F x))
  apply le_antisymm
  · exact Nat.find_min' (D.past F (F x)) (by rwa [aux])
  · have hne : D.pos F (F x) ≠ 0 := mt (D.pos_zero F _).mp h
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hi,aux] at h₂
    rw [hi]
    exact Nat.succ_le_succ (Nat.find_min' (D.past F x) h₂)

theorem tail_fall (x) (h : F x ∉ D.S) : D.tail F (F x) + 1 = D.tail F x := by
  have aux (i : ℕ) : shift F ((i : ℤ)+1) (F x) = shift F (((i+1 : ℕ) : ℤ)+1) x := by
    change shift F _ (shift F 1 x) = _
    rw [← shift_add]
    simp
  have h₁ : shift F ((D.tail F x : ℤ)+1) x ∈ D.S := Nat.find_spec (D.later F x)
  have h₂ : shift F ((D.tail F (F x) : ℤ)+1) (F x) ∈ D.S := Nat.find_spec (D.later F (F x))
  apply le_antisymm
  · have hne : D.tail F x ≠ 0 := mt (D.tail_zero F _).mp h
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hi,← aux] at h₁
    rw [hi]
    exact Nat.succ_le_succ (Nat.find_min' (D.later F (F x)) h₁)
  · exact Nat.find_min' (D.later F x) (by rwa [← aux])

theorem size_gt {k} (h : Spaced F k D.S) (x) : k < D.size F x := by
  have h₁ : shift F (-(D.pos F x : ℤ)) x ∈ D.S := Nat.find_spec (D.past F x)
  have h₂ : shift F ((D.tail F x : ℤ)+1) x ∈ D.S := Nat.find_spec (D.later F x)
  by_contra! he
  have hne := h _ h₁ (D.size F x) (by unfold size; omega) (by omega)
  rw [← shift_add,show (D.size F x : ℤ) + -(D.pos F x : ℤ) = (D.tail F x : ℤ)+1 by
    unfold size; omega] at hne
  exact hne h₂

end Cuts
end Paper7.Ordering.Markers
