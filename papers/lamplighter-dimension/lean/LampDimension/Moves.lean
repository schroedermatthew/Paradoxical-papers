import LampDimension.Universal

/-! # §5.2. Bounded words and translations of individual lamps -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

theorem short_mul {s b : ℕ} {x y : W} (hx : short s x) (hy : short b y) :
    short (s+b) (x*y) := by
  obtain ⟨u,hu,eu,rfl⟩ := hx
  obtain ⟨v,hv,ev,rfl⟩ := hy
  exact ⟨u++v,by rw [List.length_append]; omega,fun z hz =>
    (List.mem_append.mp hz).elim (eu z) (ev z),List.prod_append⟩

theorem split_word {s b : ℕ} {g : W} (h : short (s+b) g) :
    ∃ x y, short s x ∧ short b y ∧ g = x*y := by
  obtain ⟨w,l,ok,rfl⟩ := h
  refine ⟨(w.take s).prod,(w.drop s).prod,⟨_,?_,?_,rfl⟩,⟨_,?_,?_,rfl⟩,?_⟩
  · simp
  · exact fun u hu => ok u (List.mem_of_mem_take hu)
  · rw [List.length_drop]; omega
  · exact fun u hu => ok u (List.mem_of_mem_drop hu)
  rw [← List.prod_append,List.take_append_drop]

def edit (j k : ℕ) : W := ⟨Finsupp.single j k,0⟩

theorem edit_cost (j k : ℕ) : short (j+k+j) (edit j k) := by
  have l : short j (T (j:ℤ)) := short_T (by omega) (by omega)
  have r : short j (T (-(j:ℤ))) := short_T (by omega) (by omega)
  have b : short k (a^k) := by
    refine ⟨List.replicate k a,by simp,fun u hu => .inl (List.mem_replicate.mp hu).2,?_⟩
    rw [List.prod_replicate]
  have e : T j * a^k * T (-j) = edit j k := by
    apply Lamp.ext
    · ext i
      by_cases hi : i = j
      · subst i
        rw [mul_lamps,mul_lamps,pow_lamps (a := a) (by rfl)]
        simp [T,a,edit]
      · have hd : -(j:ℤ)+i ≠ 0 := by omega
        rw [mul_lamps,mul_lamps,pow_lamps (a := a) (by rfl)]
        simp [T,a,edit,hd,hi,Finsupp.single_eq_of_ne]
    · simp [mul_height,pow_height,T,a,edit]
  rw [← e]
  exact short_mul (short_mul l b) r

theorem edit_effect (j k : ℕ) (g : W) :
    ((edit j k * g).lamps j : ℤ) = k + g.lamps j := by simp [mul_lamps,edit]

def cost (j : ℕ) (g : W) : ℝ := ↑|g.lamps j|

theorem edit_lower (j k : ℕ) (g : W) :
    (k:ℝ) ≤ cost j g + cost j (edit j k * g) := by
  unfold cost
  rw [edit_effect]
  have h : (k:ℤ) ≤ |g.lamps j| + |(k:ℤ) + g.lamps j| := by
    linarith [neg_le_abs (g.lamps j),le_abs_self ((k:ℤ) + g.lamps j)]
  exact_mod_cast h

theorem cost_sum {g : W} {D : ℕ} (h : short D g) (k : ℕ) :
    ∑ j ∈ range k, cost j g ≤ D := by
  obtain ⟨w,l,ok,rfl⟩ := h
  suffices b : ∑ j ∈ range k, cost j w.prod ≤ w.length from b.trans (Nat.cast_le.mpr l)
  clear l
  induction w using List.reverseRecOn with
  | nil => simp [cost]
  | append_singleton w v ih =>
    have old := ih (fun u hu => ok u (by simp [hu]))
    have letter := ok v (by simp)
    let i := w.prod.height
    have unit (j : ℕ) : (↑|v.lamps (-i+j)|:ℝ) ≤ if (j:ℤ) = i then 1 else 0 := by
      have inv (b : W) : (b⁻¹).lamps = -translate ((1:ℕ)*(-b.height)) b.lamps := rfl
      rcases letter with rfl|rfl|rfl|rfl <;>
        by_cases e : (j:ℤ) = i <;>
        simp [a,T,inv,e] <;>
        exact Finsupp.single_eq_of_ne (by omega)
    have one : (∑ j ∈ range k, if (j:ℤ) = i then (1:ℝ) else 0) ≤ 1 := by
      by_cases e : ∃ j ∈ range k, (j:ℤ) = i
      · obtain ⟨j,hj,hji⟩ := e
        rw [sum_eq_single_of_mem j hj]
        · simp [hji]
        · exact fun _ _ ne => ite_eq_right (by omega)
      · push Not at e
        rw [sum_eq_zero (fun j hj => ite_eq_right (e j hj))]
        norm_num
    simp only [List.prod_append,List.prod_singleton,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (add_le_add old ((sum_le_sum fun j _ => unit j).trans one))
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [cost,mul_lamps,add_apply,translate_apply,Nat.cast_one,one_mul,i]
    exact_mod_cast abs_add_le (w.prod.lamps j) (v.lamps (-w.prod.height+j))

end LampDimension
