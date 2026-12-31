import LampQueries.Action
import LampQueries.Length

/-! # §5. Word lengths for the box and the extra addresses -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampQueries

theorem length_prod (g h : W) : wordLength (g*h) ≤ wordLength g + wordLength h := by
  obtain ⟨u,hu,a,e⟩ := length_spec g
  obtain ⟨v,hv,b,f⟩ := length_spec h
  apply length_min
  exact ⟨u++v,by simp [hu,hv],fun x hx =>
    (List.mem_append.mp hx).elim (a x) (b x),by rw [List.prod_append,e,f]⟩

theorem length_one : wordLength (1:W) ≤ 0 := length_min _ ⟨[],rfl,by simp,rfl⟩

theorem length_inverse (g : W) : wordLength g⁻¹ ≤ wordLength g := by
  obtain ⟨w,l,a,e⟩ := length_spec g
  rw [← l,← e]
  clear l e
  induction w with
  | nil => simpa using length_one
  | cons x w ih =>
    have b : wordLength x⁻¹ ≤ 1 := by
      refine length_min _ ⟨[x⁻¹],rfl,?_,by simp⟩
      intro j hj
      rw [List.mem_singleton.mp hj]
      rcases a x (by simp) with rfl|rfl|rfl|rfl <;> simp [letters]
    rw [List.prod_cons,mul_inv_rev,List.length_cons]
    exact (length_prod _ _).trans (Nat.add_le_add
      (ih (fun i hi => a i (List.mem_cons_of_mem _ hi))) b)

theorem length_power (g : W) (ok : letters g) (n : ℕ) : wordLength (g^n) ≤ n := by
  refine length_min _ ⟨List.replicate n g,by simp,?_,List.prod_replicate _ _⟩
  intro u hu
  rw [(List.mem_replicate.mp hu).2]
  exact ok

theorem length_lamp (j k : ℕ) : wordLength (lampMove j k) ≤ 2*j+k := by
  rw [← lamp_word]
  have ht := length_power t (.inr (.inr (.inl rfl))) j
  have ha := length_power a (.inl rfl) k
  have e := length_prod (t^j) (a^k)
  exact (length_prod _ _).trans (by have := length_inverse (t^j); omega)

end LampQueries
