import LampQueries.Split
import LampQueries.Ranks

/-! # §4. The recursively computed weights are actual visit probabilities -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

def traceBit (i : W) (l r : W → X → Bool) (j : W) :=
  if j = i then fun _ => true else branch i (l j) (r j)

/-- Same leaves and queries as Tree, recording the visited bits on each input. -/
inductive Trace {α : Type} : ℕ → Finset W → (X → α) → (W → X → Bool) → Prop where
  | leaf (q : ℕ) (F : Finset W) (a : α) : Trace q F (fun _ => a) (fun _ _ => false)
  | ask {q : ℕ} {F : Finset W} {i : W} {f g : X → α} {l r : W → X → Bool} :
      i ∈ F → Trace q (F.erase i) f l → Trace q (F.erase i) g r →
      Trace (q+1) F (branch i f g) (traceBit i l r)

def chance (v : X → Bool) := ν.real {x | v x = true}

theorem mix_chance {F : Finset W} {i : W} {a b : X → Bool}
    (l : Reads (F.erase i) a) (r : Reads (F.erase i) b) :
    chance (branch i a b) = (chance a + chance b)/2 := by
  let code := fun p : Bool => if p then (1:ℂ) else 0
  have e (v : X → Bool) (m : Measurable v) :
      Walsh.coeff (code ∘ v) ∅ = (chance v:ℂ) := by
    let A := {x | v x = true}
    have meas : MeasurableSet A := m (measurableSet_singleton true)
    have eq : code ∘ v = A.indicator (fun _ => (1:ℂ)) := by
      funext x
      by_cases h : v x = true <;> simp [code,A,h]
    rw [Walsh.coeff,eq]
    simp only [Walsh.χ,prod_empty,mul_one]
    rw [integral_indicator meas,setIntegral_const,Complex.real_smul,mul_one]
    rfl
  have h := Walsh.untouched (l.comp code) (r.comp code) (notMem_empty i)
  have eq : branch i (code ∘ a) (code ∘ b) = code ∘ branch i a b := by
    funext x
    cases e : x i <;> simp [branch,e]
  have m : Measurable (branch i a b) :=
    Measurable.ite ((show Measurable (fun x : X => x i) from measurable_pi_apply i)
      (measurableSet_singleton true))
      r.measurable l.measurable
  rw [eq,e _ m,e _ l.measurable,e _ r.measurable] at h
  exact_mod_cast h

theorem Tree.trace {α : Type} {q : ℕ} {F : Finset W} {f : X → α} {d : W → ℝ}
    (tree : Tree q F f d) :
    ∃ E, Trace q F f E ∧ (∀ j, Reads F (E j)) ∧ ∀ j, chance (E j) = d j := by
  induction tree with
  | leaf q F a =>
    exact ⟨_,.leaf q F a,fun _ _ _ _ => rfl,fun _ => by simp [chance]⟩
  | @ask q F i f g d e m a b l r =>
    obtain ⟨u,tu,lu,pu⟩ := l
    obtain ⟨v,tv,lv,pv⟩ := r
    refine ⟨_,.ask m tu tv,?_,?_⟩
    · intro j x y h
      have p : ∀ k ∈ F.erase i, x k = y k := fun k hk => h k (mem_of_mem_erase hk)
      by_cases eq : j = i
      · simp [traceBit,eq]
      simp [traceBit,eq,branch,h i m,lu j _ _ p,lv j _ _ p]
    intro j
    by_cases h : j = i
    · subst j
      simp [traceBit,visits,a.bounds.2.1 i (notMem_erase _ _),
        b.bounds.2.1 i (notMem_erase _ _),chance]
    rw [traceBit,ite_eq_right h,mix_chance (lu _) (lv _),pu,pv,visits,ite_eq_right h,zero_add]

end LampQueries
