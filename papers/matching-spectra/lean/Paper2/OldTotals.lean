import Paper2.OldPairing
import Paper2.Balance

/-! §6.2, Step 3. Finite multiplicities realize the prescribed terminal
totals. We hold the full row fixed and vary the forward slot at every
positive level. Each final pivot is represented exactly once. -/

noncomputable section
open Classical
namespace Paper2.Rooted
open EdgeGame

variable {β : Type} {d m : ℕ} {w : β → ℕ}

namespace Rows
namespace Old

abbrev Index (d m : ℕ) := Option (Bool × Fin m × Fin d)

def stage (x : Index d m) : Stage d m := ⟨x⟩

def weight (x : Index d m) := (d-1)^(2*m - (stage x).level)

def stars (R : Row d w) (x : Index d m) := (stage x,R)

theorem special (i : Fin d) (u v : ℕ) :
    (∑ j, if i = j then u else v) = (d-1)*v + u := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, if i = j then u else v) =
      ∑ _j ∈ Finset.univ.erase i, v :=
    Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1.symm
  rw [he]
  simp

theorem slide (u : ℕ → ℕ) (h : u m = 0) :
    (∑ j : Fin m, u j) = u 0 + ∑ j : Fin m, u (j.val+1) := by
  have e := (Finset.sum_range_succ u m).symm.trans (Finset.sum_range_succ' u m)
  rw [h,add_zero,add_comm _ (u 0)] at e
  simpa only [← Fin.sum_univ_eq_sum_range] using e

theorem sum_side {α : Type} [AddCommMonoid α] (b : Bool)
    (f : Index d m → α) :
    (∑ x, if (stage x).side = b then f x else 0) =
      (if b then f none else 0) + ∑ j, ∑ i, f (some (b,j,i)) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [Fintype.sum_prod_type,stage,Stage.side]

/-- The contribution of one fixed slot, aggregated over pivot choices. -/
theorem slot (R : Row d w) (i : Fin d) (f : Kind d β → ℕ) (hf : f none = 0) :
    (∑ x : Index d m, if (stage x).side = false then
      weight x * f ((stage x).entry R i) else 0) =
    ∑ x : Index d m, if (stage x).side = true then
      weight x * f ((stage x).entry R i) else 0 := by
  let Xv (j : ℕ) := (d-1)^(2*m-2*j) * f (X m j (R.color i) (R.vector i))
  let Yv (j : ℕ) := (d-1)^(2*m-(2*j+1)) * f (Y j (R.color i) (R.vector i))
  let g (x : Index d m) := weight x * f ((stage x).entry R i)
  have ha (j : Fin m) :
      (∑ a, g (some (false,j,a))) = Xv j + Yv j := by
    have hj : 2*m-2*j.val = (2*m-(2*j.val+1))+1 := by omega
    simp only [g,weight,stage,Stage.level,Stage.entry,replace,apply_ite f,mul_ite]
    rw [special]
    unfold Xv Yv
    rw [hj,pow_succ]
    ring
  have ht (j : Fin m) :
      (∑ a, g (some (true,j,a))) = Yv j + Xv (j.val+1) := by
    have hj : 2*m-(2*j.val+1) = (2*m-2*(j.val+1))+1 := by omega
    simp only [g,weight,stage,Stage.level,Stage.entry,replace,apply_ite f,mul_ite]
    rw [special]
    unfold Xv Yv
    rw [hj,pow_succ]
    ring
  have h₀ : g none = Xv 0 := by simp [g,Xv,weight,stage,Stage.level,Stage.entry]
  have hm : Xv m = 0 := by simp [Xv,X,hf]
  rw [sum_side false g,sum_side true g]
  simp only [ha,ht,h₀,Bool.false_eq_true,ite_false,ite_true,zero_add,Finset.sum_add_distrib]
  rw [slide Xv hm]
  ac_rfl

theorem balanced (R : Row d w) (hd : 2 ≤ d) (hm : 0 < m) (k : (layered w hd hm).tags) :
    (layered w hd hm).incidence (stars (m := m) R) weight false k =
      (layered w hd hm).incidence (stars (m := m) R) weight true k := by
  rw [Menu.incidence_eq,Menu.incidence_eq]
  have h : k.val ≠ none := k.property.1
  exact Finset.sum_congr rfl fun i _ =>
    slot (m := m) R i (fun e => @ite ℕ (e = k.val) (Classical.propDecidable _) 1 0)
      (ite_eq_right h.symm)

theorem odd (hd : 2 ≤ d) (m : ℕ) :
    (∑ i : Index d m, if (stage i).side = false then weight i else 0) =
      Balance.oddMass (d-1) m m := by
  rw [sum_side false weight,Balance.oddMass,← Fin.sum_univ_eq_sum_range]
  simp [weight,stage,Stage.level,Balance.mass,Nat.sub_add_cancel (show 1 ≤ d by omega)]

theorem even (hd : 2 ≤ d) (m : ℕ) :
    (∑ i : Index d m, if (stage i).side = true then weight i else 0) =
      Balance.evenMass (d-1) m m := by
  rw [sum_side true weight,Balance.evenMass,Finset.sum_range_succ',add_comm _ (Balance.mass _ _ _),
    ← Fin.sum_univ_eq_sum_range]
  simp [weight,stage,Stage.level,Balance.mass,show ∀ j : ℕ, 2*(j+1) = 2*j+1+1 by intro j; omega,
    Nat.sub_add_cancel (show 1 ≤ d by omega)]

theorem difference (hd : 2 ≤ d) (m : ℕ) :
    (∑ i : Index d m, if (stage i).side = true then (weight i : ℚ) else 0) -
      (∑ i : Index d m, if (stage i).side = false then (weight i : ℚ) else 0) = 1 := by
  rw [sub_eq_iff_eq_add']
  have he := (even hd m).trans ((Balance.total_excess (d-1) m).trans
    (congrArg (· + 1) (odd hd m).symm))
  exact_mod_cast he

/-- A single finite scheme covering all prescribed local stars. -/
theorem covering [Finite β] (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m) :
    ∃ (P : Type) (_ : Fintype P) (A : Scheme (layered w hd hm) P),
      Function.Surjective A.label := by
  let : Fintype (Row d w) := Fintype.ofFinite _
  let M := layered w hd hm
  let W := Row d w × Index d m
  let s (p : W) := stars p.1 p.2
  let mass (p : W) := weight p.2
  have hb (k : M.tags) : M.incidence s mass false k = M.incidence s mass true k := by
    rw [Menu.incidence,Menu.incidence,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun R _ => balanced R hd hm k
  let P := Σ i, Fin (mass i)
  obtain ⟨A,hA⟩ := M.scheme_of_balance s mass hb
  refine ⟨P,inferInstance,A,?_⟩
  rintro ⟨⟨i⟩,R⟩
  have hp : 0 < weight i := pow_pos (by omega : 0 < d-1) _
  exact ⟨⟨(R,i),⟨0,hp⟩⟩,hA _⟩

theorem terminal_sum (hd : 2 ≤ d) (hm : 0 < m) (p : Fin d → Prop) :
    (∑ i : Index d m, if (stage i).level = 2*m ∧ p ((stage i).pivot hd) then
      (weight i : ℚ) else 0) = ((Finset.univ.filter p).card : ℚ) := by
  let f (i : Index d m) := if (stage i).level = 2*m ∧ p ((stage i).pivot hd) then
      (weight i : ℚ) else 0
  change ∑ i, f i = _
  let j₀ : Fin m := ⟨m-1,by omega⟩
  have ha (j : Fin m) (a : Fin d) : f (some (false,j,a)) = 0 :=
    ite_eq_right fun h => (stage (some (false,j,a))).left rfl h.1
  have ht (j : Fin m) (a : Fin d) (hj : j ≠ j₀) : f (some (true,j,a)) = 0 := by
    apply ite_eq_right
    rintro ⟨h,_⟩
    change 2*(j.val+1) = 2*m at h
    apply hj
    apply Fin.ext
    change _ = m-1
    omega
  have he (a : Fin d) : f (some (true,j₀,a)) = if p a then 1 else 0 := by
    simp [f,stage,Stage.pivot,Stage.level,j₀,Nat.sub_add_cancel hm,weight]
  have hz : f none = 0 := by simp [f,stage,Stage.level,hm.ne']
  rw [Fintype.sum_option,hz,zero_add,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [ha,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_eq_single j₀ (fun j hj => Finset.sum_eq_zero fun a _ => ht j a hj)]
  simp only [he,Finset.sum_boole]

end Old
variable [Finite β] (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
local notation "L" => layered w hd hm

/-- A charge carried by one fixed full row. The last clause computes
every terminal cell whose trace on this row depends only on the pivot. -/
theorem old_totals (R : Row d w) :
    ∃ μ : Set (L).rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i U, IsClopen U → μ U = μ ((L).graph.turn i '' U)) ∧
      μ (L).graph.leftᶜ - μ (L).graph.left = 1 ∧
      ∀ U : Set (L).rules.Full, (∀ x, x ∈ U → x ∈ terminal w hd hm) →
        ∀ p : Fin d → Prop, (∀ x ∈ terminal w hd hm, ((L).state x).2 = R →
          (x ∈ U ↔ p (((L).state x).1.pivot hd))) →
          μ U = ((Finset.univ.filter p).card : ℚ) := by
  obtain ⟨μ,hμ,hi,h⟩ := (L).charge_of_balance (Old.stars R) Old.weight (Old.balanced R hd hm)
  have changeDec (q : Old.Index d m → Prop) [DecidablePred q] :
      (∑ i, @ite ℚ (q i) (Classical.propDecidable _) (Old.weight i) 0) =
        ∑ i, if q i then (Old.weight i : ℚ) else 0 := by
    exact Finset.sum_congr rfl fun i _ => by by_cases hq : q i <;> simp [hq]
  refine ⟨μ,hμ,hi,?_,?_⟩
  · have he := h (L).graph.leftᶜ (fun i => (Old.stage i).side = true) (by
      intro i x hx
      change ((L).state x).1.side ≠ false ↔ _
      rw [hx]
      simp [Old.stars])
    have ho := h (L).graph.left (fun i => (Old.stage i).side = false) (by
      intro i x hx
      change ((L).state x).1.side = false ↔ _
      rw [hx]
      rfl)
    rw [he,ho,changeDec (fun i => (Old.stage i).side = true),
      changeDec (fun i => (Old.stage i).side = false)]
    exact Old.difference hd m
  · intro U hU p hp
    have he := h U (fun i => (Old.stage i).level = 2*m ∧ p ((Old.stage i).pivot hd)) (by
      intro i x hx
      have ht : x ∈ terminal w hd hm ↔ (Old.stage i).level = 2*m := by
        change ((L).state x).1.level = 2*m ↔ _
        rw [hx]
        rfl
      rw [← ht]
      have hi' := congrArg Prod.snd hx
      by_cases a : x ∈ terminal w hd hm
      · rw [hp x a hi',hx,and_iff_right a]
        rfl
      · exact iff_of_false (mt (hU x) a) (fun h' => a h'.1))
    rw [he,changeDec (fun i => (Old.stage i).level = 2*m ∧ p ((Old.stage i).pivot hd))]
    exact Old.terminal_sum hd hm p

end Rows
end Paper2.Rooted
