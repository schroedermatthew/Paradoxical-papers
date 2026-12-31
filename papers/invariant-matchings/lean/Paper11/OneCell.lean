import Paper11.Avoid
import Paper11.SwapSpace
import Paper11.SystemsTop

/-!
# Paper 11: reconnecting one cell (proof of Lemma 5)

Let the graph of `M` have no closed reduced walk of length at most `m`, and let no nonempty reduced walk of length at most `m - 2` join two
points of `U ∪ V`. A swap of `U` and `V` that avoids all walks of length at most `m` can be added without creating a closed reduced walk of length
at most `m`.
-/

namespace Paper11

open Set Function TopologicalSpace

theorem IsSwap.isInv {X : Type*} [TopologicalSpace X] {A B : Set X} {τ : X → X} (h : IsSwap A B τ) : IsInv (A ∪ B) τ :=
  ⟨h.invol, fun _ hx => h.mem hx, fun x hx => h.off x (fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h')⟩

theorem isInv_empty {X : Type*} : IsInv (∅ : Set X) id := ⟨fun _ => rfl, fun _ h => h, fun _ _ => rfl⟩

namespace Sys

variable {I X : Type*}

open Classical in
/-- The matching with the name `i` is replaced. -/
noncomputable def set (M : Sys I X) (i : I) {s : Set X} {t : X → X} (h : IsInv s t) : Sys I X where
  act := update M.act i s
  t := update M.t i t
  inv j := by
    by_cases hj : j = i
    · subst hj; rwa [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]; exact M.inv j

variable {M : Sys I X} {i j : I} {s : Set X} {t : X → X} (h : IsInv s t)

@[simp] theorem set_act_self : (M.set i h).act i = s := by classical exact update_self (f := M.act) i s
@[simp] theorem set_t_self : (M.set i h).t i = t := by classical exact update_self (f := M.t) i t
theorem set_act_of_ne (hj : j ≠ i) : (M.set i h).act j = M.act j := by classical exact update_of_ne hj s M.act
theorem set_t_of_ne (hj : j ≠ i) : (M.set i h).t j = M.t j := by classical exact update_of_ne hj t M.t

/-- Walks that do not use the new name are walks of the old system. -/
theorem set_walk {w : List I} (hw : i ∉ w) (x : X) : ((M.set i h).Ok w x ↔ M.Ok w x) ∧ (M.set i h).go w x = M.go w x :=
  ok_congr fun _ hj => ⟨set_act_of_ne h fun e => hw (e ▸ hj), set_t_of_ne h fun e => hw (e ▸ hj)⟩

variable [TopologicalSpace X]

theorem Top.set (hM : M.Top) (hs : IsClopen s) (ht : Continuous t) : (M.set i h).Top := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst hj; rwa [set_act_self]
    · rw [set_act_of_ne h hj]; exact hM.clopen j
  · intro j
    by_cases hj : j = i
    · subst hj; rwa [set_t_self]
    · rw [set_t_of_ne h hj]; exact hM.cont j

variable {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- **Reconnecting one cell.** -/
theorem exists_cell [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] [Finite I] (hM : M.Top) {m : ℕ}
    (hcyc : M.NoCyc m) (i : I) {κ κ' : Charge X (F × Γ)} {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) (hd : Disjoint U V)
    (hf : FillsOn κ U) (hf' : FillsOn κ' V) (e : κ U = κ' V)
    (hsep : ∀ w : List I, w ≠ [] → w.length + 2 ≤ m → Red w → ∀ x ∈ U ∪ V, M.Ok w x → M.go w x ∉ U ∪ V) :
    ∃ σ, ∃ hσ : IsSwap U V σ, Carries κ κ' U σ ∧ (M.set i hσ.isInv).NoCyc m := by
  have hfin : Finite {w : List I | w.length ≤ m} := (finite_words m).to_subtype
  obtain ⟨σ, hσ, hσc, hav⟩ := exists_avoiding hU hV hd hf hf' e fun w : {w : List I | w.length ≤ m} => hM.goHomeo w.1
  refine ⟨σ, hσ, hσc, fun w hw hl hr x hx hcl => ?_⟩
  by_cases hi : i ∈ w
  swap
  · -- the walk does not use the new matching
    obtain ⟨h1, h2⟩ := set_walk (M := M) hσ.isInv hi x
    exact hcyc w hw hl hr x (h1.1 hx) (h2 ▸ hcl)
  obtain ⟨w₁, w₂, rfl, hw₁⟩ := List.eq_append_cons_of_mem hi
  rw [ok_append, ok_cons, set_act_self, set_t_self, (set_walk hσ.isInv hw₁ x).2] at hx
  rw [go_append, go_cons, set_t_self, (set_walk hσ.isInv hw₁ x).2] at hcl
  rw [List.length_append, List.length_cons] at hl
  obtain ⟨-, hp, hx₂⟩ := hx
  set p := M.go w₁ x with hpdef
  by_cases hi₂ : i ∈ w₂
  · -- two uses of the new matching: the part between them joins two points of the cell
    obtain ⟨w₃, w₄, rfl, hw₃⟩ := List.eq_append_cons_of_mem hi₂
    have h1 : w₃ ≠ [] := by
      rintro rfl
      exact (red_cons_cons.1 hr.right).1 rfl
    rw [ok_append, ok_cons, set_act_self, (set_walk hσ.isInv hw₃ _).2, (set_walk hσ.isInv hw₃ _).1] at hx₂
    refine hsep w₃ h1 ?_ (Red.left (Red.of_cons hr.right)) (σ p) (hσ.mem hp) hx₂.1 hx₂.2.1
    rw [List.length_append, List.length_cons] at hl
    omega
  · -- one use of the new matching: excluded by the choice of the swap
    rw [(set_walk hσ.isInv hi₂ _).2] at hcl
    have h1 : M.go (w₂ ++ w₁) (σ p) = p := by rw [go_append, hcl]
    have h2 : (w₂ ++ w₁).length ≤ m := by rw [List.length_append]; omega
    rcases hp with hp | hp
    · refine hav ⟨(w₂ ++ w₁).reverse, by rwa [mem_ofPred_eq, List.length_reverse]⟩ p hp ?_
      rw [Top.goHomeo_apply]
      conv_rhs => rw [← h1]
      exact (go_reverse_go _ _).symm
    · refine hav ⟨w₂ ++ w₁, h2⟩ (σ p) (hσ.right p hp) ?_
      rw [Top.goHomeo_apply, h1, hσ.invol]

end Sys

end Paper11
