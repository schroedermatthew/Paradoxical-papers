import Paper5.GroveCore

/-! # Squarefree edge polynomials on the stopped space -/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

def edgeTest (e : E) : Clopens Z :=
  ⟨_,((F.cl e.1 e.2).preimage F.stopProj.continuous).inter (F.cl_label e.1 (some e.2)).compl⟩

theorem separates (z w : Z) (h : F.stopProj z = F.stopProj w)
    (e : ∀ p, z ∈ F.edgeTest p ↔ w ∈ F.edgeTest p) : z = w := by
  change z.val.1 = w.val.1 at h
  refine Subtype.ext (Prod.ext h (funext fun v => ?_))
  have bits (u t : W) (he : F.edge z.val.1 u t) :
      z.val.2 u = some t ↔ w.val.2 u = some t := by
    have b := e (u,t)
    change (F.edge z.val.1 u t ∧ z.val.2 u ≠ some t) ↔
      (F.edge w.val.1 u t ∧ w.val.2 u ≠ some t) at b
    simpa [←h,he,not_iff_not] using b
  have pair (t : W) (a : F.adj z.val.1 v t) :
      z.val.2 v = some t ↔ w.val.2 v = some t := by
    rw [(z.property v).2 t a,(w.property v).2 t (h ▸ a)]
    rcases a with u|u
    · rw [←(z.property v).2 t (.inl u),←(w.property v).2 t (.inl (h ▸ u))]
      exact bits _ _ u
    exact not_congr (bits _ _ u)
  cases hz : z.val.2 v with
  | some t => exact ((pair t ((z.property v).1 t hz)).mp hz).symm
  | none =>
    cases hw : w.val.2 v with
    | none => rfl
    | some t => exact hz.symm.trans ((pair t (h.symm ▸ (w.property v).1 t hw)).mpr hw)

def mono (T : Finset E) (a : C(X,ℤ)) : C(Z,ℤ) :=
  a.comp F.stopProj * ∏ e ∈ T, F.bit e

theorem mono_apply (T : Finset E) (a : C(X,ℤ)) (z : Z) :
    F.mono T a z = a z.val.1 * ∏ e ∈ T, F.bit e z := by
  rw [mono,mul_apply,prod_apply]
  rfl

theorem mono_insert {T : Finset E} {e : E} (a : C(X,ℤ)) :
    F.mono (insert e T) a = F.mono T a * F.bit e := by
  by_cases h : e ∈ T
  · rw [insert_eq_of_mem h]
    ext z
    rw [mul_apply,F.mono_apply]
    by_cases b : F.bit e z = 0
    · rw [prod_eq_zero h b,mul_zero,zero_mul]
    have eq : F.bit e z = 1 := by
      rw [F.bit_apply] at b ⊢
      split <;> simp_all
    rw [eq,mul_one]
  rw [mono,mono,prod_insert h,mul_comm (F.bit e),mul_assoc]

def deg (n : ℕ) : AddSubgroup C(Z,ℤ) :=
  AddSubgroup.closure {f | ∃ T : Finset E, T.card ≤ n ∧ ∃ a, f = F.mono T a}

theorem mono_mem (n) {T : Finset E} (h : T.card ≤ n) (a) : F.mono T a ∈ F.deg n :=
  AddSubgroup.subset_closure ⟨T,h,a,rfl⟩

theorem deg_mono : Monotone F.deg := by
  intro m n h
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨T,t,a,rfl⟩
  exact F.mono_mem _ (t.trans h) a

theorem degree_zero : F.deg 0 = (Forest.baseMap F.stopProj).range := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨T,t,a,rfl⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero t),mono,prod_empty,mul_one]
    exact ⟨a,rfl⟩
  rintro _ ⟨a,rfl⟩
  change a.comp F.stopProj ∈ _
  simpa [mono] using F.mono_mem 0 (T := ∅) le_rfl a

theorem deg_test {n : ℕ} {f : C(Z,ℤ)} (hf : f ∈ F.deg n) (i : Forest.Key X E) :
    f * Forest.test F.stopProj F.edgeTest i ∈ F.deg (n+1) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨T,t,a,rfl⟩ := h
    cases i with
    | inl U =>
      have e : F.mono T a * Forest.test F.stopProj F.edgeTest (.inl U) =
          F.mono T (a * charFn U) := by
        ext z
        simp only [F.mono_apply,mul_apply,Forest.test,ContinuousMap.comp_apply]
        change a z.val.1 * _ * charFn U z.val.1 = _
        ring
      rw [e]
      exact F.mono_mem _ (Nat.le_succ_of_le t) _
    | inr e =>
      change F.mono T a * F.bit e ∈ _
      rw [←F.mono_insert]
      exact F.mono_mem _ ((card_insert_le _ _).trans (Nat.add_le_add_right t _)) a
  | zero => rw [zero_mul]; exact (F.deg _).zero_mem
  | add _ _ _ _ u v => rw [add_mul]; exact (F.deg _).add_mem u v
  | neg _ _ u => rw [neg_mul]; exact (F.deg _).neg_mem u

theorem exhaustive [CompactSpace X] [TotallySeparatedSpace X] (f : C(Z,ℤ)) :
    ∃ n, f ∈ F.deg n := by
  obtain ⟨n,hn⟩ := Forest.exhaustive F.stopProj F.edgeTest F.separates f
  suffices Forest.stage F.stopProj F.edgeTest n ≤ F.deg n from ⟨n,this hn⟩
  clear hn
  induction n with
  | zero => rw [F.degree_zero,Forest.stage]
  | succ n ih =>
    rw [Forest.stage]
    refine sup_le (ih.trans (F.deg_mono (Nat.le_succ n))) ((AddSubgroup.closure_le _).mpr ?_)
    rintro _ ⟨p,hp,i,rfl⟩
    exact F.deg_test (ih hp) i

end Paper5.Grove.Family
