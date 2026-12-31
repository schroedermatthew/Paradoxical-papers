import Paper5.Threshold

/-!
# Comparison of constant stacks

`Fits Γ X m n` is the inequality `m u ≤ n u`. A witness gives the
height of the clopen remainder in the type semigroup, not its inverse
in the group of coinvariants.
-/

noncomputable section
namespace Paper5
variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {m n i j k : ℕ}

def Fits (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (m n : ℕ) : Prop :=
  ∃ d : X → ℕ, IsLocallyConstant d ∧ Moves Γ (height X m + d) (height X n)

/-- The geometric hypothesis of Theorem A(c). -/
def TwoCopies (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] : Prop :=
  ∃ A B : Set X, IsClopen A ∧ IsClopen B ∧ Disjoint A B ∧
    Tagged Γ Set.univ A 1 1 ∧ Tagged Γ Set.univ B 1 1

theorem Fits.add (h : Fits Γ X m n) (g : Fits Γ X i j) : Fits Γ X (m+i) (n+j) := by
  obtain ⟨d,hd,t⟩ := h
  obtain ⟨e,he,u⟩ := g
  refine ⟨d+e, hd.add he, ?_⟩
  rw [height_add, height_add, add_add_add_comm]
  exact t.add u

variable [CompactSpace X]

theorem Fits.of_le (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [CompactSpace X] (h : m ≤ n) : Fits Γ X m n := by
  refine ⟨height X (n-m), .const _, ?_⟩
  rw [← height_add, Nat.add_sub_of_le h]
  exact Moves.refl Γ (.const _)

omit [CompactSpace X] in
theorem Equidecomp.fits (h : Equidecomp Γ X m n) : Fits Γ X m n := by
  refine ⟨0, .const 0, ?_⟩
  rw [add_zero]
  exact equidecomp_iff.mp h

theorem Fits.trans (h : Fits Γ X m n) (g : Fits Γ X n k) : Fits Γ X m k := by
  obtain ⟨d,hd,t⟩ := h
  obtain ⟨e,he,u⟩ := g
  refine ⟨d+e, hd.add he, ?_⟩
  rw [← add_assoc]
  exact (t.add (Moves.refl Γ he)).trans u

theorem TwoCopies.fits (h : TwoCopies Γ X) : Fits Γ X 2 1 := by
  classical
  obtain ⟨A,B,ha,hb,hd,s,t⟩ := h
  let d := stack (A ∪ B)ᶜ 1
  have hl := stack_lc (ha.union hb).compl 1
  have u := s.forget.add t.forget
  rw [stack_univ] at u
  refine ⟨d, hl, ?_⟩
  have eq : stack A 1 + stack B 1 + d = height X 1 := by
    ext x
    have : x ∈ A → x ∉ B := fun h => Set.disjoint_left.mp hd h
    by_cases hx : x ∈ A
    · simp [d,height,stack,hx,this hx]
    · by_cases hy : x ∈ B <;> simp [d,height,stack,hx,hy]
  rw [← eq]
  exact u.add (Moves.refl Γ hl)

/-- Equation (5) of §2.2, with the same d for all m. -/
theorem exact_remainder {d : X → ℕ} (hd : IsLocallyConstant d)
    (h : Moves Γ (height X 2 + d) (height X 1)) {m : ℕ} (hm : 1 ≤ m) :
    Moves Γ (height X m + (m - 1) • d) (height X 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, zero_smul, add_zero]
    exact Moves.refl Γ (.const _)
  | succ m hm ih =>
    have step := (ih.add (Moves.refl Γ (.const 1))).add (Moves.refl Γ hd)
    have hn : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hn, add_smul, one_smul, height_add, ← add_assoc,
      add_right_comm (height X m) (height X 1)]
    exact step.trans h

theorem Fits.all (h : Fits Γ X 2 1) (m : ℕ) : Fits Γ X m 1 := by
  by_cases hm : 1 ≤ m
  · obtain ⟨d,hd,h⟩ := h
    exact ⟨(m-1) • d,hd.comp (fun a => (m-1) • a),exact_remainder hd h hm⟩
  exact .of_le _ _ (by omega)

theorem Fits.one_period (h : Fits Γ X 2 1) : Equidecomp Γ X 1 (1+period Γ X) := by
  rcases Nat.eq_zero_or_pos (period Γ X) with hz|hp
  · rw [hz, Nat.add_zero]
    exact .refl _ _ _
  obtain ⟨q,first,_⟩ := theoremA_b hp
  obtain ⟨_,r,hr,hq⟩ := (show Changes Γ X q from first.1)
  have e := hq.lower_period hr
  obtain ⟨d,hd,s⟩ := h.all q
  have t := (equidecomp_iff.mp e).add (Moves.refl Γ hd)
  rw [height_add, add_right_comm] at t
  exact equidecomp_iff.mpr ((s.symm.trans t).trans (s.add (Moves.refl Γ (.const _))))

theorem Fits.classify (h : Fits Γ X 2 1) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Equidecomp Γ X i j ↔ (period Γ X : ℤ) ∣ (j : ℤ) - i :=
  ⟨Equidecomp.dvd, h.one_period.congruent hi hj⟩

/-- Comparison on multiples of the unit. This is the particular consequence
of the groupoid comparison theorem used in §2.3. -/
def Comparison (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] :=
  ∀ a b : ℕ, Fits Γ X (3*a) (2*b) → Fits Γ X a b

theorem Fits.grow (h : Fits Γ X (n+1) n) (j : ℕ) : Fits Γ X (n+j) n := by
  induction j with
  | zero => exact .of_le _ _ le_rfl
  | succ j ih => exact (ih.add (.of_le _ _ (le_refl 1))).trans h

theorem Comparison.compress (hc : Comparison Γ X) (h : Fits Γ X (n+1) n) :
    Fits Γ X 2 1 := by
  have shrink (l : ℕ) : Fits Γ X (3^l*2) (2^l*1) → Fits Γ X 2 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact fun e => ih (hc _ _ e)
  apply shrink n
  have bn : n ≤ 2^n * 1 := by simpa using (Nat.lt_two_pow_self (n := n)).le
  exact ((Fits.of_le Γ X (Nat.le_add_left (3^n*2) n)).trans
    (h.grow _)).trans (.of_le Γ X bn)

theorem Comparison.of_positive (hc : Comparison Γ X) {f : C(X, ℤ)}
    (hf : f ∈ differences Γ X) (hp : ∀ x, 0 < f x) : Fits Γ X 2 1 := by
  obtain ⟨p,q,hl,hr,h,e⟩ := moves_of_mem hf
  obtain ⟨m,hm⟩ := hl.range_finite.bddAbove
  have hz : IsLocallyConstant (fun x => p x - (q x+1)) :=
    hl.comp₂ hr (fun a b => a - (b+1))
  apply hc.compress (n := m)
  refine ⟨fun x => p x - (q x+1), hz, ?_⟩
  have eq : height X (m+1) + (fun x => p x - (q x+1)) = p + (fun x => m-q x) := by
    ext x
    have : p x ≤ m := hm (Set.mem_range_self x)
    have := e x
    have := hp x
    simp only [height, Pi.add_apply]
    omega
  rw [eq]
  have ew : height X m = q + (fun x => m-q x) := by
    ext x
    have : p x ≤ m := hm (Set.mem_range_self x)
    have := e x
    have := hp x
    simp only [height, Pi.add_apply]
    omega
  rw [ew]
  exact h.add (Moves.refl Γ (hr.comp fun t => m-t))

end Paper5
