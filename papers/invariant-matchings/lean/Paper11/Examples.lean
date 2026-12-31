import Paper11.CenterRemark
import Paper11.Endpoint
import Paper11.TheoremA

/-!
# Paper 11: the two examples of Section 1

The opening example has degree four with `M = 4 ℕ`, `T₀ = 2 ℕ` and `T₁ = {0, 4, 6, 8, …}`. The example in degree three has `M = 3 ℕ`, `T₀ = ℕ` and `T₁ = {0, 2, 3, …}`.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 _root_.Paper11.Star

/-! ### The opening example -/

/-- The even numbers different from two. -/
def evenNotTwo : AddSubmonoid ℕ where
  carrier := {k | 2 ∣ k ∧ k ≠ 2}
  zero_mem' := ⟨dvd_zero 2, by decide⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨dvd_add ha hb, by omega⟩

theorem mem_evenNotTwo {k : ℕ} : k ∈ evenNotTwo ↔ 2 ∣ k ∧ k ≠ 2 := Iff.rfl

theorem coe_multiples (d : ℕ) : (AddSubmonoid.multiples d : Set ℕ) = {k | d ∣ k} := Set.ext fun _ => mem_multiples_iff_dvd

/-- **The hypotheses of Theorem A hold in the opening example**, where `h = 3`. -/
theorem opening_admissible : Admissible 4 (AddSubmonoid.multiples 4) (AddSubmonoid.multiples 2) evenNotTwo where
  d_mem := mem_multiples_iff_dvd.2 dvd_rfl
  le := fun k hk => by
    have h1 := mem_multiples_iff_dvd.1 hk
    exact ⟨mem_multiples_iff_dvd.2 (by omega), by omega, by omega⟩
  mul_zero := fun t ht => by
    have h1 := mem_multiples_iff_dvd.1 ht
    exact ⟨by omega, by omega⟩
  mul_one := fun t ht => by
    have h1 := ht.1
    exact mem_multiples_iff_dvd.2 (by omega)

theorem mgcd_multiples (d : ℕ) : mgcd (AddSubmonoid.multiples d) = d :=
  Nat.dvd_antisymm (mgcd_dvd (mem_multiples_iff_dvd.2 dvd_rfl)) (dvd_mgcd.2 fun _ ht => mem_multiples_iff_dvd.1 ht)

/-- A positive even generator vector whose sums reach `2` has the entry `2`. -/
theorem two_mem_range {ι : Type*} {v : ι → ℕ} (hv : ∀ r, 0 < v r ∧ 2 ∣ v r) (h : 2 ∈ AddSubmonoid.closure (range v)) : 2 ∈ range v := by
  have h1 : ∀ x ∈ AddSubmonoid.closure (range v), x = 0 ∨ (x ∈ range v ∧ 2 ≤ x) ∨ 4 ≤ x := fun x hx => by
    refine AddSubmonoid.closure_induction (motive := fun x _ => x = 0 ∨ (x ∈ range v ∧ 2 ≤ x) ∨ 4 ≤ x) ?_ (Or.inl rfl) (fun a b _ _ ha hb => ?_) hx
    · rintro _ ⟨r, rfl⟩
      obtain ⟨h2, h3⟩ := hv r
      exact Or.inr (Or.inl ⟨⟨r, rfl⟩, by omega⟩)
    · rcases ha with rfl | ha
      · rw [zero_add]; exact hb
      · rcases hb with rfl | hb
        · rw [add_zero]; exact Or.inr ha
        · refine Or.inr (Or.inr ?_)
          have h2 : 2 ≤ a := ha.elim (fun h => h.2) fun h => by omega
          have h3 : 2 ≤ b := hb.elim (fun h => h.2) fun h => by omega
          omega
  rcases h1 2 h with h2 | h2 | h2
  · omega
  · exact h2.1
  · omega

/-- **The opening example** (Section 1 and the end of Section 12). One minimal four-regular Cantor forest with five colors and an invariant probability has the spectra of the table: the clopen
counts are the multiples of four, the Borel counts of side `0` are the even numbers, and those of side `1` and the perfect Borel counts are the even numbers different from two. Two copies
suffice for a perfect matching on the common set of Corollary C, but they cannot cover side `1` of the whole space. Almost everywhere on the set `L` of positive measure the loads of a Borel
cover on the four arms satisfy `l₁ + l₂ = l₃ + l₄ = k / 2`, and the loads `1, 0, 1, 0` occur for `k = 2`. -/
theorem opening_example : ∃ (p : Par) (hp : p.d = 4) (X : Star p 2 2) (θ : X.Choices) (hF : (X.sys θ).Forest) (ν : (X.graph θ hF).InvariantProb) (μ : Measure X.V),
    Realizes (X.graph θ hF) ν μ p.d (AddSubmonoid.multiples 4) (AddSubmonoid.multiples 2) evenNotTwo ∧
    (∀ s, (X.graph θ hF).clopenSide s = {k | 4 ∣ k}) ∧ (X.graph θ hF).clopenPerfect = {k | 4 ∣ k} ∧ (X.graph θ hF).borelSide false = {k | 2 ∣ k} ∧
    (X.graph θ hF).borelSide true = {k | 2 ∣ k ∧ k ≠ 2} ∧ (X.graph θ hF).borelPerfect = {k | 2 ∣ k ∧ k ≠ 2} ∧
    (∃ (W : Set X.V) (hW : Invariant (X.graph θ hF) W), IsGδ W ∧ Dense W ∧ μ Wᶜ = 0 ∧ 2 ∈ (restrict (X.graph θ hF) W hW).clopenPerfect) ∧ 2 ∉ (X.graph θ hF).borelSide true ∧
    0 < X.vol X.LV ∧
    (∀ s k f, Covers (X.sys θ) X.sideV s k f → (∀ i, IsBorelMap (f i)) → ∀ᵐ v ∂(X.vol.restrict X.LV),
      2 * (f (armName false (Fin.cast hp.symm 0)) v + f (armName false (Fin.cast hp.symm 1)) v) = k ∧
        2 * (f (armName false (Fin.cast hp.symm 2)) v + f (armName false (Fin.cast hp.symm 3)) v) = k) ∧
    ∃ f : Names p → X.V → ℕ, Covers (X.sys θ) X.sideV false 2 f ∧ (∀ i, IsBorelMap (f i)) ∧ ∀ c : X.Ctr false,
      f (armName false (Fin.cast hp.symm 0)) (X.ce false c) = 1 ∧ f (armName false (Fin.cast hp.symm 1)) (X.ce false c) = 0 ∧
        f (armName false (Fin.cast hp.symm 2)) (X.ce false c) = 1 ∧ f (armName false (Fin.cast hp.symm 3)) (X.ce false c) = 0 := by
  obtain ⟨p, hp, hgen, -, hpos⟩ := exists_par (d := 4) (by norm_num) opening_admissible
  rw [mgcd_multiples] at hgen
  obtain ⟨X⟩ := exists_star p (n := 2) (q := 2) hp (by norm_num) (by norm_num)
  obtain ⟨θ, hF, hmin, hθ⟩ := X.exists_good
  obtain ⟨ν, μ, hG⟩ := X.realizes hgen (mgcd_multiples 2) (fun x hx => hx.1) hF hmin hθ
  have hside : (X.graph θ hF).borelSide true = {k | 2 ∣ k ∧ k ≠ 2} := hG.spectra.borelSide_one
  -- the entry `2`
  have h2 : 2 ∈ range (p.av false) := by
    have h3 : AddSubmonoid.closure (range (p.av false)) = AddSubmonoid.multiples 2 := hgen.gen_T false
    refine two_mem_range (fun r => ⟨hpos false r, ?_⟩) (by rw [h3]; exact mem_multiples_iff_dvd.2 dvd_rfl)
    exact mem_multiples_iff_dvd.1 (h3 ▸ AddSubmonoid.subset_closure ⟨r, rfl⟩ : p.av false r ∈ AddSubmonoid.multiples 2)
  obtain ⟨b, hb⟩ := h2
  refine ⟨p, hp, X, θ, hF, ν, μ, hG, fun s => (hG.spectra.clopenSide s).trans (coe_multiples 4), hG.spectra.clopenPerfect.trans (coe_multiples 4),
    hG.spectra.borelSide_zero.trans (coe_multiples 2), hside, ?_, ?_, ?_, X.vol_LV_pos, fun s k f hf hm => Star.four_arms hp X hθ hf hm, Star.four_arms_choice hp X θ hb⟩
  · rw [hG.spectra.borelPerfect, coe_multiples]
    exact inter_eq_right.2 fun k hk => hk.1
  · obtain ⟨W, hW, h3, h4, h5, h6, -⟩ := hG.common
    exact ⟨W, hW, h3, h4, h5, by rw [h6, mgcd_multiples]; exact dvd_rfl⟩
  · rw [hside]; exact fun h => h.2 rfl

/-! ### The example in degree three -/

/-- The numbers different from one. -/
def notOne : AddSubmonoid ℕ where
  carrier := {k | k ≠ 1}
  zero_mem' := by decide
  add_mem' := by
    intro a b ha hb
    have ha' : a ≠ 1 := ha
    have hb' : b ≠ 1 := hb
    change a + b ≠ 1
    omega

/-- **The hypotheses in degree three.** Doubling takes each list into the other. -/
theorem degree_three_admissible : Admissible 3 (AddSubmonoid.multiples 3) ⊤ notOne where
  d_mem := mem_multiples_iff_dvd.2 dvd_rfl
  le := fun k hk => by
    have h1 := mem_multiples_iff_dvd.1 hk
    exact ⟨AddSubmonoid.mem_top k, show k ≠ 1 by omega⟩
  mul_zero := fun t _ => show (3 - 1) * t ≠ 1 by omega
  mul_one := fun _ _ => AddSubmonoid.mem_top _

/-- **The example in degree three** (Section 1.2). The two Borel sides differ although their intersection has a finite complement. -/
theorem degree_three_example : ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin 4)), IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧
    G.Minimal ∧ G.HasInvariantProb ∧ G.clopenPerfect = {k | 3 ∣ k} ∧ G.borelSide false = univ ∧ G.borelSide true = {k | k ≠ 1} ∧ G.borelPerfect = {k | k ≠ 1} ∧
      G.borelSide false ≠ G.borelSide true ∧ (G.borelPerfect)ᶜ.Finite := by
  obtain ⟨V, i1, i2, i3, G, h1, h2, h3, h4, h5, h6, -, -, h7, h8, h9, -⟩ := theoremA_realization (d := 3) le_rfl degree_three_admissible
  have h8' : G.borelSide true = {k | k ≠ 1} := h8
  have h7' : G.borelSide false = univ := h7
  have h9' : G.borelPerfect = {k | k ≠ 1} := h9.trans (univ_inter _)
  refine ⟨V, i1, i2, i3, G, h1, h2, h3, h4, h5, h6.trans (coe_multiples 3), h7', h8', h9', ?_, ?_⟩
  · rw [h7', h8']
    exact fun h => (h ▸ mem_univ 1 : (1 : ℕ) ∈ {k | k ≠ 1}) rfl
  · rw [h9']
    refine (finite_singleton 1).subset fun k hk => ?_
    exact not_not.1 hk

end Paper11
