import Paper5.ShapeGreedy

/-! # §9.4. Continuous equivariant copying at admissible centers

All decisions about locations use the base B alone. The records to be
copied may depend on the full input W, for example B × Z_d. Only
admissible sites require coverage, and sites far from every selected
center keep their old records.
-/

noncomputable section
namespace Paper6.Flow
open Classical Paper5.Reduction Filter Topology

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {S : Finset Γ} (D : Proper S) (s : ℕ)

/-- One selector for all the pairs (k,d) at this stage. -/
structure Sites where
  N : B → Set Γ
  cl : ∀ i, IsClopen {b | i ∈ N b}
  eqv : ∀ (g : Γ) b i, i ∈ N (g • b) ↔ g⁻¹*i ∈ N b
  sep : ∀ b, ∀ i ∈ N b, ∀ j ∈ N b, i ≠ j → s < D.d i j

theorem sites [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
    (hf : Paper1.IsFreeAction Γ B) (U : Set B) (hu : IsClopen U) :
    ∃ H : Sites (B := B) D s, (∀ b, ∀ i ∈ H.N b, i⁻¹ • b ∈ U) ∧
      ∀ b (v : Γ), v⁻¹ • b ∈ U → ∃ i ∈ H.N b, D.d v i ≤ s := by
  obtain ⟨N,h,cl,eq,sep,cov⟩ := Shapes.separated_fresh D hf s
    (fun b => {v | v⁻¹ • b ∈ U}) (fun v => hu.preimage (continuous_const_smul v⁻¹))
    (fun g b x => by simp [mul_smul])
  exact ⟨⟨N,cl,eq,sep⟩,fun b _ hi => h b hi,cov⟩

namespace Sites
variable {D s} (H : Sites (B := B) D s) (ρ : ℕ)

/-- Near the root read a finite set of centers. -/
def choices (b : B) : Finset Γ :=
  (D.finite 1 ρ).toFinset.filter fun a => a ∈ H.N b

theorem mem_choices (b : B) (a : Γ) :
    a ∈ H.choices ρ b ↔ D.d 1 a ≤ ρ ∧ a ∈ H.N b := by
  simp [choices]

theorem choices_local : IsLocallyConstant (H.choices ρ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  have h : ∀ᶠ t in 𝓝 b, ∀ a ∈ (D.finite 1 ρ).toFinset, a ∈ H.N t ↔ a ∈ H.N b := by
    refine (eventually_all_finset _).mpr fun a _ => ?_
    by_cases ha : a ∈ H.N b
    · filter_upwards [(H.cl a).isOpen.mem_nhds ha] with t ht
      exact iff_of_true ht ha
    filter_upwards [(H.cl a).isClosed.isOpen_compl.mem_nhds ha] with t ht
    exact iff_of_false ht ha
  exact h.mono fun _ ht => Finset.filter_congr ht

theorem unique (room : 2*ρ ≤ s) (b : B) {i j : Γ}
    (hi : i ∈ H.choices ρ b) (hj : j ∈ H.choices ρ b) : i = j := by
  obtain ⟨a,c⟩ := (H.mem_choices ρ b i).mp hi
  obtain ⟨d,e⟩ := (H.mem_choices ρ b j).mp hj
  by_contra ne
  have h := H.sep b i c j e ne
  have t := D.triangle i 1 j
  rw [D.symm i 1] at t
  omega

variable {W L : Type} [TopologicalSpace W] [MulAction Γ W] [ContinuousConstSMul Γ W]
  [TopologicalSpace L]

/-- Copy the single-site observation after recentering at the selected
point. The old map is specified by its root coordinate. -/
theorem paste (room : 2*ρ ≤ s) (base : C(W,B)) (hb : ∀ (g : Γ) w, base (g • w) = g • base w)
    (old : C(W,L)) (install : C(W,Γ → L)) :
    ∃ a : C(W,Γ → L), (∀ (g : Γ) w v, a (g • w) (g*v) = a w v) ∧
      (∀ w v, (∀ i ∈ H.N (base w), ρ < D.d v i) → a w v = old (v⁻¹ • w)) ∧
      ∀ w, ∀ i ∈ H.N (base w), ∀ v, D.d v i ≤ ρ → a w v = install (i⁻¹ • w) (i⁻¹*v) := by
  let obs (t : Finset Γ) (w : W) :=
    if h : t.Nonempty then install (h.choose⁻¹ • w) h.choose⁻¹ else old w
  have co (t) : Continuous (obs t) := by
    by_cases h : t.Nonempty
    · simp only [obs,dite_eq_left h]
      exact (continuous_apply _).comp (install.continuous.comp (continuous_const_smul _))
    simpa only [obs,dite_eq_right h] using old.continuous
  let root := fun w => obs (H.choices ρ (base w)) w
  have cr : Continuous root := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    apply (co (H.choices ρ (base w))).continuousAt.congr
    filter_upwards [((H.choices_local ρ).comp_continuous base.continuous).eventually_eq w] with z hz
    change H.choices ρ (base z) = H.choices ρ (base w) at hz
    simp only [root,hz]
  let a (w : W) (v : Γ) := root (v⁻¹ • w)
  refine ⟨⟨a,continuous_pi fun v => cr.comp (continuous_const_smul v⁻¹)⟩,?_,?_,?_⟩
  · intro g w v
    simp [a,mul_smul]
  · intro w v h
    have hn : ¬(H.choices ρ (base (v⁻¹ • w))).Nonempty := by
      rintro ⟨i,hi⟩
      rw [hb,H.mem_choices,H.eqv,inv_inv] at hi
      apply (h (v*i) hi.2).not_ge
      simpa using (D.left v 1 i).trans_le hi.1
    exact dite_eq_right hn
  · intro w i hi v h
    have hm : v⁻¹*i ∈ H.choices ρ (base (v⁻¹ • w)) := by
      rw [hb,H.mem_choices,H.eqv,inv_inv,mul_inv_cancel_left]
      exact ⟨by simpa using (D.left v⁻¹ v i).trans_le h,hi⟩
    have hn : (H.choices ρ (base (v⁻¹ • w))).Nonempty := ⟨_,hm⟩
    have eq := H.unique ρ room _ hn.choose_spec hm
    simp only [ContinuousMap.coe_mk,a,root,obs,dite_eq_left hn,eq,mul_inv_rev,inv_inv,
      mul_smul,smul_inv_smul]

end Sites
end Paper6.Flow
