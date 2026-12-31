import Paper11.Paint

/-!
# Paper 11: loads on the named edges (Section 2.1)

A load gives a number of copies to every edge. We write it with the names of the edges. For each of the three kinds of regularity a matching that covers a side
exists exactly if there is a load of this kind with the right sums.
-/

namespace Paper11

open Set Paper3 Filter Topology

variable {I X C : Type} [TopologicalSpace X]

/-- A load on the named edges. -/
structure IsLoad (M : Sys I X) (f : I → X → ℕ) : Prop where
  off : ∀ i x, x ∉ M.act i → f i x = 0
  inv : ∀ i, ∀ x ∈ M.act i, f i (M.t i x) = f i x

/-- A load that covers side `s` with `k` copies: the sums are at least `k` on side `s` and at most `k` on the other side. -/
structure Covers [Fintype I] (M : Sys I X) (side : X → Bool) (s : Bool) (k : ℕ) (f : I → X → ℕ) : Prop extends IsLoad M f where
  source : ∀ x, side x = s → k ≤ ∑ i, f i x
  target : ∀ x, side x = !s → ∑ i, f i x ≤ k

/-- A load with all sums equal to `k`. -/
structure Perfect [Fintype I] (M : Sys I X) (k : ℕ) (f : I → X → ℕ) : Prop extends IsLoad M f where
  total : ∀ x, ∑ i, f i x = k

/-- The property of the three kinds of regularity that we use: combinations with locally constant data are allowed. -/
structure IsReg (R : ∀ {α : Type}, (X → α) → Prop) : Prop where
  comb : ∀ {α β γ : Type} [Countable β] (F : α → β → γ) {a : X → α} {b : X → β}, IsLocallyConstant a → R b → R fun x => F (a x) (b x)
  pi : ∀ {J : Type} [Finite J] {f : J → X → ℕ}, (∀ j, R (f j)) → R fun x j => f j x

theorem isReg_clopen : IsReg (X := X) fun f => IsLocallyConstant f :=
  ⟨fun F _ _ ha hb => ha.comp₂ hb F, fun h => locallyConstant_pi h⟩

theorem isReg_borel [MeasurableSpace X] [BorelSpace X] : IsReg (X := X) fun f => IsBorelMap f where
  comb {α β γ} _ F a b ha hb v := by
    rw [show (fun x => F (a x) (b x)) ⁻¹' {v} = ⋃ w, b ⁻¹' {w} ∩ (fun x => F (a x) w) ⁻¹' {v} by
      ext x
      simp]
    exact MeasurableSet.iUnion fun w => (hb w).inter ((ha.comp fun u => F u w).isClopen_fiber v).2.measurableSet
  pi h := isBorelMap_pi h

theorem isReg_baire : IsReg (X := X) fun f => BaireOne f where
  comb {α β γ} _ F a b ha hb := by
    obtain ⟨c, hc, hlim⟩ := hb
    refine ⟨fun n x => F (a x) (c n x), fun n => ha.comp₂ (hc n) F, fun x => ?_⟩
    filter_upwards [hlim x] with n hn
    rw [hn]
  pi h := BaireOne.pi h

namespace Paint

variable [Fintype I] [Fintype C] {M : Sys I X} (Q : Paint M C) (hM : M.Top) (hF : M.Forest)

open Classical in
/-- The load of the colors from a load of the names. -/
noncomputable def toColors (f : I → X → ℕ) (x : X) (c : C) : ℕ := ∑ i, if x ∈ Q.dom i c then f i x else 0

open Classical in
/-- The load of the names from a load of the colors. -/
noncomputable def toNames (ℓ : X → C → ℕ) (i : I) (x : X) : ℕ := if x ∈ M.act i then ℓ x (Q.col i x) else 0

omit [Fintype C] in
theorem toColors_eq {f : I → X → ℕ} {i : I} {x : X} (hx : x ∈ M.act i) : Q.toColors f x (Q.col i x) = f i x := by
  classical
  rw [toColors, Finset.sum_eq_single i]
  · rw [ite_eq_left ⟨hx, rfl⟩]
  · intro j _ hj
    exact ite_eq_right fun h => hj (Q.proper j i x h.1 hx h.2)
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem sum_toColors {f : I → X → ℕ} (hf : IsLoad M f) (x : X) : ∑ c, Q.toColors f x c = ∑ i, f i x := by
  classical
  simp only [toColors]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ M.act i
  · rw [Finset.sum_eq_single (Q.col i x)]
    · rw [ite_eq_left ⟨hx, rfl⟩]
    · intro c _ hc
      exact ite_eq_right fun h => hc (Eq.symm h.2)
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [hf.off i x hx]
    exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hx h.1

omit [Fintype C] in
theorem valid_toColors {f : I → X → ℕ} (hf : IsLoad M f) : (Q.graph hM hF).ValidLoad (Q.toColors f) where
  off x c hc := Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hc ⟨i, h⟩
  symm x c := by
    rintro ⟨i, hi, rfl⟩
    have h1 : (Q.graph hM hF).turn (Q.col i x) x = M.t i x := Q.turn_eq hM hF hi
    rw [h1, Q.toColors_eq hi]
    have h2 := Q.toColors_eq (f := f) (Sys.t_mem hi)
    rw [Q.col_t i x hi] at h2
    rw [h2, hf.inv i x hi]

omit [Fintype I] [Fintype C] in
theorem isLoad_toNames [Finite I] {ℓ : X → C → ℕ} (hℓ : (Q.graph hM hF).ValidLoad ℓ) : IsLoad M (Q.toNames ℓ) where
  off i x hx := ite_eq_right hx
  inv i x hx := by
    rw [toNames, toNames, ite_eq_left (Sys.t_mem hx), ite_eq_left hx, Q.col_t i x hx, ← Q.turn_eq hM hF hx]
    exact hℓ.symm x _ ⟨i, hx, rfl⟩

theorem sum_toNames {ℓ : X → C → ℕ} (hℓ : (Q.graph hM hF).ValidLoad ℓ) (x : X) : ∑ i, Q.toNames ℓ i x = ∑ c, ℓ x c := by
  classical
  rw [← Q.sum_toColors (Q.isLoad_toNames hM hF hℓ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∃ i, x ∈ Q.dom i c
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [Q.toColors_eq hi, toNames, ite_eq_left hi]
  · rw [hℓ.off x c hc]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hc ⟨i, h⟩

omit [Fintype I] [Fintype C] in
theorem locallyConstant_data [Finite I] (hM : M.Top) : IsLocallyConstant fun x => fun i => ((x ∈ M.act i : Prop), Q.col i x) := by
  classical
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 : ∀ i, ∀ᶠ y in 𝓝 x, (y ∈ M.act i ↔ x ∈ M.act i) := fun i => by
    by_cases h : x ∈ M.act i
    · filter_upwards [(hM.clopen i).2.mem_nhds h] with y hy using ⟨fun _ => h, fun _ => hy⟩
    · filter_upwards [(hM.clopen i).1.isOpen_compl.mem_nhds h] with y hy using ⟨fun h' => absurd h' hy, fun h' => absurd h' h⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 fun i => (IsLocallyConstant.iff_eventually_eq _).1 (Q.col_lc i) x] with y h2 h3
  funext i
  exact Prod.ext (propext (h2 i)) (h3 i)

variable {R : ∀ {α : Type}, (X → α) → Prop}

theorem reg_toColors (hM : M.Top) (hR : IsReg R) {f : I → X → ℕ} (hf : ∀ i, R (f i)) : R (Q.toColors f) := by
  classical
  have h1 := hR.comb (fun (a : I → Prop × C) (b : I → ℕ) (c : C) => ∑ i, if (a i).1 ∧ (a i).2 = c then b i else 0) (Q.locallyConstant_data hM) (hR.pi hf)
  refine (congrArg (fun g => R g) (funext fun x => funext fun c => ?_)).mp h1
  exact Finset.sum_congr rfl fun i _ => by congr 1

omit [Fintype I] in
theorem reg_toNames [Finite I] (hM : M.Top) (hR : IsReg R) {ℓ : X → C → ℕ} (hℓ : R ℓ) (i : I) : R (Q.toNames ℓ i) := by
  classical
  have h1 := hR.comb (fun (a : I → Prop × C) (b : C → ℕ) => if (a i).1 then b (a i).2 else 0) (Q.locallyConstant_data hM) hℓ
  refine (congrArg (fun g => R g) (funext fun x => ?_)).mp h1
  rw [toNames]

theorem exists_covers (hR : IsReg R) {s : Bool} {k : ℕ} :
    (∃ ℓ, (Q.graph hM hF).CoversLoad s k ℓ ∧ R ℓ) ↔ ∃ f, Covers M Q.side s k f ∧ ∀ i, R (f i) := by
  constructor
  · rintro ⟨ℓ, h1, h2⟩
    exact ⟨Q.toNames ℓ, ⟨Q.isLoad_toNames hM hF h1.toValidLoad, fun x hx => by rw [Q.sum_toNames hM hF h1.toValidLoad]; exact h1.source x hx,
      fun x hx => by rw [Q.sum_toNames hM hF h1.toValidLoad]; exact h1.target x hx⟩, Q.reg_toNames hM hR h2⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨Q.toColors f, ⟨Q.valid_toColors hM hF h1.toIsLoad, fun x hx => by rw [Q.sum_toColors h1.toIsLoad]; exact h1.source x hx,
      fun x hx => by rw [Q.sum_toColors h1.toIsLoad]; exact h1.target x hx⟩, Q.reg_toColors hM hR h2⟩

theorem exists_perfect (hR : IsReg R) {k : ℕ} : (∃ ℓ, (Q.graph hM hF).PerfectLoad k ℓ ∧ R ℓ) ↔ ∃ f, Perfect M k f ∧ ∀ i, R (f i) := by
  constructor
  · rintro ⟨ℓ, h1, h2⟩
    exact ⟨Q.toNames ℓ, ⟨Q.isLoad_toNames hM hF h1.toValidLoad, fun x => by rw [Q.sum_toNames hM hF h1.toValidLoad]; exact h1.total x⟩,
      Q.reg_toNames hM hR h2⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨Q.toColors f, ⟨Q.valid_toColors hM hF h1.toIsLoad, fun x => by rw [Q.sum_toColors h1.toIsLoad]; exact h1.total x⟩, Q.reg_toColors hM hR h2⟩

/-- **The six lists** in terms of loads on the names (Section 2.1). -/
theorem mem_clopenSide {s : Bool} {k : ℕ} :
    k ∈ (Q.graph hM hF).clopenSide s ↔ ∃ f, Covers M Q.side s k f ∧ ∀ i, IsLocallyConstant (f i) :=
  ((Q.graph hM hF).mem_clopenSide_iff_load s k).trans (Q.exists_covers hM hF isReg_clopen)

theorem mem_clopenPerfect {k : ℕ} : k ∈ (Q.graph hM hF).clopenPerfect ↔ ∃ f, Perfect M k f ∧ ∀ i, IsLocallyConstant (f i) :=
  ((Q.graph hM hF).mem_clopenPerfect_iff_load k).trans (Q.exists_perfect hM hF isReg_clopen)

theorem mem_borelSide [MeasurableSpace X] [BorelSpace X] {s : Bool} {k : ℕ} :
    k ∈ (Q.graph hM hF).borelSide s ↔ ∃ f, Covers M Q.side s k f ∧ ∀ i, IsBorelMap (f i) :=
  ((Q.graph hM hF).mem_borelSide_iff_load s k).trans (Q.exists_covers hM hF isReg_borel)

theorem mem_baireSide {s : Bool} {k : ℕ} :
    k ∈ (Q.graph hM hF).baireSide s ↔ ∃ f, Covers M Q.side s k f ∧ ∀ i, BaireOne (f i) :=
  ((Q.graph hM hF).mem_baireSide_iff_load s k).trans (Q.exists_covers hM hF isReg_baire)

/-! ### Degrees -/

open Classical in
/-- The number of colors at a vertex is the number of named edges. -/
theorem regular {d : ℕ} (h : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) : (Q.graph hM hF).Regular d := fun x => by
  have h1 : ∀ i j, i ∈ Finset.univ.filter (fun i => x ∈ M.act i) → j ∈ Finset.univ.filter (fun i => x ∈ M.act i) → Q.col i x = Q.col j x → i = j :=
    fun i j hi hj => Q.proper i j x (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  rw [← h x, ← Finset.card_image_of_injOn (f := fun i => Q.col i x) fun i hi j hj hij => h1 i j hi hj hij]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact Iff.rfl

end Paint

end Paper11
