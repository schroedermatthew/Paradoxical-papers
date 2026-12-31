import Paper4.CenterSystem
import Paper4.Lemma12
import Paper4.Construction3m
import Paper4.SystemChoice
import Paper4.CentralChoice

/-!
# Paper 4: the choice of the data in dimension four (Section 9.7, Lemma 12)

Near the reference data the three exclusions of Lemma 12 hold. Close to the reference data there are data in general position, and
near these the words and marks behave as required. Close to such data there are rational data with few edges, for which short words
take the center to different points. All these conditions hold together.
-/

namespace Paper4

open Filter Topology Metric Quaternion
open scoped RealInnerProductSpace Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

variable {a : ℕ}

section Shapes

/-- The rotations, given by pairs of quaternions, and the vectors `w`, `e` and `d`. -/
abbrev FourShape (a : ℕ) := (FourLetter a → ℍ[ℝ] × ℍ[ℝ]) × 𝔽 × 𝔽 × 𝔽

/-- The data with a given shape and given `δ` and `t`, with `b = δ ^ 2`. -/
noncomputable def shapeFour (p : FourShape a × ℝ × ℝ) : FourData a where
  L l := rot4 (p.1.1 l)
  w := p.1.2.1
  e := p.1.2.2.1
  d := p.1.2.2.2
  δ := p.2.1
  b := p.2.1 ^ 2
  t := p.2.2

theorem settles_shapeFour (P : FourShape a) (h : ∀ l, (P.1 l).1 ≠ 0 ∧ (P.1 l).2 ≠ 0) (hE : ‖P.2.2.1‖ < 2) (hD : ‖P.2.2.2‖ < 4) :
    FourSettles (𝓝 P ×ˢ tiny) shapeFour (fun l => rot4 (P.1 l)) P.2.1 P.2.2.1 P.2.2.2 where
  L l x := tendsto_rot4 (h l).1 (h l).2 ((((continuous_apply l).comp continuous_fst).tendsto P).comp tendsto_fst) x
  w := ((continuous_fst.comp continuous_snd).tendsto P).comp tendsto_fst
  e := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto P).comp tendsto_fst
  d := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto P).comp tendsto_fst
  normE := hE
  normD := hD
  δ := (tendsto_tiny.mono_right nhdsWithin_le_nhds).comp tendsto_snd
  pos := tendsto_snd.eventually (tendsto_tiny.eventually self_mem_nhdsWithin)
  t := tendsto_snd.eventually tiny_lt
  b := by
    filter_upwards [tendsto_snd.eventually (tendsto_tiny.eventually self_mem_nhdsWithin)] with ω h1
    exact pow_pos h1 2
  bδ := by
    have h1 : Tendsto (fun ω : FourShape a × ℝ × ℝ => ω.2.1) (𝓝 P ×ˢ tiny) (𝓝 0) :=
      (tendsto_tiny.mono_right nhdsWithin_le_nhds).comp tendsto_snd
    refine h1.congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_tiny.eventually self_mem_nhdsWithin)] with ω h2
    change ω.2.1 = ω.2.1 ^ 2 / ω.2.1
    have h3 : ω.2.1 ≠ 0 := (show (0 : ℝ) < ω.2.1 from h2).ne'
    field_simp

/-- The reference rotations as pairs of quaternions. -/
noncomputable def refQ (α γ : ℝ) : FourLetter a → ℍ[ℝ] × ℍ[ℝ]
  | (.inl _, c) => torusQ (cond c 3 1 * α) (3 * (cond c 3 1 * α))
  | (.inr false, false) => torusQ (Real.arccos (-3 / 5)) (Real.pi / 2)
  | (.inr false, true) => torusQ α (3 * α)
  | (.inr true, c) => torusQ (unitC c * γ) (3 * (unitC c * γ))

theorem rot4_refQ (α γ : ℝ) (l : FourLetter a) : rot4 (refQ α γ l) = refL α γ l := by
  obtain ⟨j | _ | _, c⟩ := l
  · rfl
  · cases c <;> rfl
  · rfl

theorem refQ_ne_zero (α γ : ℝ) (l : FourLetter a) : (refQ α γ l).1 ≠ 0 ∧ (refQ α γ l).2 ≠ 0 := by
  obtain ⟨j | _ | _, c⟩ := l
  · exact torusQ_ne_zero _ _
  · cases c <;> exact torusQ_ne_zero _ _
  · exact torusQ_ne_zero _ _

/-- The translation parts in the scale `t = 1`. -/
noncomputable def tau (w e d : 𝔽) (δ : ℝ) : FourLetter a → 𝔽
  | (.inl _, _) => 0
  | (.inr false, false) => 0
  | (.inr false, true) => δ ^ 2 • w
  | (.inr true, c) => (cond c 1 (-1) : ℝ) • e + δ • d

theorem tau_of_not_shifted (w e d : 𝔽) (δ : ℝ) (l : FourLetter a) (hl : shifted l = false) : tau w e d δ l = 0 := by
  obtain ⟨j | _ | _, c⟩ := l
  · rfl
  · cases c
    · rfl
    · simp [shifted] at hl
  · simp [shifted] at hl

theorem shift_shapeFour (P : FourShape a) (δ t : ℝ) (l : FourLetter a) :
    (shapeFour (P, δ, t)).shift l = t • tau P.2.1 P.2.2.1 P.2.2.2 δ l := by
  obtain ⟨j | _ | _, c⟩ := l
  · exact (smul_zero _).symm
  · cases c
    · exact (smul_zero _).symm
    · exact mul_smul _ _ _
  · rfl

end Shapes

section Squares

theorem rot4_mul_self {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) : rot4 (a * a, b * b) = two4Hom (sqU a, sqU b) := by
  refine LinearIsometryEquiv.ext fun x => emb4_injective ?_
  have h3 : emb4 (two4Hom (sqU a, sqU b) x) = qval (sqU a) * emb4 x * star (qval (sqU b)) := emb4_two4 _ _
  rw [emb4_rot4 (mul_ne_zero ha ha) (mul_ne_zero hb hb), h3]
  have n1 : ‖a * a‖ = normSq a := by rw [norm_mul, normSq_eq_norm_mul_self]
  have n2 : ‖b * b‖ = normSq b := by rw [norm_mul, normSq_eq_norm_mul_self]
  have p1 : normSq a ≠ 0 := normSq_ne_zero.2 ha
  have p2 : normSq b ≠ 0 := normSq_ne_zero.2 hb
  dsimp only
  rw [n1, n2, ← normSq_smul_sqU ha, ← normSq_smul_sqU hb, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, show (normSq a * normSq b)⁻¹ * normSq a * normSq b = 1 by field_simp, one_smul]

theorem detOf_sq {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) : detOf (two4Hom (sqU a, sqU b)) = 1 := by
  have h1 : (sqU a, sqU b) = (unitOf a ha, unitOf b hb) * (unitOf a ha, unitOf b hb) := by
    rw [sqU, dif_neg ha, sqU, dif_neg hb]
    rfl
  rw [h1, _root_.map_mul, detOf_mul, detOf_mul_self]

theorem symm_mem_ratPoints {p : unitQ × unitQ} (h1 : IsRatQ (qval p.1)) (h2 : IsRatQ (qval p.2)) {x : 𝔽} (hx : x ∈ ratPoints (Fin 4)) :
    (two4Hom p).symm x ∈ ratPoints (Fin 4) := by
  have h3 : (two4Hom p).symm = two4Hom p⁻¹ := (_root_.map_inv two4Hom p).symm
  rw [h3]
  have key : ∀ u : unitQ, IsRatQ (qval u) → IsRatQ (qval u⁻¹) := fun u hu => by
    have h4 := isRatQ_word (q := fun _ : Unit => u) (fun _ => hu) (FreeGroup.of ())⁻¹
    rwa [_root_.map_inv, FreeGroup.lift_apply_of] at h4
  exact two4Hom_mem_ratPoints (key _ h1) (key _ h2) hx

/-- **The rational letters.** Close to given quaternions and vectors there are rational ones whose letters satisfy all conditions at
the center. -/
theorem exists_rational_letters (α β : FourLetter a → ℍ[ℝ]) (τ : FourLetter a → 𝔽) (hτ : ∀ l, shifted l = false → τ l = 0) {ε : ℝ}
    (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) : ∃ (A B : FourLetter a → ℍ[ℝ]) (σ : FourLetter a → 𝔽),
      (∀ l, A l ≠ 0 ∧ IsRatQ (A l) ∧ ‖A l - α l‖ < ε) ∧ (∀ l, B l ≠ 0 ∧ IsRatQ (B l) ∧ ‖B l - β l‖ < ε) ∧
      (∀ l, σ l ∈ ratPoints (Fin 4) ∧ ‖σ l - τ l‖ < ε) ∧ (∀ l, shifted l = false → σ l = 0) ∧
      ∀ (g : FourLetter a → 𝔽 ≃ᵢ 𝔽) (t : ℝ), t ≠ 0 → (∀ l x, g l x = two4Hom (sqU (A l), sqU (B l)) x + t • σ l) →
        ∀ n, n + n < L → Spread g (fun l => shifted l = true) L n := by
  let p : FourLetter a → Prop := fun l => shifted l = false
  let f : {l // p l} ⊕ {l // ¬p l} ≃ FourLetter a := Equiv.sumCompl p
  obtain ⟨ac, bc, hac, hbc, hre⟩ := exists_central (fun c : {l // p l} => α c.1) (fun c => β c.1) hε
  obtain ⟨ab, bb, σb, hab, hbb, hσ, O, i₀, hi, N, N', ρ, w, hk, H⟩ := exists_letters (q := fun c => sqU (ac c)) (r := fun c => sqU (bc c))
    (fun c => (hac c).2.1.sqU (hac c).1) (fun c => (hbc c).2.1.sqU (hbc c).1) hre (fun s : {l // ¬p l} => α s.1) (fun s => β s.1)
    (fun s => τ s.1) hε hL
  refine ⟨fun l => Sum.elim ac ab (f.symm l), fun l => Sum.elim bc bb (f.symm l), fun l => Sum.elim (fun _ => 0) σb (f.symm l),
    fun l => ?_, fun l => ?_, fun l => ?_, fun l hl => ?_, fun g t ht hg n hn => ?_⟩
  · obtain ⟨c | s, rfl⟩ := f.surjective l
    · simp only [Equiv.symm_apply_apply]
      exact hac c
    · simp only [Equiv.symm_apply_apply]
      exact hab s
  · obtain ⟨c | s, rfl⟩ := f.surjective l
    · simp only [Equiv.symm_apply_apply]
      exact hbc c
    · simp only [Equiv.symm_apply_apply]
      exact hbb s
  · obtain ⟨c | s, rfl⟩ := f.surjective l
    · simp only [Equiv.symm_apply_apply]
      refine ⟨ratPoints_zero, ?_⟩
      rw [show τ (f (Sum.inl c)) = 0 from hτ _ c.2]
      simpa using hε
    · simp only [Equiv.symm_apply_apply]
      exact hσ s
  · obtain ⟨c | s, rfl⟩ := f.surjective l
    · simp only [Equiv.symm_apply_apply]
      rfl
    · exact absurd hl s.2
  · have h1 := H.spread hk (fun h hh x hx => not_fixed_of_re (fun h hh => (hre h hh).1) h hh x hx) f (g := g) ht (fun z x => ?_)
      le_rfl hn
    · have h2 : (fun l => (f.symm l).isRight = true) = fun l : FourLetter a => shifted l = true := by
        funext l
        obtain ⟨c | s, rfl⟩ := f.surjective l
        · rw [Equiv.symm_apply_apply]
          have h3 : shifted (f (Sum.inl c)) = false := c.2
          rw [h3]
          simp
        · rw [Equiv.symm_apply_apply]
          have h3 : shifted (f (Sum.inr s)) = true := Bool.eq_true_of_not_eq_false s.2
          rw [h3]
          simp
      rwa [h2] at h1
    · rw [hg]
      simp only [Equiv.symm_apply_apply]
      rcases z with c | s
      · change two4Hom (sqU (ac c), sqU (bc c)) (t • x) + t • (0 : 𝔽) = t • two4Hom (sqU (ac c), sqU (bc c)) x
        rw [_root_.map_smul, smul_zero, add_zero]
      · change two4Hom (sqU (ab s), sqU (bb s)) (t • x) + t • σb s = t • (two4Hom (sqU (ab s), sqU (bb s)) x + σb s)
        rw [_root_.map_smul, smul_add]

end Squares

/-- Restricting to rational points preserves all four conclusions of Lemma 12. A missing preimage
at a rational target is already missing in the original set, since each inverse preserves rationality. -/
theorem FourData.Good.rationalTrace {D : FourData a} {S : Set 𝔽} {G : Set (FreeGroup (FourLetter a))}
    (h : D.Good S G) (hrat : ∀ l, D.move l ∈ ratMotions 4) : D.Good (S ∩ ratPoints (Fin 4)) G := by
  let T := S ∩ ratPoints (Fin 4)
  have back {l : FourLetter a} {w y : 𝔽} (hy : y ∈ T) (he : D.move l w = y) (hw : w ∈ S) : w ∈ T :=
    ⟨hw, ((hrat l).2 w).mp (he.symm ▸ hy.2)⟩
  have mark {y : 𝔽} (hm : D.Marked T y) : D.Marked S y :=
    ⟨hm.1.1, fun c w he hw => hm.2 c w he (back hm.1 he hw)⟩
  have bare {y : 𝔽} (hb : D.Bare T y) : D.Bare S y :=
    ⟨hb.1.1, fun w he hw => hb.2 w he (back hb.1 he hw)⟩
  have arrow {c : Bool} {y z : 𝔽} (ha : D.Arrow T c y z) : D.Arrow S c y z :=
    ⟨ha.eq, ha.fst.1, ha.snd.1, fun w he hw => ha.other w he (back ha.fst he hw)⟩
  have walk {l : ℕ} {x : ℕ → 𝔽} {k : ℕ → Kind} (hw : D.Walk T l x k) : D.Walk S l x k := by
    refine ⟨fun i hi => (hw.mem i hi).1, fun i hi => ?_, hw.next⟩
    have hs := hw.step i hi
    generalize k i = t at hs ⊢
    cases t <;> simp only [FourData.StepAt] at hs ⊢
    · exact ⟨hs.1, bare hs.2⟩
    · exact ⟨hs.1, bare hs.2⟩
    · exact arrow hs
    · exact arrow hs
  have res {y : 𝔽} (hr : D.Reserved T y) : D.Reserved S y := by
    obtain ⟨l, x, k, hw, hm, he⟩ := hr
    exact ⟨l, x, k, walk hw, mark hm, he⟩
  refine ⟨?_, fun y hm => h.words y (mark hm), fun y hm w hw => h.marks y (mark hm) w
    fun i => ⟨(hw i).1, mark (hw i).2⟩⟩
  exact ⟨fun x k hw => h.sep.walk x k (walk hw),
    fun l x k hw hm hm' => h.sep.ends l x k (walk hw) (mark hm) (mark hm'),
    fun j y hr => h.sep.rowA j y ⟨res hr.1, res hr.2.1, res hr.2.2⟩,
    fun y hr => h.sep.rowB y ⟨res hr.1, res hr.2.1, res hr.2.2⟩,
    fun y h1 h2 hr => h.sep.rowC y h1.1 h2.1 ⟨res hr.1, res hr.2⟩⟩

/-- **Lemma 12 (near the sphere).** There are rational data, with `0 < δ < 1` and `0 < t < δ ^ 2`, whose translation parts have length at
most `r / 16` and that have the properties in Lemma 10 for a given `L` (`Spread`). For the open and closed balls of radius `r`
and the rational points of the open ball,
they also have the four properties of forced choices and marks (`FourData.Good`): walks have at most 146 edges, they do not join two
marks, no target with three labels has only reserved sources, and different words of the finite set `G` take a mark to different
points, of which at most three are marked. -/
theorem lemma12 (a : ℕ) {r : ℝ} (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {G : Set (FreeGroup (FourLetter a))} (hG : G.Finite) :
    ∃ D : FourData a, (D.b = D.δ ^ 2 ∧ 0 < D.δ ∧ D.δ < 1 ∧ 0 < D.t ∧ D.t < D.δ ^ 2) ∧ (∀ l, D.move l ∈ ratMotions 4) ∧
      (∀ n, n + n < L → Spread D.move (fun l => shifted l = true) L n) ∧ (∀ l, ‖D.shift l‖ ≤ r / 16) ∧
      (∀ S, S = ball 0 r ∨ S = closedBall 0 r → D.Good S G) ∧ D.Good (ball 0 r ∩ ratPoints (Fin 4)) G := by
  obtain ⟨α, γ, -, -, hsep⟩ := exists_separated hr
  -- the reference data
  let P₀ : FourShape a := (refQ α γ, refW, refE4, refD4)
  have h1 : FourApproach (𝓝 P₀ ×ˢ tiny) shapeFour α γ := by
    have h := settles_shapeFour P₀ (refQ_ne_zero α γ) norm_refE4_lt norm_refD4_lt
    have h' : (fun l => rot4 (P₀.1 l)) = refL α γ := funext (rot4_refQ α γ)
    rwa [h'] at h
  have h2 : ∀ᶠ ω in 𝓝 P₀ ×ˢ tiny, ∀ S : Set 𝔽, S = ball 0 r ∨ S = closedBall 0 r → (shapeFour ω).Separated S :=
    eventually_balls fun S hS => hsep h1 (ball_cases hS).1 (ball_cases hS).2
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h2
  -- data in general position close to the reference data
  have h3 : ∀ᶠ P in 𝓝 P₀, ∀ᶠ P' in 𝓝 P, pa P' := eventually_eventually_nhds.2 hpa
  have h4 : ∀ᶠ P : FourShape a in 𝓝 P₀, ‖P.2.2.1‖ < 2 :=
    ((continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto P₀).eventually_lt_const norm_refE4_lt
  obtain ⟨ε, hε, hclose⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
  let G₁ : Set (FreeGroup (FourLetter a)) := G ∪ (fun q : (FreeGroup (FourLetter a) × FreeGroup (FourLetter a)) × Fin 4 =>
    (q.1.2⁻¹ * q.1.1) ^ (q.2 : ℕ)) '' ((G ×ˢ G) ×ˢ Set.univ)
  have hG₁ : G₁.Finite := hG.union (((hG.prod hG).prod Set.finite_univ).image _)
  obtain ⟨p₁, E₁, hp₁, hp₁', hE₁, hgen⟩ := exists_fourGeneral (refQ α γ) (refQ_ne_zero α γ) refE4 hε hG₁
  let P₁ : FourShape a := (p₁, refW, E₁, refD4)
  have h5 : dist P₁ P₀ < ε := by
    refine max_lt ((dist_pi_lt_iff hε).2 fun l => ?_) (max_lt ?_ (max_lt ?_ ?_))
    · refine max_lt ?_ ?_
      · rw [dist_eq_norm]
        exact (hp₁' l).1
      · rw [dist_eq_norm]
        exact (hp₁' l).2
    · exact (dist_self _).trans_lt hε
    · exact (dist_eq_norm _ _).trans_lt hE₁
    · exact (dist_self _).trans_lt hε
  obtain ⟨h6, h7⟩ := hclose h5
  have h8 := settles_shapeFour P₁ hp₁ h7 norm_refD4_lt
  have h9 : ∀ᶠ ω in 𝓝 P₁ ×ˢ tiny, (∀ l, ‖(shapeFour ω).shift l‖ ≤ r / 16) ∧
      ∀ S : Set 𝔽, S = ball 0 r ∨ S = closedBall 0 r → (shapeFour ω).Good S G := by
    refine Filter.Eventually.and (eventually_all.2 fun l => ?_) (eventually_balls fun S hS => ?_)
    · refine ((h8.shift l).norm).eventually_le_const ?_
      rw [norm_zero]
      positivity
    · filter_upwards [h8.words (ball_cases hS).1 (ball_cases hS).2 hr hG hgen
          (fun g hg g' hg' k => Or.inr ⟨((g, g'), k), ⟨⟨hg, hg'⟩, trivial⟩, rfl⟩),
        h8.marks (ball_cases hS).1 (ball_cases hS).2 hr hG (fun w hw hwG z hz => hgen w hw (fun i => Or.inl (hwG i)) z hz),
        tendsto_fst.eventually h6, tendsto_snd.eventually hpb] with ω h11 h12 h13 h14
      exact ⟨hP h13 h14 S hS, h11, h12⟩
  obtain ⟨pa', hpa', pb', hpb', hP'⟩ := eventually_prod_iff.1 h9
  have hsmall : ∀ᶠ p in tiny, p.1 < 1 := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_tiny).eventually_lt_const one_pos
  obtain ⟨δ, hδ, hδt'⟩ := exists_of_tiny (hpb'.and hsmall)
  have hδt : ∀ t, 0 < t → t < δ ^ 2 → pb' (δ, t) := fun t h h' => (hδt' t h h').1
  -- rational data close to these data
  choose A₀ hA₀ using fun l => exists_mul_self (p₁ l).1
  choose B₀ hB₀ using fun l => exists_mul_self (p₁ l).2
  let back : (FourLetter a → ℍ[ℝ]) × (FourLetter a → ℍ[ℝ]) × (FourLetter a → 𝔽) → FourShape a := fun q =>
    (fun l => (q.1 l * q.1 l, q.2.1 l * q.2.1 l), (δ ^ 2)⁻¹ • q.2.2 lS, (1 / 2 : ℝ) • (q.2.2 (lC true) - q.2.2 (lC false)),
      (2 * δ)⁻¹ • (q.2.2 (lC true) + q.2.2 (lC false)))
  have hback : Continuous back := by fun_prop
  have hback₁ : back (A₀, B₀, tau refW E₁ refD4 δ) = P₁ := by
    refine Prod.ext (funext fun l => Prod.ext (hA₀ l) (hB₀ l)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (δ ^ 2)⁻¹ • δ ^ 2 • refW = refW
      exact inv_smul_smul₀ (pow_pos hδ 2).ne' _
    · change (1 / 2 : ℝ) • (((1 : ℝ) • E₁ + δ • refD4) - ((-1 : ℝ) • E₁ + δ • refD4)) = E₁
      module
    · change (2 * δ)⁻¹ • (((1 : ℝ) • E₁ + δ • refD4) + ((-1 : ℝ) • E₁ + δ • refD4)) = refD4
      rw [inv_smul_eq_iff₀ (mul_pos two_pos hδ).ne']
      module
  have htau : ∀ (q₁ q₂ : FourLetter a → ℍ[ℝ]) (σ : FourLetter a → 𝔽), (∀ l, shifted l = false → σ l = 0) → ∀ l,
      tau (back (q₁, q₂, σ)).2.1 (back (q₁, q₂, σ)).2.2.1 (back (q₁, q₂, σ)).2.2.2 δ l = σ l := by
    intro q₁ q₂ σ hσ l
    have h15 : δ * (2 * δ)⁻¹ = 1 / 2 := by field_simp
    obtain ⟨j | _ | _, c⟩ := l
    · exact (hσ _ rfl).symm
    · cases c
      · exact (hσ _ rfl).symm
      · change δ ^ 2 • (δ ^ 2)⁻¹ • σ lS = σ lS
        exact smul_inv_smul₀ (pow_pos hδ 2).ne' _
    · cases c
      · change (-1 : ℝ) • (1 / 2 : ℝ) • (σ (lC true) - σ (lC false)) + δ • (2 * δ)⁻¹ • (σ (lC true) + σ (lC false)) = σ (lC false)
        rw [smul_smul δ, h15]
        module
      · change (1 : ℝ) • (1 / 2 : ℝ) • (σ (lC true) - σ (lC false)) + δ • (2 * δ)⁻¹ • (σ (lC true) + σ (lC false)) = σ (lC true)
        rw [smul_smul δ, h15]
        module
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 ((hback.tendsto' _ _ hback₁).eventually hpa')
  obtain ⟨A, B, σ, hA, hB, hσ, hσ₀, hspread⟩ := exists_rational_letters A₀ B₀ (tau refW E₁ refD4 δ)
    (tau_of_not_shifted refW E₁ refD4 δ) hη hL
  have h14 : pa' (back (A, B, σ)) := by
    refine hη' (max_lt ((dist_pi_lt_iff hη).2 fun l => ?_) (max_lt ((dist_pi_lt_iff hη).2 fun l => ?_) ((dist_pi_lt_iff hη).2 fun l => ?_)))
    · exact (dist_eq_norm _ _).trans_lt (hA l).2.2
    · exact (dist_eq_norm _ _).trans_lt (hB l).2.2
    · exact (dist_eq_norm _ _).trans_lt (hσ l).2
  obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (pow_pos hδ 2)
  have hmove : ∀ l x, (shapeFour (back (A, B, σ), δ, (t : ℝ))).move l x = two4Hom (sqU (A l), sqU (B l)) x + (t : ℝ) • σ l := by
    intro l x
    rw [FourData.move_apply, shift_shapeFour, htau A B σ hσ₀, ← rot4_mul_self (hA l).1 (hB l).1]
    rfl
  obtain ⟨h15, h16⟩ := hP' h14 (hδt t ht0 ht1)
  have r1 : ∀ l, IsRatQ (qval (sqU (A l))) := fun l => (hA l).2.1.sqU (hA l).1
  have r2 : ∀ l, IsRatQ (qval (sqU (B l))) := fun l => (hB l).2.1.sqU (hB l).1
  have hrat : ∀ l, (shapeFour (back (A, B, σ), δ, (t : ℝ))).move l ∈ ratMotions 4 := fun l =>
    mem_ratMotions_of_eq (hmove l) (detOf_sq (hA l).1 (hB l).1) (fun x hx => two4Hom_mem_ratPoints (r1 l) (r2 l) hx)
      (fun x hx => symm_mem_ratPoints (r1 l) (r2 l) hx) (ratPoints_smul t (hσ l).1)
  exact ⟨shapeFour (back (A, B, σ), δ, (t : ℝ)), ⟨rfl, hδ, (hδt' t ht0 ht1).2, ht0, ht1⟩,
    hrat, hspread _ t ht0.ne' hmove, h15, h16, (h16 _ (Or.inl rfl)).rationalTrace hrat⟩

end Paper4
