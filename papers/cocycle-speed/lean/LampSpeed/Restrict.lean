import LampSpeed.Binary

/-! A sequence of finite Borel partitions whose names eventually agree
along every orbit almost surely gives a Borel exhaustion on an invariant
conull subspace. Taking common tails makes the exhaustion increasing. -/

open MeasureTheory Set Filter
noncomputable section
namespace LampSpeed

section Tails

variable {G X Y : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableSpace Y]

/-- Equality first, then agreement of all names starting at n. -/
private def tailPartitions (P : ℕ → X → Y) : ℕ → Setoid X
  | 0 => Setoid.ker id
  | n+1 =>
    { r := fun x y => ∀ m, n ≤ m → P m x = P m y
      iseqv := ⟨fun _ _ _ => rfl, fun h m hm => (h m hm).symm,
        fun h k m hm => (h m hm).trans (k m hm)⟩ }

private def tailExhaustion [MeasurableEq X] [MeasurableEq Y]
    (P : ℕ → X → Y) (hm : ∀ n, Measurable (P n))
    (hc : ∀ n x, {y | P n x = P n y}.Finite)
    (ho : ∀ n x y, P n x = P n y → ∃ g : G, g • x = y)
    (ha : ∀ x, ∀ g : G, ∀ᶠ n in atTop, P n x = P n (g • x))
    (hf : ∀ x : X, ∀ g : G, g • x = x → g = 1) : Binary.Exhaustion G X where
  H := tailPartitions P
  borel n := by
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ n =>
      apply Measurable.setOf
      exact Measurable.forall fun m => measurable_const.imp
        (((hm m).comp measurable_fst).eq ((hm m).comp measurable_snd))
  finite n x := by
    cases n with
    | zero => exact (finite_singleton x).subset fun _ h => Eq.symm h
    | succ n => exact (hc n x).subset fun y h => h n le_rfl
  initial _ _ h := h
  step n x y h := by
    cases n with
    | zero =>
      have e : x = y := h
      exact fun _ _ => congrArg _ e
    | succ n => exact fun m hm => h m (le_trans (Nat.le_succ n) hm)
  orbit x y := by
    constructor
    · rintro ⟨n,h⟩
      cases n with
      | zero => exact ⟨1,(one_smul _ x).trans h⟩
      | succ n => exact ho n x y (h n le_rfl)
    · rintro ⟨g,rfl⟩
      obtain ⟨n,hn⟩ := eventually_atTop.mp (ha x g)
      exact ⟨n+1,hn⟩
  free := hf

section Transfer

variable [MulAction G Y] {μ : Measure X} {ν : Measure Y} {f : Y → X}

private theorem pull_preserving (hf : MeasurableEmbedding f) (hμ : ν.map f = μ)
    (hc : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (g : G) : MeasurePreserving (fun y : Y => g • y) ν ν := by
  have he : f ∘ (fun y : Y => g • y) = (fun x : X => g • x) ∘ f := funext (hc g)
  have hm : Measurable (fun y : Y => g • y) :=
    hf.measurable_comp_iff.mp (he.symm ▸ (hp g).measurable.comp hf.measurable)
  refine ⟨hm,hf.map_injective ?_⟩
  rw [Measure.map_map hf.measurable hm,he,← Measure.map_map (hp g).measurable hf.measurable,
    hμ,(hp g).map_eq]

private theorem pull_ergodic (hf : MeasurableEmbedding f) (hμ : ν.map f = μ)
    (hc : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (he : ErgodicSMul G X μ) : ErgodicSMul G Y ν := by
  let : SMulInvariantMeasure G Y ν := ⟨fun g _ hs =>
    (pull_preserving hf hμ hc hp g).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨?_⟩
  intro s hs hi
  have tr (p : X → Prop) : (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ y ∂ν, p (f y) := by
    rw [← hμ,hf.ae_map_iff]
  have mem (y : Y) : f y ∈ f '' s ↔ y ∈ s :=
    Set.ext_iff.mp (preimage_image_eq s hf.injective) y
  have hi' (g : G) : (fun x : X => g • x) ⁻¹' (f '' s) =ᵐ[μ] f '' s := by
    apply (tr _).mpr
    filter_upwards [hi g] with y hy
    change (g • f y ∈ f '' s) ↔ (f y ∈ f '' s)
    rw [← hc,mem,mem]
    exact hy
  have h := he.aeconst_of_forall_preimage_smul_ae_eq (hf.measurableSet_image.mpr hs) hi'
  rw [eventuallyEmptyOrUniv_iff] at h ⊢
  simpa only [tr,mem] using h

end Transfer
end Tails

/-- Restrict to a common invariant conull Borel set, then take the
increasing sequence of finite relations defined by equal tails. -/
theorem restrict_free {G X : Type} [Group G] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (he : ErgodicSMul G X μ)
    (hf : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1)
    (P : ℕ → X → X) (hm : ∀ n, Measurable (P n))
    (hc : ∀ n x, {y | P n x = P n y}.Finite)
    (ho : ∀ n x y, P n x = P n y → ∃ g : G, g • x = y)
    (ha : ∀ᵐ x ∂μ, ∀ g : G, ∀ᶠ n in atTop, P n x = P n (g • x)) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : MulAction G Y) (ν : Measure Y),
      StandardBorelSpace Y ∧ IsProbabilityMeasure ν ∧ MeasurableConstSMul G Y ∧
      (∀ g : G, MeasurePreserving (fun y : Y => g • y) ν ν) ∧
      ErgodicSMul G Y ν ∧ Nonempty (Binary.Exhaustion G Y) := by
  obtain ⟨B,hsub,hB,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hf.and ha))
  let S := {x : X | ∀ g : G, g • x ∉ B}
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun g => ((measurable_const_smul g) hB).compl
  have hs : ∀ᵐ x ∂μ, x ∈ S := ae_all_iff.mpr fun g =>
    (hp g).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hnull)
  have inv (g : G) (x : S) : g • (x:X) ∈ S := fun t => by
    rw [← mul_smul]
    exact x.property (t*g)
  let act : MulAction G S :=
    { smul := fun g x => ⟨g • (x:X),inv g x⟩
      one_smul := fun x => Subtype.ext (one_smul _ (x:X))
      mul_smul := fun g t x => Subtype.ext (mul_smul g t (x:X)) }
  let f : S → X := Subtype.val
  have emb : MeasurableEmbedding f := MeasurableEmbedding.subtypeVal ms
  let ν := μ.comap f
  have hμ : ν.map f = μ := by
    rw [show ν = μ.comap f from rfl,emb.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    exact hs.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have prob : IsProbabilityMeasure ν := by
    constructor
    have h := emb.map_apply ν univ
    rw [hμ,measure_univ,preimage_univ] at h
    exact h.symm
  have com (g : G) (y : S) : f (g • y) = g • f y := rfl
  have good (x : S) : (∀ g : G, g • f x = f x → g = 1) ∧
      (∀ g : G, ∀ᶠ n in atTop, P n (f x) = P n (g • f x)) := by
    by_contra bad
    exact x.property 1 (by rw [one_smul]; exact hsub bad)
  let : StandardBorelSpace S := ms.standardBorel
  have pmp := pull_preserving emb hμ com hp
  refine ⟨S,inferInstance,act,ν,inferInstance,prob,⟨fun g => (pmp g).measurable⟩,
    pmp,pull_ergodic emb hμ com hp he,⟨?_⟩⟩
  refine tailExhaustion (fun n => P n ∘ f) (fun n => (hm n).comp emb.measurable)
    (fun n x => (hc n (f x)).preimage emb.injective.injOn) ?_
    (fun x => (good x).2) (fun x g h => (good x).1 g (congrArg f h))
  intro n x y e
  obtain ⟨g,hg⟩ := ho n (f x) (f y) e
  exact ⟨g,emb.injective hg⟩

end LampSpeed
