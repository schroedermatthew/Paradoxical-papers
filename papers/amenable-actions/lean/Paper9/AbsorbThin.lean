import Paper9.AbsorbBranch

/-! §6.2. Interleaving the binary digits with a single movable marker
gives countably many disjoint copies of identical invariant measure.
Thus one may require thinness without estimating vertex heights. -/

open Set MeasureTheory Topology
namespace Paper9.Absorb

def tag (i : ℕ) (u : Bits) (n : ℕ) : Bool :=
  if n % 2 = 0 then u (n / 2) else decide (n = 2*i+1)

lemma tag_cont (i : ℕ) : Continuous (tag i) := by
  apply continuous_pi
  intro n
  exact continuous_if_const _ (fun _ => continuous_apply _) (fun _ => continuous_const)

lemma tag_inj (i : ℕ) : Function.Injective (tag i) := by
  intro u v e
  funext n
  simpa [tag] using congrFun e (2*n)

lemma tag_separate {i j : ℕ} {u v : Bits} (h : tag i u = tag j v) : i = j := by
  have eq := congrFun h (2*i+1)
  simp [tag] at eq
  omega

lemma tag_iff (u v : Bits) : E0 (tag 0 u) (tag 0 v) ↔ E0 u v := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun j hj => by simpa [tag] using h (2*j) (by omega)⟩
  · rintro ⟨n,h⟩
    exact ⟨2*n,fun j hj => by simp only [tag,h (j/2) (by omega)]⟩

lemma tag_tail (i : ℕ) (u : Bits) : E0 (tag 0 u) (tag i u) := by
  refine ⟨2*i+2,fun n h => ?_⟩
  simp [tag,show n ≠ 1 by omega, show n ≠ 2*i+1 by omega]

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : X → X → Prop} {Y : Set X}

lemma thin_range {q : Bits → X} (cq : Continuous q) (iq : Function.Injective q)
    (eq : ∀ u v, R (q u) (q v) ↔ E0 u v) : Thin R (range (q ∘ tag 0)) := by
  intro μ hp hi
  let f (i : ℕ) := q ∘ tag i
  have cf (i) : Continuous (f i) := cq.comp (tag_cont i)
  have inj (i) : Function.Injective (f i) := iq.comp (tag_inj i)
  have ms (i) : MeasurableSet (range (f i)) :=
    (isCompact_range (cf i)).isClosed.measurableSet
  let e : Bits ≃ₜ range (f 0) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective _ (inj 0)) ((cf 0).subtype_mk _)
  have same (i) : μ (range (f i)) = μ (range (f 0)) := by
    rw [← e.symm.surjective.range_comp (f i)]
    apply hi _ (ms 0) _ ((cf i).comp e.symm.continuous).measurable
      ((inj i).comp e.symm.injective)
    intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    rw [Function.comp_apply,e.symm_apply_apply]
    exact (eq _ _).mpr (tag_tail i u)
  have dis : Pairwise (Function.onFun Disjoint (fun i => range (f i))) := by
    intro i j n
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,h⟩
    exact n (tag_separate (iq h.symm))
  by_contra pos
  have h := measure_iUnion (μ := μ) dis ms
  simp_rw [same] at h
  rw [ENNReal.tsum_const_eq_top_of_ne_zero pos] at h
  exact measure_ne_top _ _ h

variable [CompactSpace X] [PerfectSpace X] [TotallyDisconnectedSpace X] [Nonempty X]

theorem sparse_copy (hr : MinimalAF R) (hy : IsClosed Y) (sp : Sparse R Y) :
    ∃ q : Bits → X, Continuous q ∧ Function.Injective q ∧
      (∀ u v, R (q u) (q v) ↔ E0 u v) ∧ (∀ u, q u ∉ sat R Y) ∧ Thin R (range q) := by
  obtain ⟨A⟩ := exhaustion hr.af
  obtain ⟨a,start,s⟩ := stages A hr hy sp
  choose q hq using limit_exists s
  have cq := continuous_path s start hq
  have iq : Function.Injective q := by
    intro u v e
    funext n
    exact (s n).sep _ _ _ (hq u _) _ (hq v _) (by rw [e]; exact (A.tower n).equiv.refl _)
  have eq := path_iff s hq
  have miss (u) : q u ∉ sat R Y := by
    rintro ⟨y,hy,r⟩
    obtain ⟨n,h⟩ := (A.union _ _).mp r
    exact (s n).miss u _ (hq u _) ⟨y,hy,h⟩
  exact ⟨q ∘ tag 0,cq.comp (tag_cont 0),iq.comp (tag_inj 0),
    fun u v => (eq _ _).trans (tag_iff u v),fun _ => miss _,thin_range cq iq eq⟩

/-- Lemma 13. Split first to make the forbidden set sparse. The
binary copy misses the saturation, where the two relations agree. -/
theorem thin_copy (split : Splitting X) : ThinCopy X := by
  intro R hr Y hy ty
  obtain ⟨S,hs⟩ := split hr hy ty
  obtain ⟨q,cq,iq,eq,miss,thin⟩ := sparse_copy hs.af hy hs.sparse
  refine ⟨q,cq,iq,fun u v => ?_,by rw [hs.sat_eq]; exact miss,
    fun μ hp hi => thin μ hp ((hs.measures μ hp).mpr hi)⟩
  refine Iff.trans ⟨fun h => ?_,fun h => hs.sub h⟩ (eq u v)
  by_contra n
  exact miss u (hs.supported h n).1

end Paper9.Absorb
