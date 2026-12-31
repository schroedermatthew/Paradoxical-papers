import Mathlib.Data.Finsupp.Encodable
import Paper6.FlowLocal

/-! # §9.3. Uniform bounds after a single insertion -/

noncomputable section
namespace Paper6.Flow.Tentative
open Classical Finset Filter Topology Relation Paper5.Reduction

variable {Z V E : Type} [TopologicalSpace Z] (D : Tentative Z V E)

theorem correction_exists (z : Z) (h : ∃ u, D.success z u) :
    ∃ a : E →₀ ℤ, D.success z (D.shifted a z) := by
  obtain ⟨u,hu⟩ := h
  have fin : (Function.support (fun e => u e - D.f z e)).Finite :=
    hu.2.1.1.subset fun e he eq => he (sub_eq_zero.mpr eq.symm)
  refine ⟨Finsupp.ofSupportFinite _ fin,?_⟩
  have eq : D.shifted (Finsupp.ofSupportFinite _ fin) z = u := by
    funext e
    simp [shifted,Finsupp.ofSupportFinite_coe]
  rwa [eq]

/-- The least successful index is locally constant: only indices up to
the one chosen here must pass the same tests in a neighborhood. -/
theorem index_local (b : ℕ → E →₀ ℤ) (h : ∀ z, ∃ n, D.success z (D.shifted (b n) z)) :
    IsLocallyConstant fun z => Nat.find (h z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hs : ∀ᶠ t in 𝓝 z, ∀ n ∈ range (Nat.find (h z) + 1),
      D.success t (D.shifted (b n) t) = D.success z (D.shifted (b n) z) :=
    (eventually_all_finset _).mpr fun n _ => (D.success_local (b n)).eventually_eq z
  filter_upwards [hs] with t ht
  have le : Nat.find (h t) ≤ Nat.find (h z) := by
    apply Nat.find_min' (h t)
    rw [ht _ (mem_range.mpr (Nat.lt_succ_self _))]
    exact Nat.find_spec (h z)
  refine le_antisymm le (Nat.find_min' (h z) ?_)
  rw [← ht _ (mem_range.mpr (Nat.lt_succ_of_le le))]
  exact Nat.find_spec (h t)

/-- The pointwise repairs give one continuous choice with support
contained in a common finite set. -/
theorem continuous_repair [Countable E] [CompactSpace Z]
    (h : ∀ z, ∃ u, D.success z u) :
    ∃ u : Z → E → ℤ, Continuous u ∧ (∀ z, D.success z (u z)) ∧
      ∃ T : Finset E, ∀ z, ∀ e ∉ T, u z e = D.f z e := by
  obtain ⟨b,hb⟩ := exists_surjective_nat (E →₀ ℤ)
  have ex (z) : ∃ n, D.success z (D.shifted (b n) z) := by
    obtain ⟨a,ha⟩ := D.correction_exists z (h z)
    obtain ⟨n,rfl⟩ := hb a
    exact ⟨n,ha⟩
  let l := fun z => Nat.find (ex z)
  have hl : IsLocallyConstant l := D.index_local b ex
  refine ⟨fun z => D.shifted (b (l z)) z,?_,fun z => Nat.find_spec (ex z),
    hl.range_finite.toFinset.biUnion (fun n => (b n).support),?_⟩
  · exact continuous_pi fun e => (D.values e).continuous.add
      (hl.comp (fun n => b n e)).continuous
  intro z e he
  have hn : e ∉ (b (l z)).support := fun hm =>
    he (mem_biUnion.mpr ⟨l z,hl.range_finite.mem_toFinset.mpr (Set.mem_range_self z),hm⟩)
  simp [shifted,Finsupp.notMem_support_iff.mp hn]

/-- A free path survives on a neighborhood even when the graph varies. -/
theorem path_near (u : Z → E → ℤ) (hu : Continuous u) (x y : V) (z : Z)
    (h : ReflTransGen ((D.G z).free D.C (D.P z) (u z)) x y) :
    ∃ n, ∀ᶠ t in 𝓝 z, Reach ((D.G t).free D.C (D.P t) (u t)) n x y := by
  induction h with
  | refl => exact ⟨0,Eventually.of_forall fun _ => Reach.refl _ _⟩
  | @tail v w _ e ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨a,b,d,hs,hd,lt⟩ := e
    have lc := (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply d).comp hu)
    refine ⟨n+1,?_⟩
    filter_upwards [hn,(D.protectedSite v).eventually_eq z,(D.protectedSite w).eventually_eq z,
      (D.src d).eventually_eq z,(D.src ((D.G z).rev d)).eventually_eq z,lc.eventually_eq z]
      with t p h1 h2 h3 h4 h5
    refine p.next ⟨fun h => a (h1 ▸ h),fun h => b (h2 ▸ h),d,h3.trans hs,?_,?_⟩
    · rw [Network.dst,D.rev t z,h4]
      exact hd
    · exact lt_of_eq_of_lt h5 lt

/-- The path-length bound is uniform on compact input spaces, for every
finite list of pairs of vertices in the same component. -/
theorem path_bound [CompactSpace Z] (u : Z → E → ℤ) (hu : Continuous u)
    (paths : ∀ z, ∀ x ∉ D.P z, ∀ y ∈ (D.G z).exterior (D.P z) x,
      ReflTransGen ((D.G z).free D.C (D.P z) (u z)) x y)
    (same : ∀ z t, (D.G z).component = (D.G t).component) (L : Finset (V × V)) :
    ∃ n, ∀ z, ∀ p ∈ L, p.1 ∉ D.P z → p.2 ∈ (D.G z).exterior (D.P z) p.1 →
      Reach ((D.G z).free D.C (D.P z) (u z)) n p.1 p.2 := by
  let R (x y : V) (n : ℕ) (z : Z) := x ∉ D.P z → y ∈ (D.G z).exterior (D.P z) x →
    Reach ((D.G z).free D.C (D.P z) (u z)) n x y
  have loc (x y : V) (z : Z) : ∃ n, ∀ᶠ t in 𝓝 z, R x y n t := by
    by_cases h : x ∉ D.P z ∧ y ∈ (D.G z).exterior (D.P z) x
    · obtain ⟨n,hn⟩ := D.path_near u hu x y z (paths z x h.1 y h.2)
      exact ⟨n,hn.mono fun _ p _ _ => p⟩
    refine ⟨0,?_⟩
    filter_upwards [(D.protectedSite x).eventually_eq z,(D.protectedSite y).eventually_eq z]
      with t hx hy
    intro a b
    exact (h ⟨fun e => a (hx.symm ▸ e),by rw [← same t z]; exact b.1,
      fun e => b.2 (hy.symm ▸ e)⟩).elim
  have bound (p : V × V) : ∃ n, ∀ z, R p.1 p.2 n z := by
    choose n hn using loc p.1 p.2
    choose U sub op mem using fun z => mem_nhds_iff.mp (hn z)
    obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U op
      (fun z _ => Set.mem_iUnion.mpr ⟨z,mem z⟩)
    refine ⟨T.sup n,fun z a b => ?_⟩
    obtain ⟨t,ht',h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    exact (sub t h a b).mono (le_sup ht')
  choose n hn using bound
  exact ⟨L.sup n,fun z p hp a b => (hn p z a b).mono (le_sup hp)⟩

end Paper6.Flow.Tentative
