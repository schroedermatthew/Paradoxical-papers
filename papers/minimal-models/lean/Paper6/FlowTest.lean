import Paper6.Projections

/-! # §9. Combining the maps on the very same test space

At a fixed stage the map to the empty set of rows records the common base,
marks and labels. All divisors must give the same map on these data.
-/

namespace Paper6.Diagram
open Paper5 Set Topology

variable {Y : Type} [TopologicalSpace Y] {X : Rows → Type}
  [∀ I, TopologicalSpace (X I)] [CompactSpace Y] [∀ I, T2Space (X I)]
  (P : Diagram Y X)

/-- Amalgamate single-row values over one common point. -/
theorem finite_splice (hs : P.CanSplice) (F : Finset ℕ+) (c : X ∅)
    (a : ∀ k ∈ F, X {k}) (hc : ∀ k hk, P.drop (empty_subset _) (a k hk) = c) :
    ∃ y, P.q ∅ y = c ∧ ∀ k (hk : k ∈ F), P.q {k} y = a k hk := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := P.onto _ c
    exact ⟨y,hy,by simp⟩
  | @insert k F _ ih =>
    obtain ⟨y,hy,ha⟩ := ih (fun j hj => a j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz⟩ := P.onto _ (a k (Finset.mem_insert_self _ _))
    have hz' := hc k (Finset.mem_insert_self _ _)
    rw [← hz,P.drop_q] at hz'
    obtain ⟨t,ht,l,r⟩ := hs {k} z y (hz'.trans hy.symm)
    refine ⟨t,ht.trans hz',fun j hj => ?_⟩
    by_cases h : j = k
    · subst j
      exact (l k (mem_singleton _)).trans hz
    exact (r j h).trans (ha j ((Finset.mem_insert.mp hj).resolve_left h))

variable {Γ W : Type} [Group Γ] [MulAction Γ Y] [∀ I, MulAction Γ (X I)]
  [TopologicalSpace W] [MulAction Γ W]
  (he : ∀ I (g : Γ) y, P.q I (g • y) = g • P.q I y)

include he in
/-- §9. Combine continuous equivariant maps recording single rows. -/
theorem simultaneous_map (hs : P.CanSplice) (F : Finset ℕ+)
    (c : C(W,X ∅)) (hc : ∀ (g : Γ) w, c (g • w) = g • c w)
    (a : ∀ k ∈ F, C(W,X {k})) (ha : ∀ k hk (g : Γ) w, a k hk (g • w) = g • a k hk w)
    (agree : ∀ k hk w, P.drop (empty_subset _) (a k hk w) = c w) :
    ∃ u : C(W,X F), (∀ (g : Γ) w, u (g • w) = g • u w) ∧
      (∀ w, P.drop (empty_subset _) (u w) = c w) ∧
      ∀ k (hk : k ∈ F) w, P.drop (singleton_subset_iff.mpr hk) (u w) = a k hk w := by
  choose y h0 h1 using fun w => P.finite_splice hs F (c w) (fun k hk => a k hk w)
    (fun k hk => agree k hk w)
  let u := fun w => P.q F (y w)
  let r := fun k : F => P.drop (singleton_subset_iff.mpr (show k.val ∈ (F : Rows) from k.property))
  let e := fun x : X F => (P.drop (empty_subset _) x, fun k : F => r k x)
  have hi : Function.Injective e := by
    intro x z h
    obtain ⟨b,rfl⟩ := P.onto _ x
    obtain ⟨d,rfl⟩ := P.onto _ z
    obtain ⟨base,rows⟩ := Prod.mk.inj h
    simp only [r,drop_q] at base rows
    exact (P.ker _ _ _).mpr ⟨base,fun k hk => congrFun rows ⟨k,hk⟩⟩
  have : CompactSpace (X F) := by
    rw [← isCompact_univ_iff,← (P.onto (↑F)).range_eq]
    exact isCompact_range (P.q F).continuous
  have hc' : Continuous e := (P.drop (empty_subset (F : Rows))).continuous.prodMk
    (continuous_pi fun k => (r k).continuous)
  have cu : Continuous u := by
    apply (hc'.isClosedEmbedding hi).toIsEmbedding.continuous_iff.mpr
    have eq : e ∘ u = fun w => (c w,fun k : F => a k.val k.property w) := by
      funext w
      simp only [Function.comp_apply,e,r,u,drop_q,h0]
      exact Prod.ext rfl (funext fun k => h1 w k.val k.property)
    rw [eq]
    exact c.continuous.prodMk (continuous_pi fun k => (a _ _).continuous)
  refine ⟨⟨u,cu⟩,?_,fun w => (P.drop_q _ _).trans (h0 w),
    fun k hk w => (P.drop_q _ _).trans (h1 w k hk)⟩
  intro g w
  change P.q F (y (g • w)) = g • P.q F (y w)
  rw [← he]
  exact (P.ker _ _ _).mpr ⟨by rw [h0,hc,he,h0],fun k hk => by rw [h1 _ _ hk,ha,he,h1 _ _ hk]⟩

include he in
/-- (19), Case I. Pull back along the combined map on B × Z_d. -/
theorem equation19_I {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]
    [MulAction Γ B] [MulAction Γ Z] [ContinuousConstSMul Γ B] [ContinuousConstSMul Γ Z]
    [∀ I, ContinuousConstSMul Γ (X I)] (hs : P.CanSplice) (F : Finset ℕ+)
    (hp : period Γ (B × Z) = rowGcd F)
    (c : C(B,X ∅)) (hc : ∀ (g : Γ) b, c (g • b) = g • c b)
    (a : ∀ k ∈ F, rowGcd F ∣ k.val → C(B × Z, X {k}))
    (ha : ∀ k hk hd (g : Γ) w, a k hk hd (g • w) = g • a k hk hd w)
    (agree : ∀ k hk hd w, P.drop (empty_subset _) (a k hk hd w) = c w.1)
    {t : ℤ} (ht : t • (1 : C(X F,ℤ)) ∈ differences Γ (X F)) :
    (rowGcd F : ℤ) ∣ t := by
  obtain ⟨u,hu,_⟩ := P.simultaneous_map (W := B × Z) he hs F
    (c.comp ⟨Prod.fst,continuous_fst⟩) (fun g w => hc g w.1)
    (fun k hk => a k hk (rowGcd_dvd hk)) (fun k hk => ha k hk (rowGcd_dvd hk)) (fun k hk => agree k hk (rowGcd_dvd hk))
  rw [← hp]
  exact (Int.natCast_dvd_natCast.mpr (period_dvd_of_map u hu)).trans
    ((period_dvd_iff Γ _ _).mpr ht)

end Paper6.Diagram
