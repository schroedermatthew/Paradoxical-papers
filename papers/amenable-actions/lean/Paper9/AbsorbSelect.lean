import Paper9.AbsorbTree

/-! §§6.1 and 6.3. Clopen selection for a cover by saturated sets.
The selector can be made constant on equivalence classes. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]

lemma choose_cover {I : Type} {T : X → X → Prop} (U : I → Set X)
    (cl : ∀ i, IsClopen (U i)) (satU : ∀ i x y, T x y → (x ∈ U i ↔ y ∈ U i))
    (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ k : X → I, (∀ x, x ∈ U (k x)) ∧ (∀ x y, T x y → k x = k y) ∧
      ∀ x, ∀ᶠ z in 𝓝 x, k z = k x := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun i => (cl i).isOpen)
    (fun x _ => mem_iUnion.mpr (cov x))
  suffices step : ∀ t : Finset I, ∃ k : X → I, (∀ x ∈ ⋃ i ∈ t, U i, x ∈ U (k x)) ∧
      (∀ x y, T x y → k x = k y) ∧ ∀ x, ∀ᶠ z in 𝓝 x, k z = k x by
    obtain ⟨k,hk,m,c⟩ := step s
    exact ⟨k,fun x => hk x (hs (mem_univ _)),m,c⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i,_⟩ := cov x
    exact ⟨fun _ => i,by simp,fun _ _ _ => rfl,fun _ => Eventually.of_forall fun _ => rfl⟩
  | @insert i t _ ih =>
    obtain ⟨k,hk,m,c⟩ := ih
    refine ⟨fun x => if x ∈ U i then i else k x,?_,?_,?_⟩
    · intro x hx
      by_cases h : x ∈ U i
      · simp [h]
      · simp only [ite_eq_right h]
        obtain ⟨a,ha,e⟩ := mem_iUnion₂.mp hx
        exact hk x (mem_iUnion₂.mpr ⟨a,(Finset.mem_insert.mp ha).resolve_left
          (fun eq => h (eq ▸ e)),e⟩)
    · intro x y r
      simp only [satU i x y r,m x y r]
    · intro x
      by_cases h : x ∈ U i
      · filter_upwards [(cl i).isOpen.mem_nhds h] with z hz
        simp [h,hz]
      · filter_upwards [(cl i).isClosed.isOpen_compl.mem_nhds h,c x] with z hz ez
        simp [h,show z ∉ U i from hz,ez]

variable {R : X → X → Prop} [TotallyDisconnectedSpace X]

lemma select {P : X → X → Prop} (hr : MinimalAF R)
    (hit : ∀ x, ∃ y, R x y ∧ P x y)
    (near : ∀ (f : X ≃ₜ X) x, P x (f x) → ∀ᶠ z in 𝓝 x, P z (f z)) :
    ∃ f : X → X, Continuous f ∧ (∀ x, R x (f x)) ∧ ∀ x, P x (f x) := by
  obtain ⟨A⟩ := exhaustion hr.af
  have local_map (x : X) : ∃ (U : Set X) (h : X ≃ₜ X), IsClopen U ∧ x ∈ U ∧
      (∀ z, R z (h z)) ∧ ∀ z ∈ U, P z (h z) := by
    obtain ⟨y,r,p⟩ := hit x
    obtain ⟨n,hn⟩ := (A.union _ _).mp r
    obtain ⟨h,rfl,m⟩ := (A.tower n).moves _ _ hn
    obtain ⟨U,⟨c,u⟩,sub⟩ := (nhds_basis_isClopen x).mem_iff.mp (near h x p)
    exact ⟨U,h,c,u,fun z => A.sub n (m z),fun z hz => sub hz⟩
  choose U h c u m p using local_map
  obtain ⟨k,hk,_,ev⟩ := choose_cover (T := Eq) U c (by rintro i x _ rfl; rfl)
    (fun x => ⟨x,u x⟩)
  refine ⟨fun x => h (k x) x,continuous_iff_continuousAt.mpr (fun x => ?_),
    fun x => m _ _,fun x => p _ _ (hk x)⟩
  apply (h (k x)).continuous.continuousAt.congr
  filter_upwards [ev x] with z hz
  simp [hz]

end Paper9.Absorb
