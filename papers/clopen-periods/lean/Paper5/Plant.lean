import Paper5.ColorSpace
import Paper5.ColorMinimal

/-!
# Clopen markers and prescribed colors (§10)

We impose recurrence one clopen set at a time. The test for the marker
uses the original colors. When a finite pattern has been prescribed on
the tower, recolor the complement by the old color classes in order.
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace
open scoped Pointwise

variable {Γ A : Type} [Group Γ] [TopologicalSpace A] [MulAction Γ A]
  [ContinuousConstSMul Γ A]

def Separated (D : Set A) (F : Set Γ) := ∀ (x : A) (g : Γ), g ∈ F →
  ∀ h ∈ F, g • x ∈ D → h • x ∈ D → g = h

omit [TopologicalSpace A] [ContinuousConstSMul Γ A] in
theorem Separated.mono {D : Set A} {F G : Set Γ} (h : Separated D F) (sub : G ⊆ F) :
    Separated D G := fun x g hg t ht => h x g (sub hg) t (sub ht)

/-- Pick a separated clopen subset of any clopen set meeting all orbits. -/
theorem marker [CompactSpace A] [T2Space A] [ZeroDimensionalSpace A]
    (free : ∀ (g : Γ) (x : A), g • x = x → g = 1)
    {O : Set A} (ho : IsClopen O) (hit : ∀ x : A, ∃ g : Γ, g • x ∈ O)
    {F : Set Γ} (hF : F.Finite) :
    ∃ D ⊆ O, IsClopen D ∧ Separated D F ∧
      ∃ H : Finset Γ, ∀ x : A, ∃ g ∈ H, g⁻¹ • x ∈ D := by
  classical
  let S := (show ((F * F⁻¹) \ {1}).Finite from (hF.mul hF.inv).sdiff).toFinset
  have memS (s : Γ) : s ∈ S ↔ s ∈ F * F⁻¹ ∧ s ≠ 1 := by simp [S]
  have hn : (1 : Γ) ∉ S := by simp [memS]
  have hs : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s h
    rw [memS] at h ⊢
    refine ⟨?_, inv_ne_one.mpr h.2⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := h.1
    rw [mul_inv_rev]
    exact Set.mul_mem_mul (show b⁻¹ ∈ F from hb) (show a⁻¹ ∈ F⁻¹ by simpa using ha)
  obtain ⟨c,hc,he⟩ := Coloring.exists_equivariant hn hs free
  let E := fun x : A => {g : Γ | g⁻¹ • x ∈ O}
  let D := {x : A | (1 : Γ) ∈ (c x).greedy (E x)}
  have hd : IsClopen D := Coloring.greedy_clopen hc (A := E)
    (fun g => ho.preimage (continuous_const_smul g⁻¹)) _
  have eq (x : A) (g : Γ) : g • x ∈ D ↔ g⁻¹ ∈ (c x).greedy (E x) := by
    have ea : E (g • x) = g • E x := by
      ext t
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      simp [E, mul_smul]
    change (1 : Γ) ∈ (c (g • x)).greedy (E (g • x)) ↔ _
    rw [he, ea, Coloring.greedy_smul, Set.mem_smul_set_iff_inv_smul_mem]
    simp
  refine ⟨D, fun x hx => ?_, hd, ?_, ?_⟩
  · simpa [E] using (c x).greedy_subset (E x) hx
  · intro x g hg t ht h₁ h₂
    have hh := Coloring.greedy_separated hs (c x) (E x) ((eq x g).mp h₁) ((eq x t).mp h₂)
    by_contra h
    apply hh
    rw [inv_inv, memS]
    exact ⟨Set.mul_mem_mul hg (show t⁻¹ ∈ F⁻¹ by simpa using ht), mt mul_inv_eq_one.mp h⟩
  · let W : Γ → Set A := fun g => (g⁻¹ • ·) ⁻¹' D
    have cov : univ ⊆ ⋃ g, W g := by
      intro x _
      obtain ⟨g,hg⟩ := hit x
      obtain ⟨s,_,h⟩ := (c x).greedy_covers (E x) (x := g⁻¹) (by simpa [E] using hg)
      refine mem_iUnion.mpr ⟨g⁻¹ * s, (eq _ _).mpr ?_⟩
      rwa [inv_inv]
    obtain ⟨H,hH⟩ := isCompact_univ.elim_finite_subcover W
      (fun g => hd.isOpen.preimage (continuous_const_smul g⁻¹)) cov
    refine ⟨H,fun x => ?_⟩
    obtain ⟨g,hg,hx⟩ := mem_iUnion₂.mp (hH (mem_univ x))
    exact ⟨g,hg,hx⟩

/-- Assign values consistently on finitely many clopen sets. -/
theorem assign {β : Type} [TopologicalSpace β] {F : Set Γ} (hf : F.Finite)
    {D : Set A} (hd : IsClopen D) (sep : Separated D F) (v : Γ → β) (b : β) :
    ∃ f : A → β, Continuous f ∧ (∀ x, ∀ t ∈ F, t • x ∈ D → f x = v t) ∧
      ∀ x, (∀ t ∈ F, t • x ∉ D) → f x = b := by
  classical
  induction F,hf using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => b, continuous_const, by simp⟩
  | @insert a F _ _ ih =>
    obtain ⟨f,hf,hv,hb⟩ := ih (sep.mono (subset_insert _ _))
    let U : Set A := (a • ·) ⁻¹' D
    have hU : IsClopen U := hd.preimage (continuous_const_smul a)
    refine ⟨U.piecewise (fun _ => v a) f, continuous_const.piecewise
      (by simp [hU.frontier_eq]) hf, ?_, ?_⟩
    · intro x t ht h
      by_cases hx : x ∈ U
      · rw [piecewise_eq_of_mem _ _ _ hx]
        exact congrArg v (sep x a (mem_insert _ _) t ht hx h)
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        rcases ht with rfl | ht
        · exact (hx h).elim
        exact hv x t ht h
    · intro x hx
      rw [piecewise_eq_of_notMem _ _ _ (show x ∉ U from hx a (mem_insert _ _))]
      exact hb x fun t ht => hx t (mem_insert_of_mem _ ht)

variable {S : Finset Γ}

/-- Extend a prescribed partial coloring, by repainting old color classes
outside the specified region in order. -/
theorem extend_palette (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (c : A → Fin (S.card+1)) (hc : Continuous c)
    (proper : ∀ x, ∀ s ∈ S, c (s • x) ≠ c x)
    {U : Set A} (hu : IsClopen U) (p : A → Fin (S.card+1)) (hp : Continuous p)
    (valid : ∀ x ∈ U, ∀ s ∈ S, s • x ∈ U → p (s • x) ≠ p x) :
    ∃ f : A → Fin (S.card+1), Continuous f ∧ (∀ x ∈ U, f x = p x) ∧
      ∀ x, ∀ s ∈ S, f (s • x) ≠ f x := by
  classical
  choose avoid hav using (fun v : S → Fin (S.card + 1) => Coloring.least_spare v)
  have havc : Continuous avoid := continuous_of_discreteTopology
  have aux (D : Finset (Fin (S.card+1))) :
      ∃ f : A → Fin (S.card+1), Continuous f ∧ (∀ x ∈ U, f x = p x) ∧
      ∀ x, (x ∈ U ∨ c x ∈ D) → ∀ s ∈ S, (s • x ∈ U ∨ c (s • x) ∈ D) → f (s • x) ≠ f x := by
    induction D using Finset.induction_on_max with
    | empty => exact ⟨p,hp,fun _ _ => rfl,by simpa using valid⟩
    | @insert i D _ ih =>
      obtain ⟨f,hf,he,hv⟩ := ih
      let V := Uᶜ ∩ c ⁻¹' {i}
      have hV : IsClopen V := hu.compl.inter ((isClopen_discrete {i}).preimage hc)
      let d := fun z : A => avoid (fun s : S => f (s.val • z))
      have hd : Continuous d := havc.comp (continuous_pi fun s =>
        hf.comp (continuous_const_smul s.val))
      let k := V.piecewise d f
      have good (x : A) (h : x ∈ V) (s : Γ) (hs' : s ∈ S) : k (s • x) ≠ k x := by
        have hne : s • x ∉ V := fun e => proper x s hs' ((show c (s • x) = i from e.2).trans
          (show c x = i from h.2).symm)
        unfold k
        rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_notMem _ _ _ hne]
        exact (hav (fun t : S => f (t.val • x))).1 ⟨s, hs'⟩
      have old (x : A) (h : x ∈ U ∨ c x ∈ insert i D) (hn : x ∉ V) : x ∈ U ∨ c x ∈ D := by
        simp only [V,mem_inter_iff,mem_compl_iff,mem_preimage,mem_singleton_iff] at hn
        rw [Finset.mem_insert] at h
        tauto
      refine ⟨k, hd.piecewise (by simp [hV.frontier_eq]) hf, fun x hx => ?_, ?_⟩
      · exact (piecewise_eq_of_notMem _ _ _ (show x ∉ V from fun h => h.1 hx)).trans (he x hx)
      intro x hx s hS hy
      by_cases h : x ∈ V
      · exact good x h s hS
      by_cases h' : s • x ∈ V
      · simpa using (good (s • x) h' s⁻¹ (hs s hS)).symm
      unfold k
      rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h']
      exact hv x (old x hx h) s hS (old _ hy h')
  obtain ⟨f,hf,he,hv⟩ := aux Finset.univ
  exact ⟨f,hf,he,fun x s h => hv x (.inr (Finset.mem_univ _)) s h (.inr (Finset.mem_univ _))⟩

theorem prescribe (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (c : A → Coloring S) (hc : Continuous c) (he : ∀ (g : Γ) x, c (g • x) = g • c x)
    (p : Coloring S) {F : Set Γ} (hf : F.Finite)
    {D : Set A} (hd : IsClopen D) (sep : Separated D (F * insert 1 (S : Set Γ))) :
    ∃ f : A → Coloring S, Continuous f ∧ (∀ (g : Γ) x, f (g • x) = g • f x) ∧
      ∀ x ∈ D, ∀ t ∈ F, (f x).1 t = p.1 t := by
  classical
  have sub : F ⊆ F * insert 1 (S : Set Γ) := fun x hx => by
    simpa using Set.mul_mem_mul hx (mem_insert (1 : Γ) (S : Set Γ))
  obtain ⟨v,hv,hp,_⟩ := assign hf hd (sep.mono sub) p.val 0
  let U := ⋃ t ∈ hf.toFinset, {x : A | t • x ∈ D}
  have hu : IsClopen U := isClopen_biUnion_finset fun t _ => hd.preimage (continuous_const_smul t)
  have mem (x : A) : x ∈ U ↔ ∃ t ∈ F, t • x ∈ D := by simp [U]
  have valid : ∀ x ∈ U, ∀ s ∈ S, s • x ∈ U → v (s • x) ≠ v x := by
    intro x hx s hS hy
    obtain ⟨t,ht,hx⟩ := (mem x).mp hx
    obtain ⟨u,hu,hy⟩ := (mem _).mp hy
    have e := sep x t (sub ht) (u*s) (Set.mul_mem_mul hu (mem_insert_of_mem _ hS))
      hx (by rwa [mul_smul])
    rw [hp x t ht hx, hp _ u hu hy, e]
    exact (p.2 u s hS).symm
  have old (x : A) (s : Γ) (h : s ∈ S) : (c (s • x)).val 1 ≠ (c x).val 1 := by
    rw [he, Coloring.smul_apply, mul_one]
    simpa using (c x).2 1 s⁻¹ (hs s h)
  obtain ⟨w,hw,hwv,hwc⟩ := extend_palette hs (fun x => (c x).val 1)
    ((Coloring.continuous_eval 1).comp hc) old hu v hv valid
  let k : A → Coloring S := fun z => ⟨fun t => w (t⁻¹ • z), fun t s h => by
    change w ((t * s)⁻¹ • z) ≠ w (t⁻¹ • z)
    rw [mul_inv_rev, mul_smul]
    exact hwc _ _ (hs s h)⟩
  refine ⟨k,(continuous_pi fun t => hw.comp (continuous_const_smul t⁻¹)).subtype_mk _,?_,?_⟩
  · intro g z
    apply Subtype.ext
    funext t
    change w (t⁻¹ • g • z) = w ((g⁻¹ * t)⁻¹ • z)
    rw [mul_inv_rev, inv_inv, mul_smul]
  intro x hx t ht
  have hm : t • t⁻¹ • x ∈ D := by simpa using hx
  exact (hwv _ ((mem _).mpr ⟨t,ht,hm⟩)).trans (hp _ _ ht hm)

/-- A cylinder in the full color product can be installed at every
point of a clopen marker with one prescribed finite separation set. -/
theorem install_colors (c : A → ColorSpace Γ) (hc : Continuous c)
    (he : ∀ (g : Γ) x, c (g • x) = g • c x)
    {p : ColorSpace Γ} {V : Set (ColorSpace Γ)} (hV : V ∈ 𝓝 p) :
    ∃ F : Set Γ, F.Finite ∧ ∀ D : Set A, IsClopen D → Separated D F →
      ∃ f : A → ColorSpace Γ, Continuous f ∧ (∀ (g : Γ) x, f (g • x) = g • f x) ∧
        ∀ x ∈ D, f x ∈ V := by
  classical
  rw [nhds_pi,Filter.mem_pi'] at hV
  obtain ⟨I,U,hU,sub⟩ := hV
  have localF (i : ColorIndex Γ) : ∃ F : Finset Γ, ∀ q : Coloring i.val,
      (∀ x ∈ F, q.val x = (p i).val x) → q ∈ U i := by
    have h : U i ∈ Filter.comap (fun q : Coloring i.val => q.val) (𝓝 (p i).val) := by
      rw [← nhds_induced]
      exact hU i
    obtain ⟨W,hw,hw'⟩ := Filter.mem_comap.mp h
    rw [nhds_pi,Filter.mem_pi'] at hw
    obtain ⟨F,T,hT,ht⟩ := hw
    refine ⟨F,fun q hq => hw' (ht ?_)⟩
    intro x hx
    change q.val x ∈ T x
    rw [hq x hx]
    exact mem_of_mem_nhds (hT x)
  choose F hF using localF
  let K := fun i : ColorIndex Γ => (F i : Set Γ) * insert (1 : Γ) (i.val : Set Γ)
  refine ⟨⋃ i ∈ I, K i, I.finite_toSet.biUnion
    (fun i _ => (F i).finite_toSet.mul (i.val.finite_toSet.insert 1)), ?_⟩
  intro D hd sep
  have step (i : ColorIndex Γ) : ∃ f : A → Coloring i.val, Continuous f ∧
      (∀ (g : Γ) x, f (g • x) = g • f x) ∧ ∀ x ∈ D, i ∈ I → f x ∈ U i := by
    have hi : Continuous (fun x => c x i) := (continuous_apply i).comp hc
    have hi' : ∀ (g : Γ) x, c (g • x) i = g • c x i := fun g x => congrFun (he g x) i
    by_cases h : i ∈ I
    · obtain ⟨f,hf,hg,hp⟩ := prescribe i.2.2.2 _ hi hi' (p i) (F i).finite_toSet hd
        (sep.mono (subset_iUnion₂_of_subset i h subset_rfl))
      exact ⟨f,hf,hg,fun x hx _ => hF i _ (hp x hx)⟩
    exact ⟨_,hi,hi',fun _ _ h' => (h h').elim⟩
  choose f hf hg hp using step
  exact ⟨fun x i => f i x,continuous_pi hf,fun g x => funext fun i => hg i g x,
    fun x hx => sub fun i hi => hp i x hx hi⟩

end Paper5.Insert
