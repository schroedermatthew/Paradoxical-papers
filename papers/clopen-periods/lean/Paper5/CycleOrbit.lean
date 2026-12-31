import Paper5.CyclePattern

/-!
# Directed cycles and the one-cycle calculation (§§8.1–8.2)

A loop and a pair of opposite edges count as cycles. For any fixed first
labels the selected graph contains a cycle precisely when a nonempty finite
set sends its arrows internally. On a minimal such set, these arrows form
one permutation orbit. The critical case selects the zero labels.
-/

noncomputable section
namespace Paper5.Arrows
open Classical Finset

variable {V C : Type} {D : V → Bool → C → V} {s t : Finset V} {β γ : V → Bool}

/-- An arrow of the specified first label returns from each vertex to the set. -/
def Returns (D : V → Bool → C → V) (β : V → Bool) (s : Finset V) : Prop :=
  ∀ v ∈ s, ∃ c, D v (β v) c ∈ s

/-- A single directed cycle, specified by its successor permutation. -/
def Cycle (D : V → Bool → C → V) (β : V → Bool) (s : Finset V) : Prop :=
  s.Nonempty ∧ ∃ σ : Equiv.Perm s,
    (∀ v : s, ∃ c, D v (β v) c = (σ v).val) ∧
    ∀ v w : s, ∃ n : ℕ, σ^[n] v = w

/-- Under incoming uniqueness all selected internal arrows give a permutation. -/
theorem Returns.permutation (hD : Unique D) (h : Returns D β s) :
    ∃ σ : Equiv.Perm s, ∀ v : s, ∃ c, D v (β v) c = (σ v).val := by
  choose a ha using fun v : s => h v v.property
  let f : s → s := fun v => ⟨_,ha v⟩
  have hi : Function.Injective f :=
    fun _ _ e => Subtype.ext (hD _ _ _ _ _ _ (congrArg Subtype.val e)).1
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,fun v => ⟨a v,rfl⟩⟩

theorem Returns.inside (h : Returns D β s) : Inside D s :=
  fun v hv => ⟨β v,h v hv⟩

theorem Cycle.returns (h : Cycle D β s) : Returns D β s := by
  obtain ⟨_,σ,edge,_⟩ := h
  intro v hv
  obtain ⟨c,he⟩ := edge ⟨v,hv⟩
  exact ⟨c,he.symm ▸ (σ ⟨v,hv⟩).property⟩

/-- An internal edge at a vertex is unique, including its second label. -/
theorem Inside.labels (hD : Unique D) (h : Inside D s)
    {v : V} {b b' : Bool} {c c' : C}
    (a : D v b c ∈ s) (a' : D v b' c' ∈ s) : b = b' ∧ c = c' := by
  choose f g hf using fun w : s => h w w.property
  let p : s → s := fun w => ⟨_,hf w⟩
  have hi : Function.Injective p :=
    fun _ _ e => Subtype.ext (hD _ _ _ _ _ _ (congrArg Subtype.val e)).1
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective hi ⟨_,a⟩
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi ⟨_,a'⟩
  have hw' := hD w v (f w) b (g w) c (congrArg Subtype.val hw)
  have hu' := hD u v (f u) b' (g u) c' (congrArg Subtype.val hu)
  have e : w = u := Subtype.ext (hw'.1.trans hu'.1.symm)
  subst u
  exact ⟨hw'.2.1.symm.trans hu'.2.1,hw'.2.2.symm.trans hu'.2.2⟩

/-- An internal arrow out of a common vertex is forced on the union. -/
theorem Inside.common (hD : Unique D) (hs : Inside D s) (ht : Inside D t)
    {v : V} {b b' : Bool} {c c' : C}
    (a : D v b c ∈ s) (a' : D v b' c' ∈ t) : D v b c = D v b' c' := by
  have h : Inside D (s ∪ t) := by
    intro w hw
    rcases mem_union.mp hw with e | e
    · obtain ⟨b,c,hc⟩ := hs _ e
      exact ⟨b,c,mem_union_left _ hc⟩
    obtain ⟨b,c,hc⟩ := ht _ e
    exact ⟨b,c,mem_union_right _ hc⟩
  obtain ⟨rfl,rfl⟩ := h.labels hD (mem_union_left _ a) (mem_union_right _ a')
  rfl

/-- An internally supported set meeting a cycle contains that entire cycle. -/
theorem Cycle.subset_of_meets (hD : Unique D) (h : Cycle D β s) (ht : Inside D t)
    {v : V} (hv : v ∈ s) (hv' : v ∈ t) : s ⊆ t := by
  have hs := h.returns.inside
  obtain ⟨_,σ,edge,orbit⟩ := h
  intro w hw
  obtain ⟨n,hn⟩ := orbit ⟨v,hv⟩ ⟨w,hw⟩
  have reaches (m : ℕ) : (σ^[m] ⟨v,hv⟩).val ∈ t := by
    induction m with
    | zero => exact hv'
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨c,hc⟩ := edge (σ^[m] ⟨v,hv⟩)
      obtain ⟨b',c',ha⟩ := ht _ ih
      have a : D (σ^[m] ⟨v,hv⟩) (β (σ^[m] ⟨v,hv⟩)) c ∈ s := by
        rw [hc]
        exact Subtype.property _
      rw [←hc,hs.common hD ht a ha]
      exact ha
  simpa only [hn] using reaches n

/-- Two cycles agree or are disjoint, even for different label fields. -/
theorem Cycle.eq_or_disjoint (hD : Unique D) (h : Cycle D β s) (h' : Cycle D γ t) :
    s = t ∨ Disjoint s t := by
  by_cases hd : Disjoint s t
  · exact Or.inr hd
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
  exact Or.inl (Subset.antisymm (h.subset_of_meets hD h'.returns.inside hv hv')
    (h'.subset_of_meets hD h.returns.inside hv' hv))

/-- A minimal nonempty set carrying internal arrows consists of one orbit. -/
theorem cycle_iff_minimal (hD : Unique D) :
    Cycle D β s ↔ s.Nonempty ∧ Returns D β s ∧
      ∀ t, t ⊂ s → t.Nonempty → ¬ Returns D β t := by
  constructor
  · intro h
    refine ⟨h.1,h.returns,fun t sub non ht => ?_⟩
    obtain ⟨v,hv⟩ := non
    exact sub.2 (h.subset_of_meets hD ht.inside (sub.1 hv) hv)
  rintro ⟨non,h,hm⟩
  obtain ⟨σ,edge⟩ := h.permutation hD
  refine ⟨non,σ,edge,fun v w => ?_⟩
  let t := s.filter fun a => ∃ n : ℕ, (σ^[n] v).val = a
  have rt : Returns D β t := by
    intro a ha
    obtain ⟨_,n,rfl⟩ := mem_filter.mp ha
    obtain ⟨c,hc⟩ := edge (σ^[n] v)
    refine ⟨c,?_⟩
    rw [hc]
    exact mem_filter.mpr ⟨Subtype.property _,n+1,by rw [Function.iterate_succ_apply']⟩
  have all : s ⊆ t := by
    by_contra hh
    exact hm t ⟨filter_subset _ _,hh⟩ ⟨v,mem_filter.mpr ⟨v.property,0,rfl⟩⟩ rt
  obtain ⟨n,hn⟩ := (mem_filter.mp (all w.property)).2
  exact ⟨n,Subtype.ext hn⟩

/-- Every internal set also contains the sources of all arrows ending in it. -/
theorem Returns.source (hD : Unique D) (h : Returns D β t)
    {v : V} {b : Bool} {c : C} (e : D v b c ∈ t) : v ∈ t := by
  obtain ⟨σ,edge⟩ := h.permutation hD
  obtain ⟨w,hw⟩ := σ.surjective ⟨_,e⟩
  obtain ⟨d,hd⟩ := edge w
  rw [hw] at hd
  exact (hD w v (β w) b d c hd).1 ▸ w.property

/-- A finite set carrying internal arrows is a union of cycles. -/
theorem Returns.cycle_at (hD : Unique D) (h : Returns D β s) {v : V} (hv : v ∈ s) :
    ∃ t ⊆ s, v ∈ t ∧ Cycle D β t := by
  let A := s.powerset.filter fun t => v ∈ t ∧ Returns D β t
  have non : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hv,h⟩⟩
  obtain ⟨t,ht,minimal⟩ := exists_min_image A Finset.card non
  obtain ⟨sub,hv',rt⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp sub
  refine ⟨t,ts,hv',(cycle_iff_minimal hD).mpr ⟨⟨v,hv'⟩,rt,?_⟩⟩
  intro u hu hne ru
  by_cases vm : v ∈ u
  · exact (card_lt_card hu).not_ge (minimal u
      (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans ts),vm,ru⟩))
  have r : Returns D β (t \ u) := by
    intro w hw
    obtain ⟨a,b⟩ := mem_sdiff.mp hw
    obtain ⟨c,hc⟩ := rt w a
    exact ⟨c,mem_sdiff.mpr ⟨hc,fun e => b (ru.source hD e)⟩⟩
  have less : t \ u ⊂ t := by
    obtain ⟨w,hw⟩ := hne
    exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (hu.1 hw))).2 hw⟩
  exact (card_lt_card less).not_ge (minimal _
    (mem_filter.mpr ⟨mem_powerset.mpr (less.1.trans ts),mem_sdiff.mpr ⟨hv',vm⟩,r⟩))

/-- The retained graph is permitted precisely when it contains no cycle. -/
theorem permitted_iff_no_cycle (hD : Unique D) :
    Permitted D β ↔ ∀ s, ¬Cycle D β s := by
  constructor
  · exact fun h s c => h s c.1 c.returns
  intro h s non hs
  obtain ⟨v,hv⟩ := non
  obtain ⟨t,_,_,hc⟩ := Returns.cycle_at (β := β) hD hs hv
  exact h t hc

/-- A critical vertex lies on a single cycle with all first labels zero. -/
theorem critical_iff_cycle (hD : Unique D) (v : V) :
    Critical D v ↔ ∃! s, v ∈ s ∧ Cycle D (fun _ => false) s := by
  constructor
  · rintro ⟨s,hv,hs⟩
    obtain ⟨t,_,e,ht⟩ := Returns.cycle_at (β := fun _ => false) hD hs hv
    refine ⟨t,⟨e,ht⟩,fun u hu => ?_⟩
    exact (hu.2.eq_or_disjoint hD ht).resolve_right (not_disjoint_iff.mpr ⟨v,hu.1,e⟩)
  rintro ⟨s,⟨e,c⟩,_⟩
  exact ⟨s,e,c.returns⟩

/-- The zero-cylinder test is exactly the absence of a critical cycle. -/
theorem clear_iff_no_critical_cycle (hD : Unique D) :
    Clear D s ↔ ∀ t ⊆ s, ¬Cycle D (fun _ => false) t := by
  constructor
  · exact fun h t sub c => h t sub c.1 c.returns
  intro h t sub non ht
  obtain ⟨v,hv⟩ := non
  obtain ⟨u,ut,_,hc⟩ := Returns.cycle_at (β := fun _ => false) hD ht hv
  exact h u (ut.trans sub) hc

/-- Exactly the critical cycles are the minimal sets failing the
zero-cylinder test in the proof of (20). -/
theorem critical_cycle_iff (hD : Unique D) :
    Cycle D (fun _ => false) s ↔ ¬Clear D s ∧ ∀ t, t ⊂ s → Clear D t := by
  constructor
  · intro c
    refine ⟨fun h => h s (Subset.refl _) c.1 c.returns,fun t ht u hu non h => ?_⟩
    exact ((cycle_iff_minimal hD).mp c).2.2 u
      ⟨hu.trans ht.1,fun e => ht.2 (e.trans hu)⟩ non h
  rintro ⟨hc,hm⟩
  by_contra h
  refine hc ((clear_iff_no_critical_cycle hD).mpr fun t sub c => ?_)
  by_cases e : s ⊆ t
  · exact h (Subset.antisymm sub e ▸ c)
  exact hm t ⟨sub,e⟩ t (Subset.refl _) c.1 c.returns

/-- A given cycle survives exactly when its first labels agree with
the field on the cycle. -/
theorem Cycle.survives_iff (hD : Unique D) (h : Cycle D β s) :
    Cycle D γ s ↔ ∀ v ∈ s, γ v = β v := by
  constructor
  · intro c v hv
    obtain ⟨a,ha⟩ := c.returns v hv
    obtain ⟨b,hb⟩ := h.returns v hv
    exact h.returns.inside.bits hD ha hb
  intro he
  obtain ⟨non,σ,edge,orbit⟩ := h
  refine ⟨non,σ,fun v => ?_,orbit⟩
  rw [he v v.property]
  exact edge v

/-- On a subset of a single critical cycle the moment is one minus
the indicator that the entire cycle was requested. -/
theorem Cycle.moment_subset (hD : Unique D) (h : Cycle D (fun _ => false) s)
    (sub : t ⊆ s) : moment D t = 1 - if s ⊆ t then 1 else 0 := by
  obtain ⟨hc,hm⟩ := (critical_cycle_iff hD).mp h
  by_cases e : s ⊆ t
  · have eq := Subset.antisymm sub e
    subst t
    simp [moment,hc]
  simp [moment,e,hm t ⟨sub,e⟩]

/-- Equation (20) for the vertex list of an actual critical cycle. -/
theorem Cycle.pattern (hD : Unique D) (q : V → Bool) (l : List V) (hd : l.Nodup)
    (h : Cycle D (fun _ => false) l.toFinset) :
    patternWeight q (moment D) l ∅ =
      (if Zeros q l.toFinset then 1 else 0) - (-1 : ℤ) ^ (l.filter q).length := by
  obtain ⟨hc,hm⟩ := (critical_cycle_iff hD).mp h
  exact cycle_pattern D q l hd hc hm

end Paper5.Arrows
