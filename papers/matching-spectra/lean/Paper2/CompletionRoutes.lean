import Paper2.CompletionColors

/-!
# The routes in the completion diagram (§7.1)

A role can consist of several named matchings on disjoint clopens.
Use the whole role at once, separating the two possible orientations
and reversing the second part. This avoids a separate side assumption.
-/

noncomputable section
open Classical

namespace Paper2.CompletionColors.Table
open Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] {d : ℕ} {hd : 3 ≤ d}
    {G : Graph V I} (T : Table G hd)

def P₀ := {x | T.region x = .p₀}
def P₁ := {x | T.region x = .p₁}
def R₀ := {x | ∃ c, T.region x = .r₀ c}
def R₁ := {x | ∃ c, T.region x = .r₁ c}
def J₀ := {x | ∃ c, T.region x = .j₀ c}
def J₁ := {x | ∃ c b, T.region x = .j₁ c b}

theorem region_clopen (D : Region d → Prop) : IsClopen {x | D (T.region x)} := by
  simpa using (T.locally.comp D).isClopen_fiber True

theorem clopen_R₀ : IsClopen T.R₀ := T.region_clopen (fun r => ∃ c, r = .r₀ c)
theorem clopen_R₁ : IsClopen T.R₁ := T.region_clopen (fun r => ∃ c, r = .r₁ c)

theorem disjoint_R : Disjoint T.R₁ T.R₀ := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi⟩ ⟨j,hj⟩
  cases hi.symm.trans hj

omit [TopologicalSpace V] in
private theorem stack_union {A B : Set V} (h : Disjoint A B) :
    stack (A ∪ B) 1 = stack A 1 + stack B 1 := by
  funext x
  by_cases ha : x ∈ A
  · simp [stack, ha, Set.disjoint_left.mp h ha]
  · simp [stack, ha]

variable [Fintype I]

/-- Route a single role from U to W, restricted to its left-to-right pieces. -/
private theorem oriented (a : Role d) (U W : Set V)
    (hu : IsClopen U) (hw : IsClopen W)
    (hp : ∀ x ∈ U ∪ W, a ∈ roster (T.old x) (T.region x))
    (hflip : ∀ x i, x ∈ G.active i → T.role i = a → (x ∈ U ↔ G.turn i x ∈ W)) :
    G.Route (stack (U ∩ G.left) 1) (stack (W ∩ G.leftᶜ) 1) := by
  let D := (U ∩ G.left) ∪ (W ∩ G.leftᶜ)
  have hc : IsClopen D := (hu.inter G.left_clopen).union (hw.inter G.left_clopen.compl)
  have flip (x i) (hx : x ∈ G.active i) (hi : T.role i = a) : G.turn i x ∈ D ↔ x ∈ D := by
    have h := hflip (G.turn i x) i (G.stays i x hx) hi
    rw [G.invol] at h
    simp only [D, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      G.changes _ _ hx, h, ← hflip x i hx hi, not_not, or_comm]
  let w (x : V) (i : I) := if T.role i = a ∧ x ∈ D then G.unitLoad x i else 0
  have valid : G.Valid w := by
    constructor
    · intro x i h
      simp [w,G.valid_unit.off x i h]
    · intro x i hx
      by_cases hi : T.role i = a
      · simp only [w, flip x i hx hi, G.valid_unit.symm x i hx]
      · simp [w,hi]
  have lc : IsLocallyConstant w := by
    apply locallyConstant_pi
    intro i
    by_cases hi : T.role i = a
    · simp only [w, hi, true_and]
      convert lc_if hc (G.lc_unit.comp (fun t => t i)) (.const 0) using 1
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    · simp only [w, hi, false_and, ite_false]
      exact .const 0
  have total (x : V) : ∑ i, w x i = stack D 1 x := by
    by_cases hx : x ∈ D
    · have hm : x ∈ U ∪ W := hx.elim (fun h => .inl h.1) (fun h => .inr h.1)
      obtain ⟨i,hi,he⟩ := (T.incident x a).mp (hp x hm)
      rw [Fintype.sum_eq_single i]
      · simp [w,he,hx,unitLoad,hi,stack]
      intro j hj
      by_cases h : x ∈ G.active j
      · have hn : T.role j ≠ a := fun e => hj (T.unique x j i h hi (e.trans he.symm))
        simp [w,hn]
      · simp [w,unitLoad,h]
    · simp [w,stack,hx]
  have hr := Route.edge valid lc
  have h₁ : (fun x => if x ∈ G.left then ∑ i, w x i else 0) = stack (U ∩ G.left) 1 := by
    funext x
    by_cases h : x ∈ G.left <;> simp [total,stack,D,h]
  have h₂ : (fun x => if x ∈ G.left then 0 else ∑ i, w x i) = stack (W ∩ G.leftᶜ) 1 := by
    funext x
    by_cases h : x ∈ G.left <;> simp [total,stack,D,h]
  rwa [h₁,h₂] at hr

/-- Give each point in the two named regions a single tag. If precisely
the desired role connects them, those tags can be routed in either direction. -/
theorem role_route (a : Role d) (D E : Region d → Prop)
    (hp : ∀ s r, D r ∨ E r → a ∈ roster s r)
    (hflip : ∀ r t, Compatible a r t → (D r ↔ E t)) :
    G.Route (stack {x | D (T.region x)} 1) (stack {x | E (T.region x)} 1) := by
  let U := {x | D (T.region x)}
  let W := {x | E (T.region x)}
  have h₁ : G.Route (stack (U ∩ G.left) 1) (stack (W ∩ G.leftᶜ) 1) := by
    apply T.oriented a U W (T.region_clopen D) (T.region_clopen E)
    · exact fun x hx => hp _ _ hx
    · intro x i hx hi
      have hc := T.compatible x i hx
      rw [hi] at hc
      exact hflip _ _ hc
  have h₂ : G.Route (stack (W ∩ G.left) 1) (stack (U ∩ G.leftᶜ) 1) := by
    apply T.oriented a W U (T.region_clopen E) (T.region_clopen D)
    · exact fun x hx => hp _ _ hx.symm
    · intro x i hx hi
      have hc := T.compatible x i hx
      rw [hi] at hc
      exact (hflip _ _ hc.symm).symm
  have split (A : Set V) :
      stack (A ∩ G.left) 1 + stack (A ∩ G.leftᶜ) 1 = stack A 1 := by
    funext x
    by_cases hx : x ∈ G.left <;> simp [stack,hx]
  have hr := h₁.add h₂.symm
  rw [split, add_comm, split] at hr
  exact hr

/-- Extract all four routes used for absorption and minimality. -/
theorem completionMaps : G.CompletionMaps T.P₀ T.P₁ T.R₀ T.R₁ T.J₀ T.J₁ := by
  constructor
  · apply T.role_route (.central ⟨0,by omega⟩) (fun r => r = .p₀) (fun r => r = .p₁)
    · intro s r h
      cases r <;> simp [roster] at h ⊢
    · rintro r t (h | h) <;> cases h <;> simp
  · have dis : Disjoint T.R₀ T.J₀ := by
      apply Set.disjoint_left.mpr
      rintro x ⟨i,hi⟩ ⟨j,hj⟩
      cases hi.symm.trans hj
    rw [← stack_union dis]
    apply T.role_route .alpha (fun r => (∃ c, r = .r₀ c) ∨ ∃ c, r = .j₀ c)
      (fun r => ∃ c b, r = .j₁ c b)
    · intro s r h
      cases r <;> simp [roster] at h ⊢
    · rintro r t (h | h) <;> cases h <;> simp
  · have dis : Disjoint T.R₁ T.J₁ := by
      apply Set.disjoint_left.mpr
      rintro x ⟨i,hi⟩ ⟨j,b,hj⟩
      cases hi.symm.trans hj
    rw [← stack_union dis]
    apply T.role_route .beta (fun r => (∃ c, r = .r₁ c) ∨ ∃ c b, r = .j₁ c b)
      (fun r => r = .p₀)
    · intro s r h
      cases r <;> simp [roster] at h ⊢
    · rintro r t (h | h) <;> cases h <;> simp
  · apply T.role_route .gamma (fun r => r = .p₁) (fun r => ∃ c, r = .j₀ c)
    · intro s r h
      cases r <;> simp [roster] at h ⊢
    · rintro r t (h | h) <;> cases h <;> simp

/-- The same routes use the global palette after the clopen recoloring. -/
theorem recolored_completionMaps :
    T.recoloring.graph.CompletionMaps T.P₀ T.P₁ T.R₀ T.R₁ T.J₀ T.J₁ :=
  ⟨T.recoloring.relabel.route T.completionMaps.identity,
   T.recoloring.relabel.route T.completionMaps.alpha,
   T.recoloring.relabel.route T.completionMaps.beta,
   T.recoloring.relabel.route T.completionMaps.gamma⟩

end Paper2.CompletionColors.Table
