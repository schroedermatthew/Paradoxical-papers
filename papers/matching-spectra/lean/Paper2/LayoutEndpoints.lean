import Paper2.CompletionLoads
import Paper2.LayoutIncidence

/-!
# Layout endpoints for coloring and matching (§§7.2–8.1)

Determine the allowed endpoints and deficit tests directly from the
layout sets. For α from R₀ only the target deficit must vanish. The
two orientations are checked together, before any J₁ tags are chosen.
-/

noncomputable section
open Classical

namespace Paper2.Layout
open CompletionColors

variable {d t : ℕ} {g : Fin t → ℕ}

theorem old_endpoints (i : Color d) (x y : Site d g) :
    Endpoints (.old i) x.region y.region :=
  ⟨false, false, Or.inl (.old _ _ _)⟩

theorem central_endpoints (i : Fin (d-1)) (x y : Site d g)
    (hx : x = .aux .p₀) (hy : y = .aux .p₁) :
    Endpoints (.central i) x.region y.region := by
  subst x y
  exact ⟨false, false, Or.inl (.central _)⟩

theorem old_agreement (i : Color d) (x y : Site d g) (b c : Bool) :
    Agreement (.old i) (x.region.tag b) (y.region.tag c) x.z y.z := trivial

theorem central_agreement (i : Fin (d-1)) (x y : Site d g) (b c : Bool) :
    Agreement (.central i) (x.region.tag b) (y.region.tag c) x.z y.z := trivial

private theorem alpha_cases (e : Cell d g) (x : Site d g) (h : (Map.alpha e).source x) :
    x = .aux (.j₀ e) ∨ ∃ u : Cell d g, x = .aux (.r₀ u) ∧ u.1 = e.1 ∧ e.2.val = 0 := by
  cases x with
  | aux u => cases u <;> simp [Map.source] at h ⊢ <;> exact h
  | _ => simp [Map.source] at h

private theorem beta_cases (y : Site d g) (h : Map.beta.target y) :
    (∃ u, y = .aux (.r₁ u)) ∨ (∃ u, y = .aux (.j₁ u)) := by
  cases y with
  | aux u => cases u <;> simp [Map.target] at h ⊢
  | _ => simp [Map.target] at h

private theorem gamma_case (x : Site d g) (h : Map.gamma.source x) :
    ∃ u, x = .aux (.j₀ u) := by
  cases x with
  | aux u => cases u <;> simp [Map.source] at h ⊢
  | _ => simp [Map.source] at h

/-- The new names satisfy the color and deficit tests in either orientation. -/
theorem Map.realizes (a : Map d g) (x y : Site d g) (hs : a.source x) (ht : a.target y) :
    Endpoints a.role x.region y.region ∧
      ∀ b c : Bool, Agreement a.role (x.region.tag b) (y.region.tag c) x.z y.z ∧
        Agreement a.role (y.region.tag c) (x.region.tag b) y.z x.z := by
  cases a with
  | terminal₀ e =>
    simp only [Map.source, Map.target] at hs ht
    subst x y
    exact ⟨⟨false, false, Or.inl (.terminal₀ _)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | terminal₁ e =>
    simp only [Map.source, Map.target] at hs ht
    subst x y
    exact ⟨⟨false, false, Or.inr (.terminal₁ _)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | link₀ e i =>
    simp only [Map.source, Map.target] at hs ht
    subst x y
    exact ⟨⟨false, false, Or.inr (.link₀ _ _)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | link₁ e i =>
    simp only [Map.source, Map.target] at hs ht
    subst x y
    exact ⟨⟨false, false, Or.inl (.link₁ _ _ _)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | alpha e =>
    simp only [Map.target] at ht
    subst y
    rcases alpha_cases e x hs with rfl | ⟨u, rfl, he, hz⟩
    · exact ⟨⟨false, false, Or.inl (.alphaJ _)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine ⟨?_, fun _ _ => ⟨hz, hz⟩⟩
      simp only [Map.role, Site.region, he]
      exact ⟨false, true, Or.inl (.alphaR _)⟩
  | beta =>
    simp only [Map.source] at hs
    subst x
    rcases beta_cases y ht with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨⟨false, false, Or.inr (.betaR _)⟩, fun _ _ => ⟨trivial, trivial⟩⟩
    · exact ⟨⟨false, false, Or.inr (.betaJ _ _)⟩, fun _ _ => ⟨trivial, trivial⟩⟩
  | gamma =>
    simp only [Map.target] at ht
    subst y
    obtain ⟨u, rfl⟩ := gamma_case x hs
    exact ⟨⟨false, false, Or.inr (.gamma _)⟩, fun _ _ => ⟨trivial, trivial⟩⟩
  | extra i =>
    exact ⟨central_endpoints _ x y hs ht, fun _ _ => ⟨trivial, trivial⟩⟩


theorem endpoints (a : Map d g) (x y : Site d g) (hs : a.source x) (ht : a.target y) :
    Endpoints a.role x.region y.region :=
  (a.realizes x y hs ht).1

theorem agreement (a : Map d g) (x y : Site d g) (hs : a.source x) (ht : a.target y)
    (b c : Bool) : Agreement a.role (x.region.tag b) (y.region.tag c) x.z y.z :=
  ((a.realizes x y hs ht).2 b c).1

theorem agreement_rev (a : Map d g) (x y : Site d g) (hs : a.source x) (ht : a.target y)
    (b c : Bool) : Agreement a.role (y.region.tag c) (x.region.tag b) y.z x.z :=
  ((a.realizes x y hs ht).2 b c).2

private theorem flip_endpoints {p : Role d} {r s : Region d} (h : Endpoints p r s) :
    Endpoints p s r := by
  obtain ⟨b, c, h⟩ := h
  exact ⟨c, b, Or.symm h⟩

variable {V : Type*} [TopologicalSpace V]

theorem edge_checks (hd : 3 ≤ d) (H : Graph V (Name d g))
    (r : V → Site d g) (u : V → Finset (Color d))
    (hi : ∀ x i, x ∈ H.active i ↔ incident (r x) (u x) i)
    (hc : ∀ x b, r x = .aux .p₀ → r (H.turn (.inl (.inr b)) x) = .aux .p₁)
    (hc' : ∀ x b, r x = .aux .p₁ → r (H.turn (.inl (.inr b)) x) = .aux .p₀)
    (ha : ∀ x (a : Map d g), a.source (r x) → a.target (r (H.turn (.inr a) x)))
    (hb : ∀ x (a : Map d g), a.target (r x) → a.source (r (H.turn (.inr a) x)))
    (x : V) (i : Name d g) (hx : x ∈ H.active i) :
    Endpoints (role hd i) (r x).region (r (H.turn i x)).region ∧
      ∀ b c : Bool, Agreement (role hd i) ((r x).region.tag b)
        ((r (H.turn i x)).region.tag c) (r x).z (r (H.turn i x)).z := by
  have h := (hi x i).mp hx
  rcases i with (i | j) | a
  · exact ⟨old_endpoints i _ _, old_agreement i _ _⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rcases h with h | h
    · exact central_endpoints _ _ _ h (hc x j h)
    · exact flip_endpoints (central_endpoints _ _ _ (hc' x j h) h)
  · rcases h with h | h
    · exact ⟨endpoints a _ _ h (ha x a h), agreement a _ _ h (ha x a h)⟩
    · exact ⟨flip_endpoints (endpoints a _ _ (hb x a h) h),
        fun b c => agreement_rev a _ _ (hb x a h) h c b⟩

/-- From the actual active and endpoint tests of the completed layout,
obtain a proper recoloring table together with the §8.1 deficit tests. -/
theorem table_exists (hd : 3 ≤ d) (H : Graph V (Name d g))
    (r : V → Site d g) (u : V → Finset (Color d))
    (hl : IsLocallyConstant r) (hr : ∀ x, Ready hd (u x) (r x).region)
    (hu : ∀ x a, r x = .aux a → u x = ∅)
    (hi : ∀ x i, x ∈ H.active i ↔ incident (r x) (u x) i)
    (hc : ∀ x b, r x = .aux .p₀ → r (H.turn (.inl (.inr b)) x) = .aux .p₁)
    (hc' : ∀ x b, r x = .aux .p₁ → r (H.turn (.inl (.inr b)) x) = .aux .p₀)
    (ha : ∀ x (a : Map d g), a.source (r x) → a.target (r (H.turn (.inr a) x)))
    (hb : ∀ x (a : Map d g), a.target (r x) → a.source (r (H.turn (.inr a) x))) :
    ∃ T : Table H hd, T.role = role hd ∧
      (∀ x, ∃ b, T.region x = (r x).region.tag b) ∧
      (∀ x i, x ∈ H.active i → Agreement (T.role i) (T.region x)
        (T.region (H.turn i x)) (r x).z (r (H.turn i x)).z) := by
  have he := edge_checks hd H r u hi hc hc' ha hb
  have hx (x : V) (a : Role d) :
      a ∈ roster (u x) (r x).region ↔ ∃ i, x ∈ H.active i ∧ role hd i = a := by
    simp only [hi]
    exact incidence hd (r x) (u x) (hu x) a
  have hy (x : V) (i j : Name d g) (h : x ∈ H.active i) (k : x ∈ H.active j) :
      role hd i = role hd j → i = j :=
    unique hd (r x) (u x) i j ((hi x i).mp h) ((hi x j).mp k)
  let T := Table.of_endpoints H (fun x => (r x).region) (role hd) hd
    (hl.comp Site.region) u hr hx hy (fun x i h => (he x i h).1)
  let f := alphaBit H (fun x => (r x).region) (role hd)
  exact ⟨T, rfl, fun x => ⟨f x, rfl⟩,
    fun x i h => (he x i h).2 (f x) (f (H.turn i x))⟩

theorem Site.z_le (s : Site d g) : s.z ≤ g := by
  cases s with
  | old => exact fun _ => Nat.zero_le _
  | end₀ e | end₁ e => exact e.2.property
  | aux u =>
    cases u with
    | r₀ e | r₁ e | j₀ e | j₁ e => exact e.2.property
    | p₀ | p₁ => exact fun _ => Nat.zero_le _

@[simp] theorem oldTotal_tag (g z : Fin t → ℕ) (s : Region d) (b : Bool) :
    oldTotal g z (s.tag b) = oldTotal g z s := by cases s <;> rfl

@[simp] theorem tag_old_iff (s : Region d) (b : Bool) :
    s.tag b = .old ↔ s = .old := by cases s <;> simp [Region.tag]

@[simp] theorem tag_original (s : Region d) (b : Bool) :
    (s.tag b).original = s.original := by cases s <;> rfl

end Paper2.Layout

