import Paper2.Layout

/-! The incidence table of §7.3 on the individual clopen cells. The
zero-vector piece of α takes the entire R₀ class in addition to its
J₀ cell. The first two central indices come from the fixed pair. -/

noncomputable section
namespace Paper2.Layout
open CompletionColors

variable {d t : ℕ} {g : Fin t → ℕ}

/-- Read the original name of a role at a site. Values outside the
roster are immaterial. -/
private def readName (s : Site d g) : Role d → Name d g
  | .old c => .inl (.inl c)
  | .terminal => .inr (match s with
      | .end₀ e | .aux (.r₁ e) => .terminal₀ e
      | .end₁ e | .aux (.r₀ e) => .terminal₁ e
      | _ => .beta)
  | .link i => .inr (match s with
      | .aux (.r₁ e) | .aux (.j₀ e) => .link₀ e i
      | .aux (.r₀ e) | .aux (.j₁ e) => .link₁ e i
      | _ => .beta)
  | .alpha => .inr (match s with
      | .aux (.r₀ e) => .alpha (e.1, ⟨0, fun _ => Nat.zero_le _⟩)
      | .aux (.j₀ e) | .aux (.j₁ e) => .alpha e
      | _ => .beta)
  | .beta => .inr .beta
  | .gamma => .inr .gamma
  | .central i =>
      if h : i.val < 2 then .inl (.inr (decide (i.val = 1)))
      else .inr (.extra ⟨i.val - 2, by omega⟩)

private theorem recover (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (h : ∀ a, s = .aux a → u = ∅) (i : Name d g) (hi : incident s u i) :
    role hd i ∈ roster u s.region := by
  rcases i with (c | b) | a
  · change c ∈ u at hi
    cases s with
    | old => exact Finset.mem_image_of_mem _ hi
    | end₀ | end₁ => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
    | aux a => exact (Finset.notMem_empty c (h a rfl ▸ hi)).elim
  · rcases hi with rfl | rfl <;> simp [Site.region, roster, role]
  · cases a with
    | terminal₀ | terminal₁ | link₀ | link₁ | extra =>
      rcases hi with rfl | rfl <;> simp [Site.region, roster, role, Map.role]
    | alpha e =>
      cases s with
      | old | end₀ | end₁ => simp [incident, Map.source, Map.target] at hi
      | aux a =>
        cases a <;> simp [incident, Map.source, Map.target, Site.region, roster, role, Map.role] at hi ⊢
    | beta | gamma =>
      cases s with
      | old | end₀ | end₁ => simp [incident, Map.source, Map.target] at hi
      | aux a =>
        cases a <;> simp [incident, Map.source, Map.target, Site.region, roster, role, Map.role] at hi ⊢

private theorem read_role (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (i : Name d g) (hi : incident s u i) : readName s (role hd i) = i := by
  rcases i with (c | b) | a
  · rfl
  · cases b <;> rfl
  · cases a with
    | terminal₀ | terminal₁ | link₀ | link₁ =>
      rcases hi with rfl | rfl <;> rfl
    | extra i =>
      simp [role, Map.role, readName]
    | beta | gamma => rfl
    | alpha e =>
      cases s with
      | old | end₀ | end₁ => simp [incident, Map.source, Map.target] at hi
      | aux a =>
        cases a with
        | p₀ | p₁ | r₁ => simp [incident, Map.source, Map.target] at hi
        | j₀ | j₁ =>
          simp [incident, Map.source, Map.target] at hi
          subst e
          rfl
        | r₀ x =>
          simp [incident, Map.source, Map.target] at hi
          have he : (x.1, (⟨0,fun _ => Nat.zero_le _⟩ : Box g)) = e :=
            Prod.ext hi.1 (Subtype.ext hi.2.symm)
          exact congrArg (fun v => Sum.inr (Map.alpha v)) he

theorem unique (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (i j : Name d g) (hi : incident s u i) (hj : incident s u j)
    (he : role hd i = role hd j) : i = j :=
  (read_role hd s u i hi).symm.trans
    ((congrArg (readName s) he).trans (read_role hd s u j hj))

private theorem read_central (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (hs : s = .aux .p₀ ∨ s = .aux .p₁) (i : Fin (d-1)) :
    incident s u (readName s (.central i)) ∧
      role hd (readName s (.central i)) = .central i := by
  rw [readName]
  split
  · refine ⟨hs, congrArg Role.central (Fin.ext ?_)⟩
    simp only [decide_eq_true_eq]
    split <;> omega
  · refine ⟨hs, congrArg Role.central (Fin.ext ?_)⟩
    exact Nat.sub_add_cancel (by omega)

private theorem realize (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (b : Role d) (hb : b ∈ roster u s.region) :
    incident s u (readName s b) ∧ role hd (readName s b) = b := by
  cases s with
  | old =>
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨hc,rfl⟩
  | end₀ | end₁ =>
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [incident, readName, Map.source, Map.target, role, Map.role]
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨hc,rfl⟩
  | aux a =>
    cases a with
    | r₀ | r₁ | j₀ | j₁ =>
      simp only [Site.region, roster, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hb
      rcases hb with rfl | rfl | ⟨i, rfl⟩ <;>
        simp [incident,readName,Map.source,Map.target,role,Map.role]
    | p₀ | p₁ =>
      simp only [Site.region, roster, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hb
      rcases hb with rfl | ⟨i,rfl⟩
      · simp [incident,readName,Map.source,Map.target,role,Map.role]
      · exact read_central hd _ u (by simp) i

theorem incidence (hd : 3 ≤ d) (s : Site d g) (u : Finset (Color d))
    (h : ∀ a, s = .aux a → u = ∅) (b : Role d) :
    b ∈ roster u s.region ↔ ∃ i, incident s u i ∧ role hd i = b := by
  constructor
  · exact fun hb => ⟨readName s b, realize hd s u b hb⟩
  · rintro ⟨i,hi,rfl⟩
    exact recover hd s u h i hi

end Paper2.Layout
