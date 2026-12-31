import Paper2.Recolor

/-!
# The completion's palette and degree (§7.3)

The finite star at a point is prescribed by its region and, at old
vertices, the set of old colors present there. The Boolean on J₁ records
which of the two source regions of α contains its neighbor. It may vary
locally within J₁, including on the zero-vector cell.

The paper numbers the colors starting at one. We use Fin (d+1), so
the third color is 2 and the priority color is Fin.last d.
-/

noncomputable section
open Classical
namespace Paper2.CompletionColors

variable {d : ℕ}

abbrev Color (d : ℕ) := Fin (d+1)

inductive Region (d : ℕ) where
  | old
  | terminal (c : Color d)
  | r₀ (c : Color d)
  | r₁ (c : Color d)
  | j₀ (c : Color d)
  | j₁ (c : Color d) (fromR : Bool)
  | p₀
  | p₁
  deriving DecidableEq, Fintype

/-- Names here describe roles. Different disjoint clopen pieces may be
given different names in the input graph and have the same role. -/
inductive Role (d : ℕ) where
  | old (i : Color d)
  | terminal
  | link (i : Fin (d-2))
  | alpha
  | beta
  | gamma
  | central (i : Fin (d-1))
  deriving DecidableEq, Fintype

def first : Color d := ⟨0, by omega⟩
def second (hd : 3 ≤ d) : Color d := ⟨1, by omega⟩
def third (hd : 3 ≤ d) : Color d := ⟨2, by omega⟩
def priority (d : ℕ) : Color d := Fin.last d

theorem priority_ne_third (hd : 3 ≤ d) : priority d ≠ third hd := by
  intro h
  have : d = 2 := congrArg Fin.val h
  omega

/-- Local colors 4 through d+1. -/
def high (i : Fin (d-2)) : Color d := ⟨i.val + 3, by omega⟩

/-- All central colors except the third and the last. -/
def interior (i : Fin (d-1)) : Color d :=
  ⟨if i.val < 2 then i.val else i.val + 1, by split <;> omega⟩

theorem interior_injective : Function.Injective (interior (d := d)) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [interior] at he
  exact Fin.ext (by split_ifs at he <;> omega)

theorem interior_ne_third (hd : 3 ≤ d) (i : Fin (d-1)) : interior i ≠ third hd := by
  intro h
  have he := congrArg Fin.val h
  simp only [interior, third] at he
  split_ifs at he <;> omega

theorem interior_ne_last (i : Fin (d-1)) : interior i ≠ priority d := by
  intro h
  have he := congrArg Fin.val h
  simp only [interior, priority, Fin.val_last] at he
  split_ifs at he <;> omega


theorem interior_range (hd : 3 ≤ d) (j : Color d) :
    (∃ i, interior i = j) ↔ j ≠ third hd ∧ j ≠ priority d := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨interior_ne_third hd i, interior_ne_last i⟩
  · intro hj
    have ht : j.val ≠ 2 := fun he => hj.1 (Fin.ext he)
    have hp : j.val ≠ d := fun he => hj.2 (Fin.ext he)
    by_cases h : j.val < 2
    · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
      simp [interior, h]
    · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
      simp only [interior]
      split <;> omega

/-- The class permutation interchanges local 2 and the specified missing
color, leaving 3 fixed in every allowed class. -/
def perm (hd : 3 ≤ d) (c : Color d) : Equiv.Perm (Color d) := Equiv.swap (second hd) c

@[simp] theorem perm_second (hd : 3 ≤ d) (c : Color d) : perm hd c (second hd) = c :=
  Equiv.swap_apply_left _ _

theorem perm_third (hd : 3 ≤ d) {c : Color d} (hc : c ≠ third hd) :
    perm hd c (third hd) = third hd :=
  Equiv.swap_apply_of_ne_of_ne (by intro h; have : (2 : ℕ) = 1 := congrArg Fin.val h; omega)
    hc.symm

def Region.chosen (hd : 3 ≤ d) : Region d → Color d
  | .terminal c | .r₀ c | .r₁ c | .j₀ c | .j₁ c _ => c
  | _ => second hd

def Region.fromR : Region d → Bool
  | .r₀ _ => true
  | .j₁ _ b => b
  | _ => false

/-- The color table of §7.3, evaluated at either endpoint. -/
def assign (hd : 3 ≤ d) (r : Region d) : Role d → Color d
  | .old i => i
  | .terminal => r.chosen hd
  | .link i => perm hd (r.chosen hd) (high i)
  | .alpha => perm hd (r.chosen hd) (if r.fromR then first else second hd)
  | .beta | .gamma => third hd
  | .central i => interior i

/-- The required incident roles at each region. -/
def roster (s : Finset (Color d)) : Region d → Finset (Role d)
  | .old => s.image Role.old
  | .terminal _ => insert .terminal (s.image Role.old)
  | .r₀ _ => insert .terminal (insert .alpha (Finset.univ.image Role.link))
  | .r₁ _ => insert .terminal (insert .beta (Finset.univ.image Role.link))
  | .j₀ _ => insert .alpha (insert .gamma (Finset.univ.image Role.link))
  | .j₁ _ _ => insert .alpha (insert .beta (Finset.univ.image Role.link))
  | .p₀ => insert .beta (Finset.univ.image Role.central)
  | .p₁ => insert .gamma (Finset.univ.image Role.central)

/-- The old degree and missing-color hypotheses, and the exclusion
of global 3 as a class color. -/
def Ready (hd : 3 ≤ d) (s : Finset (Color d)) : Region d → Prop
  | .old => s.card = d
  | .terminal c => s.card = d - 1 ∧ c ∉ s ∧ c ≠ third hd
  | .r₀ c | .r₁ c | .j₀ c | .j₁ c _ => c ≠ third hd
  | .p₀ | .p₁ => True

private theorem old_inj : Function.Injective (Role.old (d := d)) :=
  fun _ _ h => Role.old.inj h

private theorem link_inj : Function.Injective (Role.link (d := d)) :=
  fun _ _ h => Role.link.inj h

private theorem central_inj : Function.Injective (Role.central (d := d)) :=
  fun _ _ h => Role.central.inj h

theorem roster_card (hd : 3 ≤ d) (s : Finset (Color d)) (r : Region d) (h : Ready hd s r) :
    (roster s r).card = d := by
  cases r <;>
    simp [Ready, roster, Finset.card_image_of_injective _ old_inj,
      Finset.card_image_of_injective _ link_inj,
      Finset.card_image_of_injective _ central_inj] at h ⊢ <;> omega

private theorem inj_put {f : Role d → Color d} {s : Finset (Role d)} {a : Role d}
    (hs : Set.InjOn f (s : Set (Role d))) (ha : ∀ b ∈ s, f a ≠ f b) :
    Set.InjOn f (↑(insert a s) : Set (Role d)) := by
  intro i hi j hj eq
  rcases Finset.mem_insert.mp hi with hi' | hi' <;>
    rcases Finset.mem_insert.mp hj with hj' | hj'
  · exact hi'.trans hj'.symm
  · exact (ha _ hj' ((congrArg f hi').symm.trans eq)).elim
  · exact (ha _ hi' ((congrArg f hj').symm.trans eq.symm)).elim
  · exact hs hi' hj' eq

private theorem inj_image {T : Type} (s : Finset T) (g : T → Role d) (f : Role d → Color d)
    (h : Function.Injective fun x => f (g x)) :
    Set.InjOn f (↑(s.image g) : Set (Role d)) := by
  intro i hi j hj eq
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
  exact congrArg g (h eq)

private theorem high_inj : Function.Injective (high (d := d)) := by
  intro i j h
  have he := congrArg Fin.val h
  exact Fin.ext (Nat.add_right_cancel he)

private theorem pair_links (hd : 3 ≤ d) (r : Region d) (a b : Role d) (u v : Color d)
    (hu : u.val < 3) (hv : v.val < 3) (hne : u ≠ v)
    (ha : assign hd r a = perm hd (r.chosen hd) u)
    (hb : assign hd r b = perm hd (r.chosen hd) v) :
    Set.InjOn (assign hd r)
      (↑(insert a (insert b (Finset.univ.image Role.link))) : Set (Role d)) := by
  have sep (c : Color d) (hc : c.val < 3) (k : Fin (d-2)) :
      perm hd (r.chosen hd) c ≠ assign hd r (.link k) := by
    apply (perm hd (r.chosen hd)).injective.ne
    intro he
    have : c.val = k.val + 3 := congrArg Fin.val he
    omega
  apply inj_put
  · apply inj_put
    · exact inj_image _ _ _ ((perm hd (r.chosen hd)).injective.comp high_inj)
    · intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      rw [hb]
      exact sep v hv k
  · intro i hi
    rw [ha]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hb]
      exact (perm hd (r.chosen hd)).injective.ne hne
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact sep u hu k

private theorem central_star (hd : 3 ≤ d) (r : Region d) (a : Role d)
    (ha : assign hd r a = third hd) :
    Set.InjOn (assign hd r) (↑(insert a (Finset.univ.image Role.central)) : Set (Role d)) := by
  apply inj_put
  · exact inj_image _ _ _ interior_injective
  · intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    rw [ha]
    exact (interior_ne_third hd k).symm

/-- The indicated d roles at each vertex have distinct global colors. -/
theorem proper (hd : 3 ≤ d) (s : Finset (Color d)) (r : Region d) (h : Ready hd s r) :
    Set.InjOn (assign hd r) (↑(roster s r) : Set (Role d)) := by
  have h₁ : (first (d := d)).val < 3 := show (0 : ℕ) < 3 from by decide
  have h₂ : (second hd).val < 3 := show (1 : ℕ) < 3 from by decide
  have h₃ : (third hd).val < 3 := show (2 : ℕ) < 3 from by decide
  have h₂₁ : second hd ≠ first := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  have h₂₃ : second hd ≠ third hd := fun e => by
    have : (1 : ℕ) = 2 := congrArg Fin.val e
    omega
  have h₁₃ : first ≠ third hd := fun e => by
    have : (0 : ℕ) = 2 := congrArg Fin.val e
    omega
  cases r with
  | old => exact inj_image _ _ _ Function.injective_id
  | terminal c =>
    apply inj_put
    · exact inj_image _ _ _ Function.injective_id
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      change c ≠ j
      exact fun e => h.2.1 (e.symm ▸ hj)
  | r₀ c =>
    exact pair_links hd _ .terminal .alpha _ _ h₂ h₁ h₂₁ (perm_second hd c).symm rfl
  | r₁ c =>
    exact pair_links hd _ .terminal .beta _ _ h₂ h₃ h₂₃ (perm_second hd c).symm
      (perm_third hd (c := c) h).symm
  | j₀ c =>
    exact pair_links hd _ .alpha .gamma _ _ h₂ h₃ h₂₃ rfl (perm_third hd (c := c) h).symm
  | j₁ c fromR =>
    cases fromR
    · exact pair_links hd _ .alpha .beta _ _ h₂ h₃ h₂₃ rfl (perm_third hd (c := c) h).symm
    · exact pair_links hd _ .alpha .beta _ _ h₁ h₃ h₁₃ rfl (perm_third hd (c := c) h).symm
  | p₀ => exact central_star hd _ .beta rfl
  | p₁ => exact central_star hd _ .gamma rfl

/-- The permitted endpoints of the named maps, recorded in one
orientation only. The terminal and R–J edges can occur on either side. -/
inductive Along : Role d → Region d → Region d → Prop
  | old (i : Color d) (r s : Region d) : Along (.old i) r s
  | terminal₀ (c : Color d) : Along .terminal (.terminal c) (.r₁ c)
  | terminal₁ (c : Color d) : Along .terminal (.terminal c) (.r₀ c)
  | link₀ (i : Fin (d-2)) (c : Color d) : Along (.link i) (.r₁ c) (.j₀ c)
  | link₁ (i : Fin (d-2)) (c : Color d) (b : Bool) : Along (.link i) (.r₀ c) (.j₁ c b)
  | alphaR (c : Color d) : Along .alpha (.r₀ c) (.j₁ c true)
  | alphaJ (c : Color d) : Along .alpha (.j₀ c) (.j₁ c false)
  | betaR (c : Color d) : Along .beta (.r₁ c) .p₀
  | betaJ (c : Color d) (b : Bool) : Along .beta (.j₁ c b) .p₀
  | gamma (c : Color d) : Along .gamma .p₁ (.j₀ c)
  | central (i : Fin (d-1)) : Along (.central i) .p₀ .p₁

theorem Along.color (hd : 3 ≤ d) {a : Role d} {r s : Region d} (h : Along a r s) :
    assign hd r a = assign hd s a := by cases h <;> rfl

/-- The two orientations of each edge have the same role. -/
def Compatible (a : Role d) (r s : Region d) : Prop := Along a r s ∨ Along a s r

theorem Compatible.color (hd : 3 ≤ d) {a : Role d} {r s : Region d} (h : Compatible a r s) :
    assign hd r a = assign hd s a := by
  rcases h with h | h
  · exact h.color hd
  · exact (h.color hd).symm

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I} {hd : 3 ≤ d}

/-- Data tested on the original named graph. The incident tests record
the list of roles, one name per role at each point. They do not refer
to the recoloring or assume regularity of the completed graph. -/
structure Table (G : Graph V I) (hd : 3 ≤ d) where
  region : V → Region d
  locally : IsLocallyConstant region
  role : I → Role d
  old : V → Finset (Color d)
  ready : ∀ x, Ready hd (old x) (region x)
  incident : ∀ x a, a ∈ roster (old x) (region x) ↔ ∃ i, x ∈ G.active i ∧ role i = a
  unique : ∀ x i k, x ∈ G.active i → x ∈ G.active k → role i = role k → i = k
  compatible : ∀ x i, x ∈ G.active i → Compatible (role i) (region x) (region (G.turn i x))

namespace Table

/-- Special case where the disjoint pieces in each role are already united. -/
def of_roles (G : Graph V (Role d)) (hd : 3 ≤ d) (r : V → Region d)
    (hl : IsLocallyConstant r) (s : V → Finset (Color d))
    (hr : ∀ x, Ready hd (s x) (r x))
    (hi : ∀ x a, x ∈ G.active a ↔ a ∈ roster (s x) (r x))
    (hc : ∀ x a, x ∈ G.active a → Compatible a (r x) (r (G.turn a x))) :
    Table G hd where
  region := r
  locally := hl
  role := id
  old := s
  ready := hr
  incident x a := by simp [hi]
  unique _ _ _ _ _ he := he
  compatible := hc

variable (T : Table G hd)

/-- Apply the finite color table, retaining the old colors. -/
def recoloring : G.Recoloring (Color d) where
  color x i := assign hd (T.region x) (T.role i)
  locally i :=
    (T.locally.comp (fun r => assign hd r (T.role i))).comp_continuous continuous_subtypeVal
  same x i hx := ((T.compatible x i hx).color hd).symm
  proper x i k hi hk he :=
    T.unique x i k hi hk ((proper hd _ _ (T.ready x))
        ((T.incident x _).mpr ⟨i,hi,rfl⟩) ((T.incident x _).mpr ⟨k,hk,rfl⟩) he)

theorem old_color (x : V) {i : I} {c : Color d} (hi : T.role i = .old c) :
    T.recoloring.color x i = c := by
  change assign hd (T.region x) (T.role i) = c
  rw [hi]
  rfl

variable [Fintype I]

theorem old_turn {x : V} {i : I} {c : Color d} (hi : T.role i = .old c)
    (hx : x ∈ G.active i) :
    x ∈ T.recoloring.graph.active c ∧ T.recoloring.graph.turn c x = G.turn i x := by
  exact ⟨(T.recoloring.active_iff x c).mpr ⟨i, hx, T.old_color x hi⟩,
    by rw [← T.old_color x hi]; exact T.recoloring.turn_eq hx⟩


/-- The new active colors can be read directly from the local table. -/
theorem active_iff (x : V) (j : Color d) :
    x ∈ T.recoloring.graph.active j ↔
      ∃ a ∈ roster (T.old x) (T.region x), assign hd (T.region x) a = j := by
  rw [T.recoloring.active_iff]
  constructor
  · rintro ⟨i, hx, h⟩
    exact ⟨T.role i, (T.incident x _).mpr ⟨i, hx, rfl⟩, h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, hx, rfl⟩ := (T.incident x a).mp ha
    exact ⟨i, hx, h⟩

theorem central_active {x : V} (hx : T.region x = .p₀ ∨ T.region x = .p₁) (j : Color d) :
    x ∈ T.recoloring.graph.active j ↔ j ≠ priority d := by
  have h : (third hd = j ∨ ∃ i, interior i = j) ↔ j ≠ priority d := by
    rw [interior_range hd]
    have := priority_ne_third hd
    grind
  rw [T.active_iff]
  rcases hx with hx | hx <;> rw [hx] <;>
    simpa [roster, Finset.exists_mem_insert, assign] using h

include T in
theorem regular : G.Regular d := by
  intro x
  let S := Finset.univ.filter (fun i => x ∈ G.active i)
  have hs : (S.image T.role) = roster (T.old x) (T.region x) := by
    ext a
    rw [T.incident]
    simp [S]
  have inj : Set.InjOn T.role (↑S : Set I) := by
    intro i hi j hj
    exact T.unique x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  calc ∑ i, G.unitLoad x i = S.card := (Finset.card_filter _ _).symm
       _ = (S.image T.role).card := (Finset.card_image_iff.mpr inj).symm
       _ = d := by rw [hs]; exact roster_card hd _ _ (T.ready x)

theorem recolored_regular : T.recoloring.graph.Regular d :=
  T.recoloring.relabel.regular T.regular

theorem graph_eq : T.recoloring.graph.graph = G.graph :=
  T.recoloring.relabel.graph_eq

theorem acyclic (h : G.graph.IsAcyclic) : T.recoloring.graph.graph.IsAcyclic :=
  T.recoloring.relabel.acyclic h

end Table

/-- Retag only J₁. Before the α pieces have been tested one can use the
constant tag false on all of J₁. -/
def Region.tag (r : Region d) (b : Bool) : Region d :=
  match r with
  | .j₁ c _ => .j₁ c b
  | _ => r

def Region.isR₀ : Region d → Bool
  | .r₀ _ => true
  | _ => false

@[simp] theorem Region.tag_tag (r : Region d) (i j : Bool) :
    (r.tag i).tag j = r.tag j := by cases r <;> rfl

@[simp] theorem Region.tag_isR₀ (r : Region d) (i : Bool) :
    (r.tag i).isR₀ = r.isR₀ := by cases r <;> rfl

@[simp] theorem Region.tag_ready (r : Region d) (i : Bool) (s : Finset (Color d)) :
    Ready hd s (r.tag i) ↔ Ready hd s r := by cases r <;> rfl

@[simp] theorem Region.tag_roster (r : Region d) (i : Bool) (s : Finset (Color d)) :
    roster s (r.tag i) = roster s r := by cases r <;> rfl

private theorem Along.retag {a : Role d} {r s : Region d} {i j : Bool}
    (h : Along a r s) (hj : a = .alpha → j = r.isR₀) :
    Along a (r.tag i) (s.tag j) := by
  cases h with
  | old => exact .old _ _ _
  | terminal₀ => exact .terminal₀ _
  | terminal₁ => exact .terminal₁ _
  | link₀ => exact .link₀ _ _
  | link₁ => exact .link₁ _ _ _
  | alphaR => rw [hj rfl]; exact .alphaR _
  | alphaJ => rw [hj rfl]; exact .alphaJ _
  | betaR => exact .betaR _
  | betaJ => exact .betaJ _ _
  | gamma => exact .gamma _
  | central => exact .central _

/-- Test endpoint compatibility without prescribing the Boolean in J₁. -/
def Endpoints (a : Role d) (r s : Region d) : Prop :=
  ∃ i j : Bool, Compatible a (r.tag i) (s.tag j)

theorem Endpoints.retag {a : Role d} {r s : Region d} {i j : Bool}
    (h : Endpoints a r s) (hi : a = .alpha → i = s.isR₀)
    (hj : a = .alpha → j = r.isR₀) : Compatible a (r.tag i) (s.tag j) := by
  obtain ⟨u, v, h | h⟩ := h
  · left
    simpa only [Region.tag_tag] using h.retag (i := i) (j := j) (by simpa using hj)
  · right
    simpa only [Region.tag_tag] using h.retag (i := j) (j := i) (by simpa using hi)

variable (G : Graph V I) (r : V → Region d) (a : I → Role d)

/-- Detect the image of the R₀ part of α, even when α consists of
multiple names with disjoint ranges inside a single J₁ cell. -/
def alphaBit (x : V) : Bool :=
  if ∃ i, x ∈ G.active i ∧ a i = .alpha ∧ (r (G.turn i x)).isR₀ = true then true else false

theorem lc_alphaBit [Finite I] (hr : IsLocallyConstant r) :
    IsLocallyConstant (alphaBit G r a) := by
  let f (x : V) (i : I) := if x ∈ G.active i then (r (G.turn i x)).isR₀ else false
  have hf : IsLocallyConstant f := by
    apply locallyConstant_pi
    intro i
    exact lc_if (G.clopen i) ((hr.comp Region.isR₀).comp_continuous (G.turn i).continuous)
      (.const false)
  let g (w : I → Bool) := if ∃ i, w i = true ∧ a i = .alpha then true else false
  have he : alphaBit G r a = g ∘ f := by
    ext x
    simp [alphaBit, g, f, and_comm, and_left_comm]
  rw [he]
  exact hf.comp g

theorem alphaBit_eq (hu : ∀ x i j, x ∈ G.active i → x ∈ G.active j → a i = a j → i = j)
    {x : V} {i : I} (hx : x ∈ G.active i) (ha : a i = .alpha) :
    alphaBit G r a x = (r (G.turn i x)).isR₀ := by
  unfold alphaBit
  split
  · next h =>
      obtain ⟨j, hj, he, hb⟩ := h
      rw [hu x i j hx hj (ha.trans he.symm)]
      exact hb.symm
  · next h =>
      cases e : (r (G.turn i x)).isR₀ with
      | false => rfl
      | true => exact (h ⟨i, hx, ha, e⟩).elim

/-- Build the complete table from clopen region tests, the incidence
table, and the untagged endpoints of the named maps of §7.2. -/
def Table.of_endpoints [Finite I] (hd : 3 ≤ d) (hl : IsLocallyConstant r)
    (s : V → Finset (Color d)) (hr : ∀ x, Ready hd (s x) (r x))
    (hi : ∀ x b, b ∈ roster (s x) (r x) ↔ ∃ i, x ∈ G.active i ∧ a i = b)
    (hu : ∀ x i j, x ∈ G.active i → x ∈ G.active j → a i = a j → i = j)
    (he : ∀ x i, x ∈ G.active i → Endpoints (a i) (r x) (r (G.turn i x))) :
    Table G hd where
  region x := (r x).tag (alphaBit G r a x)
  locally := (hl.prodMk (lc_alphaBit G r a hl)).comp fun p => p.1.tag p.2
  role := a
  old := s
  ready x := (Region.tag_ready _ _ _).mpr (hr x)
  incident x b := by rw [Region.tag_roster]; exact hi x b
  unique := hu
  compatible x i hx := by
    apply (he x i hx).retag
    · exact alphaBit_eq G r a hu hx
    · intro ha
      rw [alphaBit_eq G r a hu (G.stays _ _ hx) ha, G.invol]

end Paper2.CompletionColors

