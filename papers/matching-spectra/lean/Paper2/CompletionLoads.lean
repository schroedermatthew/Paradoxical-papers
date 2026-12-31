import Paper2.CompletionColors
import Paper2.Arrows

/-!
# Completion loads from the named edges (§§8.1–8.2)

The old loads are retained separately. Every other summand in a
vertex sum comes from the finite incidence table. In particular the
source of an α edge at J₁ need not be constant on a zero-deficit cell.
-/

noncomputable section
open Classical
namespace Paper2.CompletionColors

variable {d t : ℕ} {V I : Type*} [TopologicalSpace V] {G : Graph V I}
  {hd : 3 ≤ d}

namespace Table

variable (T : Table G hd) {M : Type*} [AddCommMonoid M]

/-- Put a role-dependent value on each active edge and zero elsewhere. -/
def lift (w : V → Role d → M) (x : V) (i : I) : M :=
  if x ∈ G.active i then w x (T.role i) else 0

theorem valid_lift (w : V → Role d → M)
    (h : ∀ x i, x ∈ G.active i → w (G.turn i x) (T.role i) = w x (T.role i)) :
    G.Valid (T.lift w) := by
  constructor
  · intro x i hi
    simp [lift, hi]
  · intro x i hi
    simp [lift, hi, G.stays _ _ hi, h x i hi]

theorem lc_lift [Finite I] (w : V → Role d → M) (hw : IsLocallyConstant w) :
    IsLocallyConstant (T.lift w) :=
  locallyConstant_pi fun i =>
    lc_if (G.clopen i) (hw.comp fun w => w (T.role i)) (.const 0)

theorem sum_lift [Fintype I] (w : V → Role d → M) (x : V) :
    ∑ i, T.lift w x i = ∑ b ∈ roster (T.old x) (T.region x), w x b := by
  let S := Finset.univ.filter fun i => x ∈ G.active i
  have hs : S.image T.role = roster (T.old x) (T.region x) := by
    ext a
    rw [T.incident]
    simp [S]
  have inj : Set.InjOn T.role (↑S : Set I) := by
    intro i hi j hj
    exact T.unique x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [← hs, Finset.sum_image inj]
  simp only [lift, S, Finset.sum_filter]

end Table

/-- Copied deficits agree on terminal edges and R–J links. On α,
they agree from J₀. The target of an α edge from R₀ has deficit zero. -/
def Agreement (a : Role d) (r s : Region d) (z w : Fin t → ℕ) : Prop :=
  match a with
  | .terminal | .link _ => z = w
  | .alpha => if r.isR₀ then w = 0 else if s.isR₀ then z = 0 else z = w
  | _ => True

def oldTotal (g z : Fin t → ℕ) : Region d → Fin t → ℕ
  | .old => g
  | .terminal _ => g - z
  | _ => 0

/-- The distinguished link and the central identity are indexed by 0. -/
def bonus (g z : Fin t → ℕ) (r : Region d) : Role d → Fin t → ℕ
  | .terminal => z
  | .link i => if i.val = 0 then g - z else 0
  | .alpha => if r.isR₀ then 0 else z
  | .central i => if i.val = 0 then g else 0
  | _ => 0

theorem Agreement.bonus_eq {a : Role d} {r s : Region d} {z w : Fin t → ℕ}
    (h : Agreement a r s z w) (g : Fin t → ℕ) :
    bonus g w s a = bonus g z r a := by
  cases a <;> simp [Agreement, bonus] at h ⊢
  · exact h.symm
  · rw [h]
  · cases hr : r.isR₀ <;> cases hs : s.isR₀ <;> simp [hr, hs] at h ⊢ <;> simp [h]

private theorem sum_link (hd : 3 ≤ d) (g z : Fin t → ℕ) (r : Region d) :
    ∑ b ∈ Finset.univ.image Role.link, bonus g z r b = g - z := by
  let i : Fin (d-2) := ⟨0, by omega⟩
  have inj : Function.Injective (Role.link (d := d)) := fun _ _ h => Role.link.inj h
  rw [Finset.sum_image inj.injOn, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [bonus, i]
  · intro j _ hj
    simp [bonus, show j.val ≠ 0 from fun e => hj (Fin.ext e)]

private theorem sum_central (hd : 3 ≤ d) (g z : Fin t → ℕ) (r : Region d) :
    ∑ b ∈ Finset.univ.image Role.central, bonus g z r b = g := by
  let i : Fin (d-1) := ⟨0, by omega⟩
  have inj : Function.Injective (Role.central (d := d)) := fun _ _ h => Role.central.inj h
  rw [Finset.sum_image inj.injOn, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [bonus, i]
  · intro j _ hj
    simp [bonus, show j.val ≠ 0 from fun e => hj (Fin.ext e)]

theorem sum_bonus (hd : 3 ≤ d) (g z : Fin t → ℕ) (hz : z ≤ g) (r : Region d)
    (s : Finset (Color d)) :
    oldTotal g z r + (∑ b ∈ roster s r, bonus g z r b) = g := by
  cases r <;>
    simp [oldTotal, roster, sum_link hd, sum_central hd] <;>
    simp [bonus, Region.isR₀,
      add_tsub_cancel_of_le hz, tsub_add_cancel_of_le hz]

namespace Table

variable [Fintype I] (T : Table G hd) (g : Fin t → ℕ) (z : V → Fin t → ℕ)
    (v : V → I → Fin t → ℕ)

/-- Add the §8.1 table to the old vector marks. -/
def marks : V → I → Fin t → ℕ :=
  v + T.lift (fun x => bonus g (z x) (T.region x))

theorem vector_load (hlz : IsLocallyConstant z) (hle : ∀ x, z x ≤ g)
    (hmatch : ∀ x i, x ∈ G.active i →
      Agreement (T.role i) (T.region x) (T.region (G.turn i x)) (z x) (z (G.turn i x)))
    (hv : G.Valid v) (hlv : IsLocallyConstant v)
    (hsum : ∀ x, ∑ i, v x i = oldTotal g (z x) (T.region x)) :
    G.Valid (T.marks g z v) ∧ IsLocallyConstant (T.marks g z v) ∧
      ∀ x, ∑ i, T.marks g z v x i = g := by
  let w := fun x => bonus g (z x) (T.region x)
  have h := T.valid_lift w fun x i hi => (hmatch x i hi).bonus_eq g
  have hlw : IsLocallyConstant w := hlz.comp₂ T.locally (bonus g)
  refine ⟨⟨?_,?_⟩, hlv.add (T.lc_lift w hlw), ?_⟩
  · intro x i hi
    change v x i + T.lift w x i = 0
    rw [hv.off _ _ hi, h.off _ _ hi, zero_add]
  · intro x i hi
    change v (G.turn i x) i + T.lift w (G.turn i x) i = v x i + T.lift w x i
    rw [hv.symm _ _ hi, h.symm _ _ hi]
  · intro x
    change ∑ i, (v x i + T.lift w x i) = g
    rw [Finset.sum_add_distrib, hsum x, T.sum_lift]
    exact sum_bonus hd g _ (hle x) _ _

theorem clopen_generator (hlz : IsLocallyConstant z) (hle : ∀ x, z x ≤ g)
    (hmatch : ∀ x i, x ∈ G.active i →
      Agreement (T.role i) (T.region x) (T.region (G.turn i x)) (z x) (z (G.turn i x)))
    (hv : G.Valid v) (hlv : IsLocallyConstant v)
    (hsum : ∀ x, ∑ i, v x i = oldTotal g (z x) (T.region x)) (j : Fin t) :
    g j ∈ G.clopenSpectrum := by
  obtain ⟨hw, hl, hs⟩ := T.vector_load g z v hlz hle hmatch hv hlv hsum
  refine ⟨fun x i => T.marks g z v x i j, ⟨⟨?_, ?_⟩, ?_⟩, hl.comp fun w i => w i j⟩
  · intro x i hi
    exact congrFun (hw.off x i hi) j
  · intro x i hi
    exact congrFun (hw.symm x i hi) j
  · intro x
    simpa only [Finset.sum_apply] using congrFun (hs x) j

end Table

/-- The outgoing map for a terminal or auxiliary source. Only old
nonterminal vertices continue to send along the old names. -/
def outgoing (hd : 3 ≤ d) : Region d → Option (Role d)
  | .old => none
  | .terminal _ => some .terminal
  | .r₀ _ | .j₀ _ => some .alpha
  | .r₁ _ | .j₁ _ _ => some .beta
  | .p₀ => some (.central ⟨0, Nat.sub_pos_of_lt (lt_of_lt_of_le (show 1 < 3 by decide) hd)⟩)
  | .p₁ => some .gamma

/-- Incoming maps never use old vertices, including terminals. -/
def incoming (hd : 3 ≤ d) : Region d → Option (Role d)
  | .old | .terminal _ => none
  | .r₀ _ | .r₁ _ => some .terminal
  | .j₀ _ => some .gamma
  | .j₁ _ _ => some .alpha
  | .p₀ => some .beta
  | .p₁ => some (.central ⟨0, Nat.sub_pos_of_lt (lt_of_lt_of_le (show 1 < 3 by decide) hd)⟩)

def picked (o : Option (Role d)) (a : Role d) : ℕ := if o = some a then 1 else 0

private theorem pick_old (hd : 3 ≤ d) (r : Region d) (i : Color d) :
    picked (outgoing hd r) (.old i) = 0 ∧ picked (incoming hd r) (.old i) = 0 := by
  cases r <;> simp [picked, outgoing, incoming]

theorem Along.pick (hd : 3 ≤ d) {r s : Region d} {a : Role d} (h : Along a r s) :
    picked (outgoing hd r) a = picked (incoming hd s) a ∧
    picked (incoming hd r) a = picked (outgoing hd s) a := by
  cases h with
  | old i r s => simp [(pick_old hd r i).1, (pick_old hd r i).2,
      (pick_old hd s i).1, (pick_old hd s i).2]
  | _ => simp [outgoing, incoming, picked]

theorem Compatible.pick (hd : 3 ≤ d) {r s : Region d} {a : Role d} (h : Compatible a r s) :
    picked (outgoing hd r) a = picked (incoming hd s) a ∧
    picked (incoming hd r) a = picked (outgoing hd s) a := by
  rcases h with h | h
  · exact h.pick hd
  · exact ⟨(h.pick hd).2.symm, (h.pick hd).1.symm⟩

private theorem sum_none (s : Finset (Role d)) : ∑ a ∈ s, picked none a = 0 := by
  simp [picked]

private theorem sum_some (s : Finset (Role d)) (a : Role d) :
    ∑ b ∈ s, picked (some a) b = if a ∈ s then 1 else 0 := by
  simp [picked]

def Region.original : Region d → Bool
  | .old | .terminal _ => true
  | _ => false

theorem sum_outgoing (hd : 3 ≤ d) (s : Finset (Color d)) (r : Region d) :
    ∑ a ∈ roster s r, picked (outgoing hd r) a = if r = .old then 0 else 1 := by
  cases r <;> simp only [outgoing, sum_none, sum_some] <;> simp [roster]

theorem sum_incoming (hd : 3 ≤ d) (s : Finset (Color d)) (r : Region d) :
    ∑ a ∈ roster s r, picked (incoming hd r) a = if r.original then 0 else 1 := by
  cases r <;> simp only [incoming, sum_none, sum_some] <;> simp [roster, Region.original]

namespace Table

variable [Fintype I] (T : Table G hd) (k : ℕ) (w : V → I → ℕ)

/-- In either direction use the designated outgoing role at the source
and the corresponding incoming role at its target. -/
def arrowData (hw : G.Valid w) (hl : IsLocallyConstant w)
    (hfull : ∀ x, T.region x = .old → ∑ i, w x i = k)
    (hbound : ∀ x, ∑ i, w x i ≤ k)
    (hoff : ∀ x, (T.region x).original = false → ∑ i, w x i = 0)
    (A : Set V) (hA : IsClopen A)
    (hflip : ∀ x i, x ∈ G.active i → (G.turn i x ∈ A ↔ x ∉ A)) :
    G.ArrowData A k := by
  let U := A ∩ {x | T.region x = .old}
  let f := fun x => if x ∈ A then picked (outgoing hd (T.region x))
    else picked (incoming hd (T.region x))
  refine ⟨U, Set.inter_subset_left, hA.inter (T.locally.isClopen_fiber .old),
    w, hw, hl, fun x hx => hfull x hx.2, hbound, T.lift f, ?_, ?_, ?_, ?_⟩
  · apply T.valid_lift
    intro x i hx
    have h := (T.compatible x i hx).pick hd
    by_cases ha : x ∈ A
    · simpa [f, hflip x i hx, ha] using h.1.symm
    · simpa [f, hflip x i hx, ha] using h.2.symm
  · exact T.lc_lift f (lc_if hA (T.locally.comp fun r => picked (outgoing hd r))
      (T.locally.comp fun r => picked (incoming hd r)))
  · intro x hx hu
    have hn : T.region x ≠ .old := fun he => hu ⟨hx, he⟩
    rw [T.sum_lift]
    simp only [f, ite_eq_left hx, sum_outgoing, ite_eq_right hn]
  · intro x hx
    rw [T.sum_lift]
    simp only [f, ite_eq_right hx, sum_incoming]
    cases e : (T.region x).original with
    | true => exact Or.inl rfl
    | false => exact Or.inr ⟨rfl, hoff x e⟩

def both_arrows (hw : G.Valid w) (hl : IsLocallyConstant w)
    (hfull : ∀ x, T.region x = .old → ∑ i, w x i = k)
    (hbound : ∀ x, ∑ i, w x i ≤ k)
    (hoff : ∀ x, (T.region x).original = false → ∑ i, w x i = 0) :
    G.ArrowData G.left k × G.ArrowData G.leftᶜ k :=
  ⟨T.arrowData k w hw hl hfull hbound hoff G.left G.left_clopen
      (fun x i hx => G.changes i x hx),
    T.arrowData k w hw hl hfull hbound hoff G.leftᶜ G.left_clopen.compl
      (fun x i hx => by simp only [Set.mem_compl_iff, G.changes i x hx])⟩

end Table

end Paper2.CompletionColors

