import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Paper11.MarkedTrees
import Paper11.RowTurn

/-!
# Paper 11: marks drawn at random (Sections 6.1 and 6.5)

The finite marks at one vertex form a block: they are given by a row, that is, by the index `k` of the block and a bijection from the slots onto the
places `0, …, h`. The marked tree `draw x ω` puts on the tree `x` the marks of the rows drawn with the random choices `ω`. Every tree with finite marks
arises in this way.
-/

namespace Paper11

open Set Function Paper3
open scoped OnePoint

/-- **Blocks.** If `d` different integers have mutual distances less than `d`, they are `k, …, k + h` in some order. -/
theorem exists_row_of_near {d : ℕ} (f : Fin d → ℤ) (h1 : Injective f) (h2 : ∀ a b, |f a - f b| ≤ (d - 1 : ℕ)) : ∃ ρ : Row d, ∀ a, f a = ρ.mark a := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; exact ⟨(0, 1), fun a => a.elim0⟩
  have : Nonempty (Fin d) := ⟨⟨0, h0⟩⟩
  obtain ⟨b, hb⟩ := Finite.exists_min f
  have h3 : ∀ a, (f a - f b).toNat < d := fun a => by
    have h4 := (abs_le.1 (h2 a b)).2
    omega
  let q : Fin d → Fin d := fun a => ⟨(f a - f b).toNat, h3 a⟩
  have h4 : Injective q := fun a a' h => h1 (by
    have h5 : (f a - f b).toNat = (f a' - f b).toNat := congrArg Fin.val h
    have h6 := hb a
    have h7 := hb a'
    omega)
  refine ⟨(f b, Equiv.ofBijective q (Finite.injective_iff_bijective.1 h4)), fun a => ?_⟩
  have h5 := hb a
  change f a = f b + (((f a - f b).toNat : ℕ) : ℤ)
  omega

namespace Row

variable {d : ℕ} (ρ : Row d)

theorem mark_injective : Injective ρ.mark := fun a b h => by
  rw [mark, mark] at h
  exact ρ.2.injective (Fin.ext (by omega))

theorem mark_sub (a b : Fin d) : |ρ.mark a - ρ.mark b| ≤ (d - 1 : ℕ) := by
  have h1 := (ρ.2 a).2
  have h2 := (ρ.2 b).2
  rw [mark, mark, abs_le]
  omega

theorem near {a b : Fin d} (h : a ≠ b) : Near (d - 1) (ρ.mark a : Mk) (ρ.mark b : Mk) :=
  Or.inr ⟨_, _, rfl, rfl, fun h1 => h (ρ.mark_injective h1), ρ.mark_sub a b⟩

end Row

namespace Kind

variable {d : ℕ} {K : Kind d}

/-- The number of the slot `s` at the vertex `w`. -/
noncomputable def slotPos (x : K.T) (w : RWord K.Col) (s : Option K.Col) : Fin d := posIn K.pos_d (slots x w) s

/-- The number of the slot that belongs to an edge. -/
noncomputable def edgePos (x : K.T) (w : RWord K.Col) (c : K.Col) : Fin d := slotPos x w (some c)

theorem slotPos_injOn {x : K.T} {w : RWord K.Col} (hw : Pres x w) : InjOn (slotPos x w) (slots x w) := posIn_injOn K.pos_d (card_slots hw)

theorem slotPos_surj {x : K.T} {w : RWord K.Col} (hw : Pres x w) (a : Fin d) : ∃ s ∈ slots x w, slotPos x w s = a :=
  posIn_surj K.pos_d (card_slots hw) a

theorem edgePos_turn {c : K.Col} {x : K.T} (h : x ∈ act c) (w : RWord K.Col) : edgePos (K.spec.fullTurn c x) w = edgePos x (w.step c) := by
  funext a; rw [edgePos, edgePos, slotPos, slotPos, slots_turn h]

open Classical in
/-- The marks given by a row at each vertex. -/
noncomputable def dress (x : K.T) (R : RWord K.Col → Row d) : K.Marks := fun w s =>
  if s ∈ slots x w then ((R w).mark (slotPos x w s) : Mk) else ∞

theorem dress_of_mem {x : K.T} {R : RWord K.Col → Row d} {w : RWord K.Col} {s : Option K.Col} (h : s ∈ slots x w) :
    dress x R w s = ((R w).mark (slotPos x w s) : Mk) := by classical exact ite_eq_left h

theorem dress_of_notMem {x : K.T} {R : RWord K.Col → Row d} {w : RWord K.Col} {s : Option K.Col} (h : s ∉ slots x w) :
    dress x R w s = ∞ := by classical exact ite_eq_right h

/-- Rows that agree along the edges give an allowed marked tree. -/
theorem isMarked_dress {x : K.T} {R : RWord K.Col → Row d}
    (hR : ∀ w c, some c ∈ slots x w → (R (w.neighbor c)).mark (edgePos x (w.neighbor c) c) = (R w).mark (edgePos x w c)) : IsMarked x (dress x R) := by
  refine ⟨fun w s hs => dress_of_notMem hs, fun w s hs s' hs' hss => ?_, fun w c hc => ?_⟩
  · rw [dress_of_mem hs, dress_of_mem hs']
    exact (R w).near fun h => hss (slotPos_injOn (pres_of_mem hs) hs hs' h)
  · rw [dress_of_mem (some_mem_neighbor hc), dress_of_mem hc]
    exact congrArg _ (hR w c hc)

/-- **The marked tree with the marks drawn by `ω`.** -/
noncomputable def draw (x : K.T) (ω : Idx K.Col d → Row d) : K.H :=
  ⟨(x, dress x (rows (edgePos x) ω)), isMarked_dress fun w c _ => rows_edge (edgePos x) ω w c⟩

theorem forget_draw (x : K.T) (ω : Idx K.Col d → Row d) : forget (draw x ω) = x := rfl

theorem mark_draw {x : K.T} (ω : Idx K.Col d → Row d) {w : RWord K.Col} {s : Option K.Col} (h : s ∈ slots x w) :
    mark (draw x ω) w s = ((rows (edgePos x) ω w).mark (slotPos x w s) : Mk) := dress_of_mem h

/-- All drawn marks are finite. -/
theorem draw_notMem (x : K.T) (ω : Idx K.Col d → Row d) : draw x ω ∉ zset (K := K) := fun h => by
  obtain ⟨s, hs, -⟩ := slotPos_surj (pres_nil x) ⟨0, K.pos_d⟩
  have h1 := h RWord.nil s
  rw [mark_draw ω hs] at h1
  exact OnePoint.coe_ne_infty _ h1

/-- **The marks at a vertex of a tree with finite marks are the members of one block, each once.** -/
theorem exists_row {p : K.H} (hp : p ∉ zset) {w : RWord K.Col} (hw : Pres (forget p) w) :
    ∃ ρ : Row d, ∀ s ∈ slots (forget p) w, mark p w s = (ρ.mark (slotPos (forget p) w s) : Mk) := by
  choose s hs hsa using slotPos_surj hw
  have h1 : ∀ a, ∃ n : ℤ, mark p w (s a) = n := fun a => by
    obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hp (mem_zset_of (hs a) h)
    exact ⟨n, hn.symm⟩
  choose f hf using h1
  have hss : ∀ {a b}, a ≠ b → s a ≠ s b := fun {a b} hab h => hab (by rw [← hsa a, ← hsa b, h])
  have h2 : ∀ {a b}, a ≠ b → f a ≠ f b ∧ |f a - f b| ≤ (d - 1 : ℕ) := fun {a b} hab => by
    rcases p.2.near w _ (hs a) _ (hs b) (hss hab) with ⟨h3, -⟩ | ⟨m, n, h3, h4, h5, h6⟩
    · exact absurd ((hf a).symm.trans h3) (OnePoint.coe_ne_infty _)
    · rw [OnePoint.coe_injective ((hf a).symm.trans h3), OnePoint.coe_injective ((hf b).symm.trans h4)]
      exact ⟨h5, h6⟩
  obtain ⟨ρ, hρ⟩ := exists_row_of_near f (fun a b h => by_contra fun hab => (h2 hab).1 h) fun a b => by
    by_cases hab : a = b
    · rw [hab, sub_self, abs_zero]; positivity
    · exact (h2 hab).2
  refine ⟨ρ, fun t ht => ?_⟩
  have h3 : t = s (slotPos (forget p) w t) := slotPos_injOn hw ht (hs _) (hsa _).symm
  rw [← hρ, ← hf, ← h3]

/-- **Every tree with finite marks can be drawn.** -/
theorem exists_draw {p : K.H} (hp : p ∉ zset) : ∃ ω, draw (forget p) ω = p := by
  classical
  have h1 : ∀ w, ∃ ρ : Row d, Pres (forget p) w → ∀ s ∈ slots (forget p) w, mark p w s = (ρ.mark (slotPos (forget p) w s) : Mk) := fun w => by
    by_cases hw : Pres (forget p) w
    · obtain ⟨ρ, hρ⟩ := exists_row hp hw
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨(0, 1), fun h => absurd h hw⟩
  choose σ hσ using h1
  let ω : Idx K.Col d → Row d := fun i => match i with
    | none => σ RWord.nil
    | some i => σ i.1
  have h2 : ∀ w, Pres (forget p) w → rows (edgePos (forget p)) ω w = σ w := by
    intro w
    induction w using Wd.induct with
    | h0 => intro _; rw [rows_nil]
    | h1 w c hc ih =>
      intro hw
      have h3 := some_mem_of_last hw hc
      have h4 := some_mem_neighbor h3
      rw [Wd.neighbor_last hc] at h4
      rw [rows_of_last _ _ hc, ih (pres_parent hw)]
      refine (Row.fix_eq_iff _ _ _ _).2 ⟨OnePoint.coe_injective ?_, rfl⟩
      have h5 := p.2.edge w c h3
      rw [Wd.neighbor_last hc] at h5
      exact (hσ w hw _ h3).symm.trans (h5.symm.trans (hσ _ (pres_parent hw) _ h4))
  refine ⟨ω, ext_H rfl fun w s => ?_⟩
  by_cases hs : s ∈ slots (forget p) w
  · rw [mark_draw ω hs, h2 w (pres_of_mem hs)]
    exact (hσ w (pres_of_mem hs) s hs).symm
  · exact (dress_of_notMem hs).trans (p.2.off w s hs).symm

/-! ### Rerooting -/

/-- The marks drawn on the tree after the root was moved, and the marks drawn before and then moved, come from rows by the same rule. -/
theorem turn_draw {c : K.Col} {x : K.T} (h : x ∈ act c) (ω : Idx K.Col d → Row d) :
    (turnFun c (draw x ω)).1 = (K.spec.fullTurn c x, dress (K.spec.fullTurn c x) fun w => rows (edgePos x) ω (w.step c)) := by
  have h0 : forget (draw x ω) ∈ act c := h
  obtain ⟨h1, h2⟩ := turnFun_of_mem h0
  refine Prod.ext h1 (funext fun w => funext fun s => (h2 w s).trans ?_)
  change dress x (rows (edgePos x) ω) (w.step c) s = dress (K.spec.fullTurn c x) (fun w => rows (edgePos x) ω (w.step c)) w s
  by_cases hs : s ∈ slots x (w.step c)
  · rw [dress_of_mem hs, dress_of_mem (by rwa [slots_turn h]), slotPos, slotPos, slots_turn h]
  · rw [dress_of_notMem hs, dress_of_notMem (by rwa [slots_turn h])]

end Kind

end Paper11
