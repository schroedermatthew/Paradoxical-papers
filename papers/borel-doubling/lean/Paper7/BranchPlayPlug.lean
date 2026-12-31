import Paper7.BranchPlayBase

/-! # Paper 7, §13.2. Attaching one complete star

For each edge other than the arriving edge use a causal response. The
score on the arriving edge pays for the other edges. Equality forces all
of them to vanish, passing the desired conditions to every child.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set
namespace Paper7.TreeGame.Garden

open Paper2.EdgeGame
namespace Branch

variable {n : ℕ} [NeZero n] {p : EdgeField n} {c : Palette n} {r : Bool}
  {H : X n → Prop} {f : Stream → Stream}

/-- The player at the new vertex supplies the first stream at this end. -/
def Reply (p : EdgeField n) (c : Palette n) (r : Bool) (H : X n → Prop)
    (f : Stream → Stream) : Prop :=
  Causal f ∧ ∀ a, let z := atEnd c r (f a) a
    0 ≤ value p c r z ∧ (value p c r z = 0 → H z)

/-- The score as seen from the old vertex, on the other end of the edge. -/
def Facing (p : EdgeField n) (c : Palette n) (r : Bool) (H : X n → Prop)
    (f : Stream → Stream) : Prop :=
  Causal f ∧ ∀ a, let x := atEnd c r a (f a)
    value p c r x ≤ 0 ∧ (value p c r x = 0 → H (turn c x))

theorem Reply.reverse (h : Reply p c (!r) H f) : Facing p c r H f := by
  refine ⟨h.1,fun a => ?_⟩
  have v := h.2 a
  dsimp only at v
  rw [atEnd_flip,value_flip,neg_nonneg,neg_eq_zero] at v
  exact v

theorem Facing.weaken {J : X n → Prop} (h : Facing p c r H f)
    (e : ∀ z, H z → J z) : Facing p c r J f :=
  ⟨h.1,fun a => ⟨(h.2 a).1,fun he => e _ ((h.2 a).2 he)⟩⟩

theorem attach (hd : ∀ x, 0 ≤ div p x) (s : Star n) (hc : s.has c)
    (goal : Palette n → X n → Prop)
    (sol : ∀ i, i ≠ c → s.has i → ∃ f, Facing p i (s.role i) (goal i) f) :
    ∃ f, Reply p c (s.role c)
      (fun x => star x = s ∧ ∀ i, i ≠ c → s.has i → goal i (turn i x)) f := by
  have all (i) : ∃ f, Causal f ∧ (i ≠ c → s.has i → Facing p i (s.role i) (goal i) f) := by
    by_cases h : i ≠ c ∧ s.has i
    · obtain ⟨v,hv⟩ := sol i h.1 h.2
      exact ⟨v,hv.1,fun _ _ => hv⟩
    exact ⟨id,fun _ _ _ e => e _ le_rfl,fun hi ha => (h ⟨hi,ha⟩).elim⟩
  choose g hg side using all
  obtain ⟨f,hf,out⟩ := plug s.view c g hg
  refine ⟨f,hf,fun a => ?_⟩
  obtain ⟨u,hc',he,hs⟩ := out a
  obtain ⟨x,hx,meet⟩ := s.match_all u
  have root := meet c hc
  rw [hc',← he] at root
  dsimp only
  rw [root]
  have rest (i) (hi : i ≠ c) (ha : s.has i) :
      value p i (s.role i) x ≤ 0 ∧ (value p i (s.role i) x = 0 → goal i (turn i x)) := by
    have h := (side i hi ha).2 (center s.view u i)
    dsimp only at h
    rwa [← hs i hi,meet i ha] at h
  have hm : c ∈ s.activeSet := Finset.mem_union.mpr hc
  have sum := hd x
  rw [← sum_value,hx,← Finset.add_sum_erase _ _ hm] at sum
  have nonpos (i) (hi : i ∈ s.activeSet.erase c) : value p i (s.role i) x ≤ 0 := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact (rest i hne (Finset.mem_union.mp hmem)).1
  have sub := Finset.sum_nonpos nonpos
  refine ⟨by omega,fun eq => ⟨hx,fun i hi ha => (rest i hi ha).2 ?_⟩⟩
  exact scores_zero (f := fun j => value p j (s.role j) x) nonpos (by omega) i
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_union.mpr ha⟩)

end Branch
end Paper7.TreeGame.Garden
