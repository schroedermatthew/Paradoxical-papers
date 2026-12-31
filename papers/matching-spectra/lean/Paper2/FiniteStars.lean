import Paper2.RootedViews

/-!
# Appendix A.3 for a finite system of legal stars

The color type consists of edge kinds, so it records the two endpoint
types as well as the original color. Each allowed star gets its own
integer bound. The construction allows different stars with the same
set of incident kinds, even with different bounds.
-/

noncomputable section
open Classical
namespace Paper2

/-- A color can be used by any pair of opposite stars containing it. -/
structure FiniteStars (S C : Type) (d : ℕ) where
  side : S → Bool
  edges : S → Finset C
  inhabited : ∀ s, (edges s).Nonempty
  degree : ∀ s, (edges s).card ≤ d
  reciprocal : ∀ s i, i ∈ edges s → ∃ t, side t ≠ side s ∧ i ∈ edges t

end Paper2

namespace Paper2.FiniteStars

open Rooted EdgeGame Marks

variable {S C : Type} {d k : ℕ} (M : FiniteStars S C d)

def rules : Rules C S d where
  has s i := i ∈ M.edges s
  side := M.side
  allowed _ _ _ := True
  bound s := by
    change (↑(M.edges s) : Set C).ncard ≤ d
    rw [Set.ncard_coe_finset]
    exact M.degree s

def used : Set C := {i | ∃ s, i ∈ M.edges s}

theorem available (i : M.used) (b : Bool) :
    ∃ s, M.side s = b ∧ i.val ∈ M.edges s := by
  obtain ⟨s, hs⟩ := i.property
  by_cases h : M.side s = b
  · exact ⟨s, h, hs⟩
  obtain ⟨t, ht, hi⟩ := M.reciprocal s i hs
  exact ⟨t, by cases b <;> cases a : M.side s <;> simp_all, hi⟩

theorem extend : M.rules.Extendible := by
  intro s i h
  obtain ⟨t, ht, hi⟩ := M.reciprocal s i h
  exact ⟨t, h, hi, ht, trivial, trivial⟩

def kinds : M.rules.Kinds M.used where
  tag := Subtype.val
  src i := {s | M.side s = false ∧ i.val ∈ M.edges s}
  tgt i := {s | M.side s = true ∧ i.val ∈ M.edges s}
  src_exists i := M.available i false
  tgt_exists i := M.available i true
  compatible i s t hs ht := ⟨hs.2, ht.2, by
    change M.side t ≠ M.side s
    rw [ht.1, hs.1]
    decide, trivial, trivial⟩
  side _ _ h := h.1

def code (s : S) (i : M.edges s) : M.used := ⟨i.val, s, i.property⟩

def star (s : S) (r : Bool) (h : M.side s = r) : M.kinds.Star r (M.code s) where
  s := s
  incident i := by cases r <;> exact ⟨h, i.property⟩
  distinct := Subtype.val_injective
  covers i hi := ⟨⟨i,hi⟩,rfl⟩

variable [Finite S] [Finite C] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

def root (x : M.rules.Full) : S := M.rules.star x.val.1

/-- The required inequality for one row. False names the lower-bound side. -/
def obeys (s : S) (b : S → ℤ) (v : C → ℕ) : Prop :=
  (M.side s = false → b s ≤ ∑ i : M.edges s, (v i : ℤ)) ∧
  (M.side s = true → (∑ i : M.edges s, (v i : ℤ)) ≤ b s)

section Games
variable [MeasurableSpace C] [MeasurableSingletonClass C] [Nonempty C]

abbrev model := M.rules.model (M.kinds.pad M.extend)

variable (L : M.model.Choices) (w : M.rules.Full → C → ℕ) (b : S → ℤ)

theorem color (s : S) (i : M.edges s) : M.model.color i.val = i.val :=
  M.kinds.pad_tag M.extend (M.code s i)

theorem at_center (x : M.rules.Rigid) :
    M.root (M.model.embed (L.mark x)) = M.rules.star x.val :=
  congrArg (fun y : M.rules.Rigid => M.rules.star y.val) (L.base x)

theorem lower (k : ℕ) (hb : ∀ x, M.obeys (M.root x) b (w x)) (s : S)
    (hs : M.side s = false) :
    ∃ c, lowerStar (L.score w k) k (fun i : M.edges s => i.val) c (b s) := by
  let A := M.star s false hs
  obtain ⟨j, hj⟩ := M.inhabited s
  let j₀ : M.edges s := ⟨j, hj⟩
  refine ⟨A.view M.extend, fun u => ?_⟩
  dsimp only
  let t := A.tree M.extend j₀ u
  have hroot : M.rules.star t = s := A.root_star _ _ _
  have he (i : M.edges s) :
      (M.kinds.pad M.extend).play i.val (center (A.view M.extend) u i, branch u i) = .inl t :=
    (M.kinds.pad_play M.extend (M.code s i) _).trans
      (congrArg Sum.inl (A.common M.extend u i j₀))
  by_cases h : t ∈ M.rules.bad
  · left
    let x : M.rules.Repeated := ⟨t,h⟩
    have hx : M.rules.has (M.rules.star t) (L.a x) := L.legal x
    rw [hroot] at hx
    let i : M.edges s := ⟨L.a x,hx⟩
    have hr : M.model.read i.val (center (A.view M.extend) u i, branch u i) = .inr (.inl x) :=
      (M.rules.readRoot_repeated _ x).mpr (he i)
    have hi : M.model.tag i.val = L.a x := M.kinds.pad_tag M.extend (M.code s i)
    refine ⟨i, ?_⟩
    rw [TreeModel.Choices.score, hr, TreeModel.Choices.payoff, hi]
    change (k : ℤ) < if L.a x = L.a x then (k : ℤ) + 1 else _
    rw [ite_eq_left rfl]
    omega
  · right
    let x : M.rules.Rigid := ⟨t,h⟩
    have ht := hb (M.model.embed (L.mark x))
    rw [M.at_center L, show M.rules.star x.val = s from hroot] at ht
    refine (ht.1 hs).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hr : M.model.read i.val (center (A.view M.extend) u i, branch u i) = .inl x :=
      (M.rules.readRoot_rigid _ x).mpr (he i)
    rw [TreeModel.Choices.score, hr, TreeModel.Choices.payoff, M.color s i]
    rfl

theorem upper (k : ℕ) (hw : M.rules.graph.Valid w) (hb : ∀ x, M.obeys (M.root x) b (w x))
    (s : S) (hs : M.side s = true) :
    ∃ c, upperStar (L.score w k) (fun i : M.edges s => i.val) c (b s) := by
  let A := M.star s true hs
  obtain ⟨j, hj⟩ := M.inhabited s
  let j₀ : M.edges s := ⟨j, hj⟩
  refine ⟨A.view M.extend, fun u => ?_⟩
  dsimp only
  let t := A.tree M.extend j₀ u
  have hroot : M.rules.star t = s := A.root_star _ _ _
  let p (i : M.edges s) := (branch u i, center (A.view M.extend) u i)
  let a (i : M.edges s) := (M.kinds.rounds M.extend).tree (M.code s i) (p i)
  have he (i : M.edges s) : M.rules.turn i.val (a i) = t := A.common M.extend u i j₀
  have hi (i : M.edges s) : t ∈ M.rules.bad ↔ a i ∈ M.rules.bad :=
    he i ▸ M.rules.bad_invariant i.val (a i)
  by_cases h : t ∈ M.rules.bad
  · left
    let z : M.rules.Repeated := ⟨t,h⟩
    have hz : M.rules.has (M.rules.star t) (L.a z) := L.legal z
    rw [hroot] at hz
    let i : M.edges s := ⟨L.a z,hz⟩
    let x : M.rules.Repeated := ⟨a i,(hi i).mp h⟩
    have hr : M.model.read i.val (p i) = .inr (.inl x) :=
      (M.rules.readRoot_repeated _ x).mpr (M.kinds.pad_play M.extend (M.code s i) (p i))
    have ht : M.model.tag i.val = L.a z := M.kinds.pad_tag M.extend (M.code s i)
    have hm : M.model.s.total (M.model.tag i.val) x = z := by
      rw [ht]
      exact Subtype.ext ((M.rules.repeated_total _ x).trans (he i))
    have hn : L.a x ≠ M.model.tag i.val := by
      intro eq
      have hf := L.forward x
      change L.a (M.model.s.total (L.a x) x) ≠ L.a x at hf
      rw [eq,hm,ht] at hf
      exact hf rfl
    refine ⟨i, ?_⟩
    change L.score w k i.val (p i).1 (p i).2 < 0
    rw [TreeModel.Choices.score, Prod.mk.eta, hr, TreeModel.Choices.payoff]
    change (if L.a x = M.model.tag i.val then (k : ℤ) + 1
      else if L.a (M.model.s.total (M.model.tag i.val) x) = M.model.tag i.val then -1 else 0) < 0
    rw [ite_eq_right hn, hm, ht, ite_eq_left rfl]
    decide
  · right
    let z : M.rules.Rigid := ⟨t,h⟩
    have ht := hb (M.model.embed (L.mark z))
    rw [M.at_center L, show M.rules.star z.val = s from hroot] at ht
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (ht.2 hs)
    let x : M.rules.Rigid := ⟨a i,fun hx => h ((hi i).mpr hx)⟩
    have hr : M.model.read i.val (p i) = .inl x :=
      (M.rules.readRoot_rigid _ x).mpr (M.kinds.pad_play M.extend (M.code s i) (p i))
    have hm : M.model.r.total (M.model.tag i.val) x = z := by
      rw [show M.model.tag i.val = i.val from M.kinds.pad_tag M.extend (M.code s i)]
      exact Subtype.ext ((M.rules.rigid_total _ x).trans (he i))
    obtain ⟨hg, hu⟩ := M.model.rigidEdge _ _ _ hr
    obtain ⟨_, ha, hy⟩ := hu _ (L.base x)
    have eq : M.model.embed (L.mark z) =
        M.rules.graph.turn (M.model.color i.val) (M.model.embed (L.mark x)) := by
      rw [← hm, L.commute _ _ hg, hy]
    change L.score w k i.val (p i).1 (p i).2 ≤ _
    rw [TreeModel.Choices.score, Prod.mk.eta, hr, TreeModel.Choices.payoff, eq]
    change (w (M.model.embed (L.mark x)) (M.model.color i.val) : ℤ) ≤ _
    have sym := hw.symm _ _ ha
    rw [M.color s i] at sym ⊢
    rw [sym]

end Games

/-- **Lemma A.3.** In a finite reciprocal system of nonempty stars of
degree at most d, every bounded Borel edge load satisfying the given
integer bounds yields a simultaneous table on the edge kinds. This
includes stars of unequal sizes on either side. -/
theorem integer_edge_games (b : S → ℤ) (w : M.rules.Full → C → ℕ)
    (hw : M.rules.graph.Valid w) (hm : Measurable w) (hk : ∀ x i, w x i ≤ k)
    (hb : ∀ x, M.obeys (M.root x) b (w x)) :
    ∃ v : C → ℕ, (∀ i, v i ≤ k) ∧ ∀ s, M.obeys s b v := by
  cases isEmpty_or_nonempty S with
  | inl h => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun s => isEmptyElim s⟩
  | inr h =>
    obtain ⟨j, _⟩ := M.inhabited h.some
    let : Nonempty C := ⟨j⟩
    let : MeasurableSpace C := ⊤
    let : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
    obtain ⟨L⟩ := M.model.choices
    have hc := L.control_of_bound (w := w) (k := k) fun _ _ _ _ _ _ => hk _ _
    obtain ⟨v, hv⟩ := values _ _ (hc.borel_conditions borelDeterminacy (L.measurable_score hm))
    refine ⟨v, fun i => (hv i).1, fun s => ?_⟩
    obtain ⟨lo, hi⟩ := bounds_of_values (J := ↥(M.edges s)) _ _ hv
    constructor
    · intro hs
      obtain ⟨c, h⟩ := M.lower L w b k hb s hs
      exact lo _ c _ h
    · intro hs
      obtain ⟨c, h⟩ := M.upper L w b k hw hb s hs
      exact hi _ c _ h

end Paper2.FiniteStars
