import Mathlib.MeasureTheory.Measure.Real
import Paper2.RootedRows
import Paper2.RootedPerfect
import Paper2.FreeProbability
import Paper2.Invariant

/-! Section 9. A fixed row, repeated on opposite sides, supports an
equivariant image of the free probability action. Pushing forward gives
invariant mass on the same compact graph used for the games. -/

noncomputable section
open Classical
namespace Paper2.Rooted
open Marks MeasureTheory
variable {S K I : Type} {d : ℕ} {M : Menu S K I d}

/-- Two opposite stars having the same list of distinct active tags. -/
structure Pair (M : Menu S K I d) where
  star : Bool → S
  side : ∀ b, M.side (star b) = b
  name : Fin d → M.tags
  inj : Function.Injective name
  has : ∀ b k, M.rules.has (star b) k ↔ k ∈ Set.range name

namespace Pair
variable (B : Pair M) (F : FreeProbability d)

/-- Activate just the d generators of the chosen row. -/
def act (k : M.tags) : F.X → F.X :=
  if h : k ∈ Set.range B.name then F.ρ h.choose else id

theorem act_name (j : Fin d) : B.act F (B.name j) = F.ρ j := by
  have h : B.name j ∈ Set.range B.name := ⟨j,rfl⟩
  rw [act,dite_eq_left h,B.inj h.choose_spec]

theorem invol (k : M.tags) : Function.Involutive (B.act F k) := by
  rw [act]
  split
  · exact F.invol _
  · exact fun _ => rfl

theorem preserving (k : M.tags) : MeasurePreserving (B.act F k) F.μ F.μ := by
  rw [act]
  split
  · exact F.inv _
  · exact .id _

theorem measurable (k : M.tags) : Measurable (B.act F k) :=
  (B.preserving F k).measurable

theorem off (k : M.tags) (x : F.X) (h : ¬ M.rules.has (B.star (F.side x)) k) :
    B.act F k x = x := by
  rw [act,dite_eq_right (mt (B.has _ k).mpr h)]
  rfl

theorem on (k : M.tags) (x : F.X) (h : M.rules.has (B.star (F.side x)) k) :
    M.rules.has (B.star (F.side (B.act F k x))) k ∧
      M.rules.side (B.star (F.side (B.act F k x))) ≠ M.rules.side (B.star (F.side x)) ∧
      M.rules.allowed (B.star (F.side x)) k (B.star (F.side (B.act F k x))) := by
  refine ⟨(B.has _ _).mpr ((B.has _ _).mp h),?_,trivial⟩
  obtain ⟨j,rfl⟩ := (B.has _ _).mp h
  change M.side _ ≠ M.side _
  rw [B.act_name,B.side,B.side]
  exact F.swap _ _

def tree (x : F.X) : M.rules.Tree :=
  M.rules.fromAction (B.act F) (B.star ∘ F.side) (fun _ => false)
    (B.invol F) (B.off F) (B.on F) x

theorem tree_step (k : M.tags) (x : F.X) :
    B.tree F (B.act F k x) = M.rules.turn k (B.tree F x) := by
  apply Subtype.ext
  funext w
  change (B.star (F.side (walk (B.act F) w (B.act F k x))),false) =
    (B.star (F.side (walk (B.act F) (w ++ [k]) x)),false)
  rw [walk_append]
  rfl

theorem degree (x : F.X) : (near (B.act F) 1 x).Finite ∧ (near (B.act F) 1 x).ncard ≤ d := by
  let f := fun j => F.ρ j x
  have h : near (B.act F) 1 x ⊆ Set.range f := by
    rintro _ ⟨hne,w,hw,rfl⟩
    cases w with
    | nil => exact (hne rfl).elim
    | cons k w =>
      have he : w = [] := by simpa using hw
      subst w
      by_cases hk : M.rules.has (B.star (F.side x)) k
      · obtain ⟨j,rfl⟩ := (B.has _ _).mp hk
        exact ⟨j,congrFun (B.act_name F j).symm x⟩
      · exact (hne (B.off F k x hk)).elim
  refine ⟨(Set.finite_range _).subset h,(Set.ncard_le_ncard h).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ,Nat.card_fin]

theorem lift_word (x : F.X) (w : List M.tags) (h : Live M.rules.turn (B.tree F x) w) :
    ∃ u : List (Fin d), u.map B.name = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons k w ih =>
    obtain ⟨u,rfl⟩ := ih h.1
    have hk := (M.rules.turn_ne_iff _ _).mp h.2
    rw [← map_walk (B.tree_step F)] at hk
    obtain ⟨j,rfl⟩ := (B.has _ _).mp hk
    exact ⟨j::u,rfl⟩

theorem act_walk (x : F.X) (w : List (Fin d)) :
    walk (B.act F) (w.map B.name) x = walk (fun i => F.ρ i) w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change B.act F (B.name i) (walk (B.act F) (w.map B.name) x) = _
    rw [B.act_name,ih]
    rfl

theorem free (x : F.X) (w : List M.tags) (hn : w ≠ []) (hc : w.IsChain (· ≠ ·))
    (h : Live M.rules.turn (B.tree F x) w) : walk (B.act F) w x ≠ x := by
  obtain ⟨u,rfl⟩ := B.lift_word F x w h
  rw [B.act_walk]
  exact F.free u (by simpa using hn)
    ((List.isChain_map _).mp hc |>.imp (fun _ _ hi e => hi (congrArg B.name e))) x

def mark (z : Marked (B.act F) d) : M.rules.Full :=
  ⟨(B.tree F z.val.1,z.val.2),by
    refine ⟨?_,?_,?_⟩
    · intro w k u h
      rw [← map_walk (B.tree_step F)] at h
      apply z.property.1
      rw [walk_append,walk_append]
      exact congrArg (walk (B.act F) u) (B.off F k _ h)
    · intro w k u
      apply z.property.1
      rw [walk_append,walk_append]
      exact congrArg (walk (B.act F) u) (B.invol F k _)
    · intro w v j hn hj hc hl
      rw [← map_walk (B.tree_step F)] at hl
      apply Ne.symm
      apply z.property.2
      refine ⟨?_,v,hj,(walk_append _ v w _).symm⟩
      rw [walk_append]
      exact B.free F _ _ hn hc hl⟩

theorem reroot_mark (k : M.tags) (z : Marked (B.act F) d) :
    B.mark F (reroot k z) = M.rules.move k (B.mark F z) :=
  Subtype.ext (Prod.ext (B.tree_step F k _) rfl)

variable [MeasurableSpace S]

theorem measurable_tree : Measurable (B.tree F) := by
  have hs : Measurable (B.star ∘ F.side) :=
    (measurable_of_countable B.star).comp F.continuous_side.measurable
  exact (Measurable.of_eval fun w =>
    (hs.comp (measurable_walk (B.measurable F) w)).prodMk (measurable_const (a := false))).subtype_mk

theorem measurable_mark : Measurable (B.mark F) := by
  have hv : Measurable (fun z : Marked (B.act F) d => z.val) := measurable_subtypeVal
  exact (((B.measurable_tree F).comp hv.fst).prodMk hv.snd).subtype_mk

variable [Finite S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

include B F in
theorem push : HasInvariantProb M.graph.pairs := by
  obtain ⟨f,hf,_,hr⟩ := exists_marking (B.measurable F) (B.invol F) (B.degree F)
  let q := B.mark F ∘ f
  have hq : Measurable q := (B.measurable_mark F).comp hf
  have hp (x : F.X) (k : M.tags) : M.rules.has (M.state (q x)) k ↔ k ∈ Set.range B.name :=
    B.has (F.side (f x).val.1) k
  have inv (i : I) : ∃ τ, MeasurePreserving τ F.μ F.μ ∧
      ∀ x : F.X, q (τ x) = M.graph.turn i (q x) := by
    by_cases h : ∃ k : M.tags, k ∈ Set.range B.name ∧ M.color k.val = i
    · obtain ⟨k,hk,he⟩ := h
      refine ⟨B.act F k,B.preserving F k,fun x => ?_⟩
      change B.mark F (f (B.act F k x)) = M.step i (q x)
      rw [hr,B.reroot_mark,M.step_eq (q x) k ((hp x k).mpr hk) he]
      rfl
    · refine ⟨id,.id _,fun x => ?_⟩
      have hn : ¬ M.seen (M.state (q x)) i := by
        rintro ⟨k,hk,he⟩
        exact h ⟨k,(hp x k).mp hk,he⟩
      change q x = M.step i (q x)
      rw [Menu.step,dite_eq_right hn]
  refine ⟨fun E => F.μ.real (q ⁻¹' E),⟨fun _ _ => measureReal_nonneg,?_,?_⟩,?_⟩
  · simp [Measure.real]
  · intro E _ H hH hd
    rw [Set.preimage_union]
    exact measureReal_union (hd.preimage _) (hq hH.2.measurableSet)
  · rintro ⟨E,H⟩ ⟨i,hE,_,hH⟩
    change H = M.graph.turn i '' E at hH
    obtain ⟨τ,hτ,hx⟩ := inv i
    have e : q ⁻¹' H = τ ⁻¹' (q ⁻¹' E) := by
      ext x
      simp only [Set.mem_preimage,hH,hx,Set.mem_image]
      constructor
      · rintro ⟨y,hy,he⟩
        rw [← he,M.graph.invol]
        exact hy
      · exact fun h => ⟨_,h,M.graph.invol i _⟩
    change F.μ.real (q ⁻¹' E) = F.μ.real (q ⁻¹' H)
    rw [e,Measure.real,Measure.real,hτ.measure_preimage (hq hE.2.measurableSet).nullMeasurableSet]

end Pair
namespace Rows
variable {β : Type} {w : β → ℕ}

def pair (R : Row d w) : Pair (diagonal d w) where
  star b := (b,R)
  side _ := rfl
  name i := (diagonal d w).tag (false,R) i trivial
  inj := by
    intro i j h
    exact R.distinct (congrArg (fun k : (diagonal d w).tags => k.val.1) h)
  has b k := by
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,Subtype.ext h⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩

theorem invariant [Finite β] (R : Row d w) : HasInvariantProb (diagonal d w).graph.pairs := by
  obtain ⟨F⟩ := FreeProbability.exists_free d
  exact (pair R).push F

/-- §9. The same list occurs at a lower-bound and an upper-bound star.
Applying Lemma A.3 once gives equality on all lists. -/
theorem diagonal_lists [Finite β] (w : β → ℕ) (hd : 0 < d) :
    (diagonal d w).graph.DiagonalLists w := by
  intro k a ha hma
  obtain ⟨v,_,_,hs⟩ := (diagonal d w).integer_values (k := k) (fun _ => ⟨⟨0,hd⟩,trivial⟩)
    ⟨ha.toValid,fun x _ => (ha.total x).ge,fun x _ => (ha.total x).le⟩ hma
  exact ⟨v,fun C F hC hF => le_antisymm ((hs (true,⟨C,F,hC,hF⟩)).2 rfl)
    ((hs (false,⟨C,F,hC,hF⟩)).1 rfl)⟩

end Rows

def Menu.forest [Finite S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S]
    [BorelSpace S] (N : Menu S K (Fin (d+1)) d) (hd : 0 < d) (s : S)
    (h : ∀ t j, N.live (N.entry t j)) : Forest d (d+1) := by
  let x := (N.rules.exists_full N.extend s (fun _ => false)).choose
  have : Nonempty N.rules.Full := ⟨x⟩
  have : NeZero d := ⟨hd.ne'⟩
  exact { V := N.rules.Full
          G := N.graph
          regular := N.regular h
          acyclic := N.acyclic }

/-- The diagonal summand of Corollary 5. -/
theorem canBuildDiagonal (hd : 0 < d) : CanBuildDiagonal d := by
  intro t w _ _
  let M := Rows.diagonal d w
  let R := Row.initial d w ⟨0,hd⟩
  let F := M.forest hd (false,R) (fun _ _ => trivial)
  exact ⟨F,Rows.invariant R,M.load Prod.snd,M.valid Prod.snd,M.lc_load Prod.snd,
    Rows.diagonal_total,Rows.diagonal_lists w hd⟩

end Paper2.Rooted
