import Paper2.RootedCover

/-! Finite menus of stars. The move labels are the actual edge kinds.
The graph forgets the extra data and retains just the displayed color. -/

noncomputable section
open Classical
namespace Paper2.Rooted
variable {S K I : Type} {d : ℕ}

structure Menu (S K I : Type) (d : ℕ) where
  side : S → Bool
  entry : S → Fin d → K
  live : K → Prop
  color : K → I
  showColor : S → Fin d → I
  distinct : ∀ s, Function.Injective (showColor s)
  agrees : ∀ s j, live (entry s j) → color (entry s j) = showColor s j
  reciprocal : ∀ s j, live (entry s j) → ∃ t l, side t ≠ side s ∧ entry t l = entry s j

namespace Menu
variable (M : Menu S K I d)

def tags : Set K := {k | M.live k ∧ ∃ s j, M.entry s j = k}

instance [Finite S] : Finite M.tags := by
  apply Set.Finite.to_subtype
  apply (Set.finite_range (fun p : S × Fin d => M.entry p.1 p.2)).subset
  rintro k ⟨_,s,j,h⟩
  exact ⟨(s,j),h⟩

theorem mem (s : S) (j : Fin d) :
    M.entry s j ∈ M.tags ↔ M.live (M.entry s j) :=
  ⟨fun h => h.1,fun h => ⟨h,s,j,rfl⟩⟩

def tag (s : S) (j : Fin d) (h : M.live (M.entry s j)) : M.tags :=
  ⟨M.entry s j,(M.mem _ _).mpr h⟩

def rules : Rules M.tags S d where
  has s k := ∃ i, M.entry s i = k.val
  side := M.side
  allowed _ _ _ := True
  bound s := by
    let U := {j | M.live (M.entry s j)}
    have h : {k : M.tags | ∃ i, M.entry s i = k.val} ⊆
        Set.range (fun i : U => M.tag s i i.property) := by
      rintro k ⟨i,hi⟩
      exact ⟨⟨i,show M.live (M.entry s i) from hi.symm ▸ k.property.1⟩,Subtype.ext hi⟩
    have b := Set.ncard_le_ncard h
    rw [← Set.image_univ] at b
    refine b.trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
    rw [Set.ncard_univ]
    simpa using Nat.card_le_card_of_injective (Subtype.val : U → Fin d) Subtype.val_injective

theorem extend : M.rules.Extendible := by
  rintro s k ⟨j,hj⟩
  obtain ⟨t,l,ht,hl⟩ := M.reciprocal s j (hj.symm ▸ k.property.1)
  exact ⟨t,⟨j,hj⟩,⟨l,hl.trans hj⟩,ht,trivial,trivial⟩

def state (x : M.rules.Full) := M.rules.star x.val.1

def seen (s : S) (i : I) := ∃ k : M.tags, M.rules.has s k ∧ M.color k.val = i

theorem unique {s : S} {k l : M.tags} (hk : M.rules.has s k) (hl : M.rules.has s l)
    (he : M.color k.val = M.color l.val) : k = l := by
  obtain ⟨a,ha⟩ := hk
  obtain ⟨b,hb⟩ := hl
  have hx := M.agrees s a (ha.symm ▸ k.property.1)
  have hy := M.agrees s b (hb.symm ▸ l.property.1)
  rw [ha] at hx
  rw [hb] at hy
  obtain rfl := M.distinct s ((hx.symm.trans he).trans hy)
  exact Subtype.ext (ha.symm.trans hb)

def step (i : I) (x : M.rules.Full) :=
  if h : M.seen (M.state x) i then M.rules.move h.choose x else x

theorem step_eq (x : M.rules.Full) {i : I} (k : M.tags) (hk : M.rules.has (M.state x) k)
    (he : M.color k.val = i) : M.step i x = M.rules.move k x := by
  have h : M.seen (M.state x) i := ⟨k,hk,he⟩
  rw [step,dite_eq_left h,M.unique h.choose_spec.1 hk (h.choose_spec.2.trans he.symm)]

theorem step_invol (i : I) : Function.Involutive (M.step i) := by
  intro x
  by_cases h : M.seen (M.state x) i
  · obtain ⟨k,hk,he⟩ := h
    have hk' : M.rules.has (M.state (M.rules.move k x)) k :=
      (M.rules.neighbor k x.val.1 hk).1
    rw [M.step_eq _ k hk he,M.step_eq _ k hk' he,M.rules.move_invol]
  · simp only [step,dite_eq_right h]

variable [TopologicalSpace S] [DiscreteTopology S]

theorem lc_state : IsLocallyConstant M.state :=
  (IsLocallyConstant.of_discrete id).comp_continuous
    (M.rules.continuous_star.comp continuous_subtypeVal.fst)

theorem continuous_step (i : I) : Continuous (M.step i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : M.seen (M.state x) i
  · obtain ⟨k,hk,he⟩ := h
    apply (M.rules.continuous_move k).continuousAt.congr_of_eventuallyEq
    filter_upwards [M.lc_state.eventually_eq x] with y hy
    exact M.step_eq _ k (hy.symm ▸ hk) he
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [M.lc_state.eventually_eq x] with y hy
    have hn : ¬M.seen (M.state y) i := hy.symm ▸ h
    exact dite_eq_right hn

def graph : Graph M.rules.Full I where
  left := M.rules.graph.left
  left_clopen := M.rules.graph.left_clopen
  active i := {x | M.seen (M.state x) i}
  clopen i := (isClopen_discrete {s | M.seen s i}).preimage
    (M.rules.continuous_star.comp continuous_subtypeVal.fst)
  turn i := ⟨⟨M.step i,M.step i,M.step_invol i,M.step_invol i⟩,
    M.continuous_step i,M.continuous_step i⟩
  invol := M.step_invol
  stays i x h := by
    obtain ⟨k,hk,he⟩ := h
    change M.seen (M.state (M.step i x)) i
    rw [M.step_eq x k hk he]
    exact ⟨k,(M.rules.neighbor _ _ hk).1,he⟩
  changes i x h := by
    obtain ⟨k,hk,he⟩ := h
    change M.step i x ∈ M.rules.graph.left ↔ _
    rw [M.step_eq x k hk he]
    exact M.rules.graph.changes k x hk
  unique x i j hi hj he := by
    obtain ⟨k,hk,hki⟩ := hi
    obtain ⟨l,hl,hlj⟩ := hj
    change M.step i x = M.step j x at he
    rw [M.step_eq x k hk hki,M.step_eq x l hl hlj] at he
    obtain rfl := M.rules.graph.unique x k l hk hl he
    exact hki.symm.trans hlj

theorem acyclic : M.graph.graph.IsAcyclic := by
  suffices M.graph.graph = M.rules.graph.graph by rw [this]; exact M.rules.graph_acyclic
  apply SimpleGraph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨i,⟨k,hk,he⟩,rfl⟩
    exact ⟨k,hk,(M.step_eq x k hk he).symm⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,M.step_eq x k hk rfl⟩

section Values
variable {α : Type} [Zero α]

def value (f : K → α) (s : S) (i : I) :=
  if h : M.seen s i then f h.choose.val else 0

def load (f : K → α) (x : M.rules.Full) := M.value f (M.state x)

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem value_eq (f : K → α) {s : S} (k : M.tags) (hk : M.rules.has s k) :
    M.value f s (M.color k.val) = f k.val := by
  have h : M.seen s (M.color k.val) := ⟨k,hk,rfl⟩
  rw [value,dite_eq_left h,M.unique h.choose_spec.1 hk h.choose_spec.2]

theorem valid (f : K → α) : M.graph.Valid (M.load f) := by
  constructor
  · intro x i hi
    exact dite_eq_right (show ¬ M.seen (M.state x) i from hi)
  · rintro x i ⟨k,hk,rfl⟩
    change M.value f (M.state (M.step _ x)) _ = M.value f (M.state x) _
    rw [M.step_eq x k hk rfl,M.value_eq f k hk]
    exact M.value_eq f k (M.rules.neighbor k x.val.1 hk).1

theorem lc_load (f : K → α) : IsLocallyConstant (M.load f) :=
  M.lc_state.comp (M.value f)
end Values

variable [Fintype I]
theorem sum_entries {α : Type} [AddCommMonoid α] (x : M.rules.Full) (g : I → α)
    (off : ∀ i, x ∉ M.graph.active i → g i = 0) :
    ∑ i, g i = ∑ j, g (M.showColor (M.state x) j) := by
  symm
  apply Fintype.sum_of_injective _ (M.distinct _) _ _ _ (fun _ => rfl)
  intro i hi
  apply off
  rintro ⟨k,⟨j,hj⟩,rfl⟩
  apply hi
  refine ⟨j,?_⟩
  rw [← M.agrees _ _ (hj.symm ▸ k.property.1),hj]

theorem total {α : Type} [AddCommMonoid α] (f : K → α)
    (h : ∀ s j, M.live (M.entry s j)) (x : M.rules.Full) :
    ∑ i, M.load f x i = ∑ j, f (M.entry (M.state x) j) := by
  rw [M.sum_entries x _ ((M.valid f).off x)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← M.agrees _ _ (h _ j)]
    exact M.value_eq f (M.tag _ j (h _ j)) ⟨j,rfl⟩

theorem regular (h : ∀ s j, M.live (M.entry s j)) : M.graph.Regular d := by
  intro x
  rw [M.sum_entries x _ (M.graph.valid_unit.off x)]
  have hx (j : Fin d) : x ∈ M.graph.active (M.showColor (M.state x) j) :=
    ⟨M.tag _ j (h _ j),⟨j,rfl⟩,M.agrees _ _ (h _ j)⟩
  simp [Graph.unitLoad,hx]

end Menu
end Paper2.Rooted
