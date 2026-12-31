import Paper2.RootedMarks

/-! The concrete rooted spaces supply both move systems of TreeModel.
The game decoder only has to produce a legal rooted tree from the moves,
specify its distinguished edge, and respect the reserved bit codes. -/

namespace Paper2.Rooted
open Marks EdgeGame

variable {C S K : Type} {d : ℕ}

namespace Rules
variable (D : Rules C S d)

/-- A half is specified by the color excluded at its root. -/
def DepthBits (x : D.Tree) (c : C) (b : ℕ → Bool) : Prop :=
  ∀ w, (w ++ [c]).IsChain (· ≠ ·) → Live D.turn x w →
    D.bit (walk D.turn w x) = b w.length

variable [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

theorem half_word {x y : D.Repeated} {c i : C} {n : ℕ}
    (p : HalfLevel D.repeatedMoves x c n y i) :
    ∃ w, w.length = n ∧ (w ++ [c]).IsChain (· ≠ ·) ∧
      (w ++ [c]).head? = some i ∧ Live D.turn x.val w ∧ walk D.turn w x.val = y.val := by
  induction p with
  | root => exact ⟨[],rfl,by simp,rfl,trivial,rfl⟩
  | @next n y i j p hne hj ih =>
    obtain ⟨w,hw,hc,hh,hl,he⟩ := ih
    refine ⟨j::w,by simp [hw],?_,rfl,⟨hl,?_⟩,?_⟩
    · rw [List.cons_append,List.isChain_cons,hh]
      exact ⟨by simpa using hne,hc⟩
    · rw [he,D.turn_ne_iff]
      exact hj
    · change D.turn j (walk D.turn w x.val) = _
      rw [he,D.repeated_total]

theorem levelLabel {x : D.Repeated} {c : C} {b : ℕ → Bool}
    (h : D.DepthBits x.val c b) :
    LevelLabel D.repeatedMoves (fun t => D.bit t.val) x c b := by
  intro n y i p
  obtain ⟨w,rfl,hc,_,hl,he⟩ := D.half_word p
  exact (congrArg D.bit he).symm.trans (h w hc hl)

/-- The optional last summand records unused kinds. -/
noncomputable def readRoot : D.Tree ⊕ Unit → D.Rigid ⊕ (D.Repeated ⊕ Unit) :=
  Sum.elim ((Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) ∘ D.classify) (Sum.inr ∘ Sum.inr)

theorem measurable_readRoot : Measurable D.readRoot :=
  ((Measurable.sumElim measurable_inl (measurable_inr.comp measurable_inl)).comp
    D.measurable_classify).sumElim (measurable_inr.comp measurable_inr)

omit [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S] in
theorem readRoot_rigid (u) (x : D.Rigid) :
    D.readRoot u = .inl x ↔ u = .inl x.val := by
  cases u with
  | inr a => simp [readRoot]
  | inl t =>
    by_cases h : t ∈ D.bad
    · have eq := D.classify_right ⟨t,h⟩
      change D.classify t = _ at eq
      have ne : t ≠ x.val := fun e => x.property (e ▸ h)
      simp [readRoot,eq,ne]
    · have eq := D.classify_left ⟨t,h⟩
      change D.classify t = _ at eq
      simp [readRoot,eq,Subtype.ext_iff]

omit [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S] in
theorem readRoot_repeated (u) (x : D.Repeated) :
    D.readRoot u = .inr (.inl x) ↔ u = .inl x.val := by
  cases u with
  | inr a => simp [readRoot]
  | inl t =>
    by_cases h : t ∈ D.bad
    · have eq := D.classify_right ⟨t,h⟩
      change D.classify t = _ at eq
      simp [readRoot,eq,Subtype.ext_iff]
    · have eq := D.classify_left ⟨t,h⟩
      change D.classify t = _ at eq
      have ne : t ≠ x.val := fun e => h (e.symm ▸ x.property)
      simp [readRoot,eq,ne]

/-- The decoder need not test rigidity, construct marks, or make any
choices on cycles. All such operations have been separated from it. -/
structure Decoder (K : Type) where
  tag : K → C
  play : K → Run → D.Tree ⊕ Unit
  borel : ∀ e, Measurable (play e)
  start : ∀ e p t, play e p = .inl t → t ∈ D.present (tag e) ∧ D.side (D.star t) = false
  left : ∀ e b v t, play e (levelBits b,v) = .inl t → D.DepthBits t (tag e) b
  right : ∀ e b v t, play e (v,levelBits b) = .inl t → D.DepthBits (D.turn (tag e) t) (tag e) b

theorem tree_separated : MeasurableSpace.CountablySeparated D.Tree :=
  MeasurableSpace.Subtype.countablySeparated (s := {t | D.Legal t})

theorem rigid_separated : MeasurableSpace.CountablySeparated D.Rigid :=
  MeasurableSpace.Subtype.countablySeparated (h := D.tree_separated)

theorem repeated_separated : MeasurableSpace.CountablySeparated D.Repeated :=
  MeasurableSpace.Subtype.countablySeparated (h := D.tree_separated)

variable [MeasurableSpace C] [MeasurableSingletonClass C] [Nonempty C]

noncomputable def model (E : D.Decoder K) : TreeModel D.graph D.graph.left K d where
  C := C
  R := D.Rigid
  T := D.Repeated
  sr := D.rigid_separated
  st := D.repeated_separated
  r := D.rigidMoves
  s := D.repeatedMoves
  returns := D.returns
  bit x := D.bit x.val
  tag := E.tag
  color := E.tag
  read e := D.readRoot ∘ E.play e
  measurable_read e := D.measurable_readRoot.comp (E.borel e)
  embed := D.embed
  measurable_embed := D.measurable_embed
  rigidEdge e u x hx := by
    obtain ⟨he,hs⟩ := E.start e u x.val ((D.readRoot_rigid _ x).mp hx)
    refine ⟨he,fun y hy => ?_⟩
    subst x
    exact ⟨hs,he,D.embed_reroot _ _⟩
  depths e b v x := by
    constructor
    · intro h
      exact D.levelLabel (E.left e b v x.val ((D.readRoot_repeated _ _).mp h))
    · intro h
      apply D.levelLabel
      rw [D.repeated_total]
      exact E.right e b v x.val ((D.readRoot_repeated _ _).mp h)

end Rules
end Paper2.Rooted
