import Paper2.RootedGame

/-! Unfolding arbitrary legal stars and marking an arbitrary bare tree,
including the case of a nontrivial symmetry. The auxiliary positions
are reduced words. Each has at most one neighbor of no greater length. -/

noncomputable section
namespace Paper2.Rooted
open Marks
variable {C S : Type} {d : ℕ}

abbrev Position (C : Type) := {w : List C // w.IsChain (· ≠ ·)}

namespace Position

def root : Position C := ⟨[],by simp⟩

open Classical in
def pushList (i : C) : List C → List C
  | [] => [i]
  | j::w => if i = j then w else i::j::w

theorem push_chain (i : C) (u : Position C) : (pushList i u.val).IsChain (· ≠ ·) := by
  obtain ⟨_|⟨j,w⟩,hc⟩ := u
  · simp [pushList]
  · by_cases h : i = j
    · simp [pushList,h]
      exact hc.tail
    · simpa [pushList,h] using hc

def push (i : C) (u : Position C) : Position C := ⟨pushList i u.val,push_chain i u⟩

theorem invol (i : C) : Function.Involutive (push i) := by
  rintro ⟨_|⟨j,w⟩,hc⟩
  · apply Subtype.ext
    simp [push,pushList]
  · apply Subtype.ext
    by_cases h : i = j
    · subst j
      cases w with
      | nil => simp [push,pushList]
      | cons k w => simp [push,pushList,(List.isChain_cons_cons.mp hc).1]
    · simp [push,pushList,h]

theorem downhill (u : Position C) (i : C) (h : (push i u).val.length ≤ u.val.length) :
    u.val.head? = some i := by
  obtain ⟨_|⟨j,w⟩,hc⟩ := u
  · simp [push,pushList] at h
  · by_cases he : i = j
    · simp [he]
    · simp [push,pushList,he] at h

/-- There is no cycle of reduced words even after some edges are disabled. -/
theorem no_fixed {σ : C → Position C → Position C} (hi : ∀ i, Function.Involutive (σ i))
    (hs : ∀ i u, σ i u ≠ u → σ i u = push i u) (x : Position C)
    {w : List C} (hw : w ≠ []) (hp : Path σ x w) : walk σ w x ≠ x := by
  intro he
  have hn : Collision σ x := ⟨w,[],hp,⟨trivial,by simp⟩,hw,he⟩
  obtain ⟨_,n,v,s,c,inj,⟨a,_⟩,_,diff,step⟩ := (hn.reduced hi).reaches_cycle hi
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (v i).val.length)
    ⟨a,Finset.mem_univ _⟩
  have nf (j) : s j ≠ j := fun e => diff j (congrArg c e)
  have edge (j k) (eq : σ (c j) (v i) = v k) (ne : k ≠ i) :
      (v i).val.head? = some (c j) := by
    apply downhill
    rw [← hs (c j) (v i) (by rw [eq]; exact inj.ne ne),eq]
    exact hmax _ (Finset.mem_univ _)
  have back : σ (c (s.symm i)) (v i) = v (s.symm i) := by
    have hb := step (s.symm i)
    rw [s.apply_symm_apply] at hb
    rw [← hb,hi]
  have hb := edge _ _ back (fun e => nf (s.symm i) ((s.apply_symm_apply i).trans e.symm))
  apply diff (s.symm i)
  rw [s.apply_symm_apply]
  exact Option.some.inj ((edge _ _ (step i) (nf i)).symm.trans hb)

end Position

namespace Rules
open Position
variable (D : Rules C S d)

theorem push_walk (i : C) (t : D.Tree) (w : Position C) :
    walk D.turn (push i w).val t = D.turn i (walk D.turn w.val t) := by
  obtain ⟨_|⟨j,w⟩,hc⟩ := w
  · rfl
  · by_cases he : i = j
    · subst j
      simp only [push,pushList,↓reduceIte]
      exact (D.invol i _).symm
    · simp only [push,pushList,ite_eq_right he]
      rfl

open Classical in
def liftMove (t : D.Tree) (i : C) (w : Position C) : Position C :=
  if walk D.turn w.val t ∈ D.present i then push i w else w

theorem lift_project (t : D.Tree) (i : C) (w : Position C) :
    walk D.turn (D.liftMove t i w).val t = D.turn i (walk D.turn w.val t) := by
  unfold liftMove
  split
  · exact D.push_walk _ _ _
  · exact (D.absent _ _ ‹_›).symm

theorem lift_invol (t : D.Tree) (i : C) : Function.Involutive (D.liftMove t i) := by
  intro w
  by_cases h : walk D.turn w.val t ∈ D.present i
  · have h' := (D.neighbor i _ h).1
    rw [← D.lift_project] at h'
    have eq : D.liftMove t i w = push i w := ite_eq_left h
    have eq' : D.liftMove t i (D.liftMove t i w) = push i (D.liftMove t i w) := ite_eq_left h'
    rw [eq',eq,Position.invol]
  · simp [liftMove,h]

theorem lift_walk (t : D.Tree) (u : List C) :
    walk D.turn (walk (D.liftMove t) u root).val t = walk D.turn u t :=
  map_walk (f := fun w : Position C => walk D.turn w.val t) (D.lift_project t) u root

theorem lift_live (t : D.Tree) (u : List C) (w : Position C) :
    Live D.turn (walk D.turn w.val t) u → Live (D.liftMove t) w u := by
  intro h
  induction u with
  | nil => trivial
  | cons i u ih =>
    refine ⟨ih h.1,fun he => h.2 ?_⟩
    have eq := congrArg (fun z : Position C => walk D.turn z.val t) he
    change walk D.turn (D.liftMove t _ _).val t = _ at eq
    rw [D.lift_project] at eq
    have hp := map_walk (f := fun z : Position C => walk D.turn z.val t)
      (D.lift_project t) u w
    rwa [← hp]

theorem lift_degree [Finite C] (t : D.Tree) (w : Position C) :
    (near (D.liftMove t) 1 w).Finite ∧ (near (D.liftMove t) 1 w).ncard ≤ d := by
  let U := {i | walk D.turn w.val t ∈ D.present i}
  have hf := Set.toFinite U
  have sub : near (D.liftMove t) 1 w ⊆ (fun i => D.liftMove t i w) '' U := by
    rintro _ ⟨hne,v,hv,rfl⟩
    cases v with
    | nil => exact (hne rfl).elim
    | cons i v =>
      have : v = [] := by simpa using hv
      subst v
      refine ⟨i,?_,rfl⟩
      by_contra h
      exact hne (show D.liftMove t i w = w from ite_eq_right h)
  have hi := hf.image (fun i => D.liftMove t i w)
  exact ⟨hi.subset sub, (Set.ncard_le_ncard sub hi).trans
    ((Set.ncard_image_le hf).trans (D.bound (D.star (walk D.turn w.val t))))⟩


/-- Every bare tree has a distance marking, including a bare tree with
repeated rooted types. Color its countable space of positions first. -/
theorem exists_marked [Finite C] (t : D.Tree) : ∃ z : D.Full, z.val.1 = t := by
  classical
  let : MeasurableSpace (Position C) := ⊤
  let : MeasurableSingletonClass (Position C) := ⟨fun _ => trivial⟩
  have hm (i) : Measurable (D.liftMove t i) := measurable_from_top
  obtain ⟨m,_,hf,_⟩ := exists_marking hm (D.lift_invol t) (D.lift_degree t)
  have hroot := hf root
  generalize m root = z at hroot
  obtain ⟨⟨x,L⟩,same,sep⟩ := z
  change x = root at hroot
  subst x
  have equal : ∀ w v, walk (D.liftMove t) w root = walk (D.liftMove t) v root → L w = L v := same
  have proper : ∀ w v j, walk (D.liftMove t) v root ∈ near (D.liftMove t) j
      (walk (D.liftMove t) w root) → L w j ≠ L v j := sep
  refine ⟨⟨(t,L),?_⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro w i u h
    apply equal
    rw [walk_append,walk_append]
    apply congrArg
    change D.liftMove t i (walk (D.liftMove t) w root) = _
    apply ite_eq_right
    rw [D.lift_walk]
    exact h
  · intro w i u
    apply equal
    rw [walk_append,walk_append]
    exact congrArg _ (D.lift_invol t i _)
  · intro w v j hn hj hc hl
    apply Ne.symm
    apply proper
    rw [walk_append]
    refine ⟨Position.no_fixed (D.lift_invol t) ?_ _ hn ⟨?_,hc⟩,v,hj,rfl⟩
    · intro i y hy
      by_cases ha : walk D.turn y.val t ∈ D.present i
      · exact ite_eq_left ha
      · exact (hy (ite_eq_right ha)).elim
    · apply D.lift_live
      rw [D.lift_walk]
      exact hl


/-- Compatible endpoints in both directions. -/
def Fits (s : S) (i : C) (t : S) : Prop :=
  D.has s i ∧ D.has t i ∧ D.side t ≠ D.side s ∧ D.allowed s i t ∧ D.allowed t i s

/-- The local extension condition needed to realize every star. -/
def Extendible : Prop := ∀ s i, D.has s i → ∃ t, D.Fits s i t

def ValidLabels (a : Position C → S) : Prop :=
  ∀ i w, D.has (a w) i → D.Fits (a w) i (a (push i w))

open Classical in
def advance (a : Position C → S) (i : C) (w : Position C) : Position C :=
  if D.has (a w) i then push i w else w

theorem advance_invol {a : Position C → S} (ha : D.ValidLabels a)
    (i : C) : Function.Involutive (D.advance a i) := by
  intro w
  by_cases h : D.has (a w) i
  · have e : D.advance a i w = push i w := ite_eq_left h
    have f : D.advance a i (push i w) = push i (push i w) :=
      ite_eq_left (ha i w h).2.1
    rw [e,f,Position.invol]
  · simp [advance,h]

/-- Assemble a rooted tree from stars and free bits assigned to reduced
positions. Data located beyond an absent edge are never queried. -/
def assemble {a : Position C → S} (ha : D.ValidLabels a) (bits : Position C → Bool) :
    D.Tree :=
  D.fromAction (D.advance a) a bits (D.advance_invol ha)
    (fun _ _ h => ite_eq_right h)
    (fun i w h => by
      rw [show D.advance a i w = push i w from ite_eq_left h]
      exact ⟨(ha i w h).2.1,(ha i w h).2.2.1,(ha i w h).2.2.2.1⟩) root

theorem exists_labels (he : D.Extendible) (s : S) :
    ∃ a, D.ValidLabels a ∧ a root = s := by
  classical
  have next (i : C) (q : S) : ∃ t, D.Fits q i t ∨ (¬ D.has q i ∧ t = q) := by
    by_cases h : D.has q i
    · obtain ⟨t,ht⟩ := he q i h
      exact ⟨t,Or.inl ht⟩
    · exact ⟨q,Or.inr ⟨h,rfl⟩⟩
  choose N hN using next
  let a (w : Position C) := walk N w.val s
  refine ⟨a,?_,rfl⟩
  intro i w h
  change D.has (walk N w.val s) i at h
  obtain ⟨_|⟨j,v⟩,hc⟩ := w
  · exact (hN i s).resolve_right (fun hb => hb.1 h)
  · by_cases hij : i = j
    · subst j
      change D.has (N i (walk N v s)) i at h
      have e : (push i ⟨i::v,hc⟩).val = v := by simp [push,pushList]
      unfold a
      rw [e]
      rcases hN i (walk N v s) with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨hn,eq⟩
      · exact ⟨h₂,h₁,h₃.symm,h₅,h₄⟩
      · rw [eq] at h
        exact (hn h).elim
    · have e : (push i ⟨j::v,hc⟩).val = i::j::v := by simp [push,pushList,hij]
      unfold a
      rw [e]
      exact (hN i (walk N (j::v) s)).resolve_right (fun hb => hb.1 h)

/-- Every allowed star occurs at the root of a marked tree. The bits
at all reduced positions can be chosen before assigning any marks. -/
theorem exists_full [Finite C] (he : D.Extendible) (s : S) (bits : Position C → Bool) :
    ∃ z : D.Full, D.star z.val.1 = s ∧ D.bit z.val.1 = bits root := by
  obtain ⟨a,ha,hs⟩ := D.exists_labels he s
  obtain ⟨z,hz⟩ := D.exists_marked (D.assemble ha bits)
  refine ⟨z,?_⟩
  rw [hz]
  exact ⟨hs,rfl⟩


section Countability

variable [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

instance : SecondCountableTopology D.Tree :=
  inferInstanceAs (SecondCountableTopology ↥{t | D.Legal t})

instance : SecondCountableTopology D.Full :=
  inferInstanceAs (SecondCountableTopology ↥{z | D.Proper z})

instance : TopologicalSpace.MetrizableSpace D.Tree :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

instance : TopologicalSpace.MetrizableSpace D.Full :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

end Countability

end Rules
end Paper2.Rooted
