import Paper2.Preserving
import Paper2.NoClosedWalk

/-!
The directed edges of Lemmas 4 and 8. Each old color gives an involution
on its clopen domain. Both orientations of a new possible edge have the
same fresh name. Distinct names on parallel edges are retained.
-/

noncomputable section
open Classical
namespace Paper2.Graph.Named
open Preserving.Extension
/-- A finite family of named clopen matchings, without a specified
bipartition. A partial swap is extended by the identity off its domain. -/
structure Presentation (V I : Type*) [TopologicalSpace V] where
  active : I → Set V
  clopen : ∀ i, IsClopen (active i)
  turn : I → V ≃ₜ V
  invol : ∀ i x, turn i (turn i x) = x
  stays : ∀ i x, x ∈ active i → turn i x ∈ active i
  moves : ∀ i x, x ∈ active i → turn i x ≠ x
  unique : ∀ x i j, x ∈ active i → x ∈ active j → turn i x = turn j x → i = j

def Presentation.graph {V I : Type*} [TopologicalSpace V] (D : Presentation V I) :
    SimpleGraph V where
  Adj x y := ∃ i, x ∈ D.active i ∧ D.turn i x = y
  symm := by
    constructor
    rintro _ _ ⟨i,hi,rfl⟩
    exact ⟨i,D.stays _ _ hi,D.invol _ _⟩
  loopless := by
    constructor
    rintro x ⟨i,h,e⟩
    exact D.moves i x h e

def ofGraph {V I : Type*} [TopologicalSpace V] (G : Graph V I) : Presentation V I :=
  ⟨G.active,G.clopen,G.turn,G.invol,G.stays,
    fun i x h => (show G.graph.Adj x (G.turn i x) from ⟨i,h,rfl⟩).ne.symm,G.unique⟩

theorem ofGraph_graph {V I : Type*} [TopologicalSpace V] (G : Graph V I) :
    (ofGraph G).graph = G.graph := rfl

variable {V I Q : Type*} [TopologicalSpace V] (G : Presentation V I) (A B : Set V)

abbrev Old := (i : I) × G.active i
abbrev Dart := Edge (Old G) A B

variable {G A B}

def src : Dart G A B → V := Sum.elim (fun e => e.2.val)
  (fun p => if p.1 then p.2.1.val else p.2.2.val)

def dst : Dart G A B → V := Sum.elim (fun e => G.turn e.1 e.2.val)
  (fun p => if p.1 then p.2.2.val else p.2.1.val)

def name : Dart G A B → Option I := Sum.elim (fun e => some e.1) (fun _ => none)

def rev : Dart G A B → Dart G A B :=
  Sum.elim (fun e => .inl ⟨e.1,G.turn e.1 e.2.val,G.stays _ _ e.2.property⟩)
    (fun p => .inr (!p.1,p.2))

def step (e d : Dart G A B) : Prop := dst e = src d ∧ name e ≠ name d

theorem matching (a b : Bool × A × B) :
    ¬ step (G := G) (.inr a) (.inr b) := fun h => h.2 rfl

theorem reverse_twice : Function.Involutive (rev (G := G) (A := A) (B := B)) := by
  rintro (⟨i,x,h⟩ | ⟨b,x,y⟩)
  · simp [rev,G.invol]
  · simp [rev]

theorem reverse_src (e : Dart G A B) : src (rev e) = dst e := by
  rcases e with e | ⟨b,x,y⟩
  · rfl
  · cases b <;> rfl

theorem reverse_name (e : Dart G A B) : name (rev e) = name e := by
  cases e <;> rfl

theorem no_loop (hd : Disjoint A B) (e : Dart G A B) : src e ≠ dst e := by
  rcases e with ⟨i,x,h⟩ | ⟨b,x,y⟩
  · exact (show G.graph.Adj x (G.turn i x) from ⟨i,h,rfl⟩).ne
  · have he : x.val ≠ y.val := fun h => Set.disjoint_left.mp hd (h ▸ x.property) y.property
    cases b
    · exact he.symm
    · exact he

variable {μ : Set A → Q} {ν : Set B → Q}

theorem must_reverse (hd : Disjoint A B) (f : Preserving μ ν)
    (e d : Dart G A B) (he : (family μ ν step).present f e)
    (hh : (family μ ν step).present f d)
    (hx : dst e = src d) (hc : name e = name d) : d = rev e := by
  rcases e with ⟨i,x,h⟩ | ⟨a,x,y⟩ <;> rcases d with ⟨j,z,hz⟩ | ⟨b,u,v⟩
  · have hij : i = j := Option.some.inj hc
    subst j
    have := (show G.turn i x = z from hx)
    subst z
    rfl
  · cases hc
  · cases hc
  · change f.map x = y at he
    change f.map u = v at hh
    subst y v
    have ne (r t : A) : r.val ≠ (f.map t).val :=
      fun h => Set.disjoint_left.mp hd (h ▸ r.property) (f.map t).property
    cases a <;> cases b
    · exact (ne x u hx).elim
    · have he : x = u := Subtype.ext hx
      subst u
      rfl
    · have he : x = u := f.map.injective (Subtype.ext hx)
      subst u
      rfl
    · exact (ne u x hx.symm).elim

def law (G : Presentation V I) (μ : Set A → Q) (ν : Set B → Q) (hd : Disjoint A B) :
    WalkLaw V μ ν (step (G := G)) where
  src := src
  dst := dst
  rev := rev
  invol := reverse_twice
  reverse := reverse_src
  fresh _ _ _ := rfl
  loopless := no_loop hd
  follow e _ h := ⟨h.1,fun he => h.2 (he ▸ (reverse_name e).symm)⟩
  join f e d he hh hx hn := ⟨hx,fun hc => hn (must_reverse hd f e d he hh hx hc)⟩

private theorem choose_cont (f g : Bool × A × B → V) (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun p => if p.1 then f p else g p) := by
  have hc : IsClopen {p : Bool × A × B | p.1 = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage continuous_fst
  apply Continuous.if _ hf hg
  rw [hc.frontier_eq]
  simp

theorem continuous_src : Continuous (src (G := G) (A := A) (B := B)) := by
  apply Continuous.sumElim
  · exact continuous_sigma_iff.mpr fun _ => continuous_subtypeVal
  · exact choose_cont _ _ (continuous_subtypeVal.comp continuous_snd.fst)
      (continuous_subtypeVal.comp continuous_snd.snd)

theorem continuous_dst : Continuous (dst (G := G) (A := A) (B := B)) := by
  apply Continuous.sumElim
  · exact continuous_sigma_iff.mpr fun i => (G.turn i).continuous.comp continuous_subtypeVal
  · exact choose_cont _ _ (continuous_subtypeVal.comp continuous_snd.snd)
      (continuous_subtypeVal.comp continuous_snd.fst)

theorem closed_step [T2Space V] :
    IsClosed {p : Dart G A B × Dart G A B | step p.1 p.2} := by
  let : TopologicalSpace (Option I) := ⊥
  let : DiscreteTopology (Option I) := ⟨rfl⟩
  have hn : Continuous (name (G := G) (A := A) (B := B)) := by
    apply Continuous.sumElim
    · apply continuous_sigma_iff.mpr
      intro i
      change Continuous (fun _ : G.active i => some i)
      exact continuous_const
    · exact continuous_const
  have hc := isClopen_discrete {p : Option I × Option I | p.1 ≠ p.2}
  exact (isClosed_eq (continuous_dst.comp continuous_fst)
    (continuous_src.comp continuous_snd)).inter
    (hc.1.preimage ((hn.comp continuous_fst).prodMk (hn.comp continuous_snd)))

/-- Cut a cyclic word at the chosen directed edge. Its successor occurs
in the original list, including for a two-edge cycle. -/
theorem successor {w : List (Dart G A B)} (hw : (family μ ν step).Cycle w)
    (e : Dart G A B) (he : e ∈ w) : ∃ d ∈ w, step e d := by
  obtain ⟨a,b,hab⟩ := List.append_of_mem he
  have hc := hw.2 _ _ _ hab
  change (e :: ((b ++ a) ++ [e])).IsChain step at hc
  cases h : b ++ a with
  | nil =>
    have hl := hw.1
    rw [hab] at hl
    simp only [List.length_append,List.length_cons] at hl
    have hh := congrArg List.length h
    simp only [List.length_append,List.length_nil] at hh
    omega
  | cons d t =>
    rw [h,List.cons_append,List.isChain_cons_cons] at hc
    have hm : d ∈ b ++ a := by rw [h]; simp
    refine ⟨d,?_,hc.1⟩
    rw [hab]
    simp only [List.mem_append,List.mem_cons] at hm ⊢
    tauto

theorem old_next {e d : Old G}
    (h : step (A := A) (B := B) (.inl e) (.inl d)) :
    src (G := G) (A := A) (B := B) (.inl e) ≠
      dst (G := G) (A := A) (B := B) (.inl d) := by
  rcases e with ⟨i,x,hx⟩
  rcases d with ⟨j,y,hy⟩
  have he : G.turn i x = y := h.1
  subst y
  intro ht
  exact h.2 (congrArg some (G.unique (G.turn i x) i j (G.stays i _ hx) hy
    ((G.invol i x).trans ht)))

theorem old_forest (hg : G.graph.IsAcyclic) : (family μ ν (step (G := G))).OldForest := by
  intro f w hw _
  by_contra hn
  have hne : w ≠ [] := by
    intro he
    have hl := hw.1
    simp [he] at hl
  have no_new : ∀ p, Sum.inr p ∈ w → False :=
    fun p hp => hn ⟨_,hp,⟨p,rfl⟩⟩
  apply no_closed_walk (x := src) (y := dst) hg hne
  · rintro (⟨i,x,h⟩ | p) he
    · exact ⟨i,h,rfl⟩
    · exact (no_new p he).elim
  · intro e he
    obtain ⟨d,hd,hs⟩ := successor hw e he
    refine ⟨d,hd,hs.1,?_⟩
    rcases e with e | p
    · rcases d with d | q
      · exact old_next hs
      · exact (no_new q hd).elim
    · exact (no_new p he).elim

open TopologicalSpace

/-- Lemmas 4 and 8 on the actual directed edges of a finite presentation.
What remains is to supply a preserving map and the local avoidance property. -/
theorem reconnect [Finite I] [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
    (hg : G.graph.IsAcyclic) (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B)
    (h : Nonempty (Preserving μ ν)) (avoid : CanAvoid μ ν (step (G := G))) :
    ∃ f : Preserving μ ν, ∀ w, (family μ ν (step (G := G))).Cycle w →
      (family μ ν (step (G := G))).Uses f w → False := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.1.isCompact
  let : ∀ i, CompactSpace (G.active i) := fun i => isCompact_iff_compactSpace.mp (G.clopen i).1.isCompact
  exact (law G μ ν hd).extension h closed_step matching (old_forest hg) avoid


variable [Finite I] [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
  [Nonempty A] [Nonempty B]

/-- Lemma 8 reduced to the change inside a single clopen. -/
theorem splitting [AddCommMonoid Q] (hg : G.graph.IsAcyclic)
    (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B)
    (ha : Pairing.Splitting μ) (hb : Pairing.Splitting ν) (he : μ Set.univ = ν Set.univ)
    (avoid : CanAvoid μ ν (step (G := G))) :
    ∃ f : Preserving μ ν, ∀ w, (family μ ν (step (G := G))).Cycle w →
      (family μ ν (step (G := G))).Uses f w → False := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.1.isCompact
  exact reconnect hg hA hB hd (Preserving.nonempty_of_splitting ha hb he) avoid

open Filling in
/-- Lemma 4 reduced to the same local problem for signed charges. -/
theorem filling {J : Type*} {a : J → Set A → ℚ} {b : J → Set B → ℚ}
    (hg : G.graph.IsAcyclic) (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B)
    (h : ∀ i, ClopenCharge (a i)) (g : ∀ i, ClopenCharge (b i))
    (ha : Fills a) (hb : Fills b) (he : ∀ i, a i Set.univ = b i Set.univ)
    (avoid : CanAvoid (vector a) (vector b) (step (G := G))) :
    ∃ f : Preserving (vector a) (vector b), ∀ w,
      (family (vector a) (vector b) (step (G := G))).Cycle w →
      (family (vector a) (vector b) (step (G := G))).Uses f w → False := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.1.isCompact
  exact reconnect hg hA hB hd (Preserving.nonempty_of_filling h g ha hb he) avoid

end Paper2.Graph.Named
