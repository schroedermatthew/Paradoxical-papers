import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper2.Rooted
import Paper2.TreeGame

/-! Appendix A.2. A compact space with distance marks, including trees
whose descriptions cease to be rigid when their marks are forgotten.
Only genuine reduced paths impose a separation requirement. -/

namespace Paper2.Rooted
open Marks

abbrev Labels (C : Type) (d : ℕ) := List C → ∀ j, Palette d j

variable {C S : Type} {d : ℕ}
namespace Rules
variable (D : Rules C S d)

/-- A marking is independent of absent moves and double moves. Each
nonempty reduced path of length at most j separates its ends at index j. -/
def Proper (z : D.Tree × Labels C d) : Prop :=
  (∀ w i u, walk D.turn w z.1 ∉ D.present i → z.2 (u ++ i::w) = z.2 (u ++ w)) ∧
  (∀ w i u, z.2 (u ++ i::i::w) = z.2 (u ++ w)) ∧
  ∀ w v j, v ≠ [] → v.length ≤ j → v.IsChain (· ≠ ·) →
    Live D.turn (walk D.turn w z.1) v → z.2 (v ++ w) j ≠ z.2 w j

abbrev Full := {z : D.Tree × Labels C d // D.Proper z}

def move (i : C) (z : D.Full) : D.Full :=
  ⟨(D.turn i z.val.1,fun w => z.val.2 (w ++ [i])), by
    refine ⟨?_,?_,?_⟩
    · intro w j u h
      have he : walk D.turn (w ++ [i]) z.val.1 ∉ D.present j := by
        rw [walk_append]
        exact h
      simpa only [List.append_assoc,List.cons_append] using z.property.1 (w ++ [i]) j u he
    · intro w j u
      simpa only [List.append_assoc,List.cons_append] using z.property.2.1 (w ++ [i]) j u
    · intro w v j hn hl hc hv
      have he : Live D.turn (walk D.turn (w ++ [i]) z.val.1) v := by
        rw [walk_append]
        exact hv
      simpa only [List.append_assoc] using z.property.2.2 (w ++ [i]) v j hn hl hc he⟩

theorem move_invol (i : C) : Function.Involutive (D.move i) := by
  intro z
  refine Subtype.ext (Prod.ext (D.invol i _) (funext fun w => ?_))
  change z.val.2 ((w ++ [i]) ++ [i]) = z.val.2 w
  rw [List.append_assoc]
  change z.val.2 (w ++ [i,i]) = _
  simpa only [List.append_nil] using z.property.2.1 [] i w

theorem move_absent (i : C) (z : D.Full) (h : z.val.1 ∉ D.present i) :
    D.move i z = z := by
  refine Subtype.ext (Prod.ext (D.absent i _ h) (funext fun w => ?_))
  change z.val.2 (w ++ [i]) = z.val.2 w
  simpa only [List.append_nil] using z.property.1 [] i w h

theorem forget_walk (w : List C) (z : D.Full) :
    (walk D.move w z).val.1 = walk D.turn w z.val.1 :=
  map_walk (f := fun x : D.Full => x.val.1) (fun _ _ => rfl) _ _

theorem marks_walk (w : List C) (z : D.Full) (v : List C) :
    (walk D.move w z).val.2 v = z.val.2 (v ++ w) := by
  induction w generalizing v with
  | nil => simp [walk]
  | cons i w ih =>
    change (walk D.move w z).val.2 (v ++ [i]) = _
    rw [ih,List.append_assoc]
    rfl

theorem move_ne_iff (i : C) (z : D.Full) :
    D.move i z ≠ z ↔ z.val.1 ∈ D.present i :=
  ⟨fun h => by_contra fun ha => h (D.move_absent i z ha),
    fun h eq => (D.turn_ne_iff i _).mpr h (congrArg (fun y : D.Full => y.val.1) eq)⟩

theorem live_forget (w : List C) (z : D.Full) :
    Live D.move z w ↔ Live D.turn z.val.1 w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [Live,ih,move_ne_iff,turn_ne_iff,forget_walk]

theorem no_return (z : D.Full) (w : List C) (hn : w ≠ []) (hp : Path D.move z w) :
    walk D.move w z ≠ z := by
  have h := z.property.2.2 [] w w.length hn le_rfl hp.2 ((D.live_forget _ _).mp hp.1)
  rw [List.append_nil] at h
  intro he
  apply h
  have hm := D.marks_walk w z []
  rw [he,List.nil_append] at hm
  exact congrFun hm.symm _

theorem no_collision (z : D.Full) : ¬ Collision D.move z := by
  intro h
  obtain ⟨w,hn,hp,he⟩ := h.loop D.move_invol
  exact D.no_return z w hn hp he

theorem distinct_neighbors (z : D.Full) (i j : C)
    (hi : z.val.1 ∈ D.present i) (hj : z.val.1 ∈ D.present j)
    (e : D.move i z = D.move j z) : i = j := by
  by_contra h
  exact D.no_collision z ⟨[i],[j],⟨⟨trivial,(D.move_ne_iff i z).mpr hi⟩,by simp⟩,
    ⟨⟨trivial,(D.move_ne_iff j z).mpr hj⟩,by simp⟩,by simpa using h,e⟩

section Topology

private theorem closed_imp {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsOpen {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x → q x} := by
  have e : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by
    ext x
    simp only [Set.mem_compl_iff,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact hp.isClosed_compl.union hq

variable [TopologicalSpace S] [DiscreteTopology S]

theorem closed_proper : IsClosed {z | D.Proper z} := by
  let X := D.Tree × Labels C d
  have hc (w : List C) : Continuous (fun z : X => z.2 w) :=
    (continuous_apply w).comp continuous_snd
  have hw (w : List C) : Continuous (fun z : X => walk D.turn w z.1) :=
    (continuous_walk D.continuous_turn w).comp continuous_fst
  simp only [Proper,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun w => isClosed_iInter fun i =>
    isClosed_iInter fun u => ?_) (IsClosed.inter
      (isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun u =>
        isClosed_eq (hc (u ++ i::i::w)) (hc (u ++ w))) ?_)
  · exact closed_imp (((D.clopen_present i).1.isOpen_compl).preimage (hw w))
      (isClosed_eq (hc _) (hc _))
  · refine isClosed_iInter fun w => isClosed_iInter fun v => isClosed_iInter fun j => ?_
    refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact closed_imp ((D.clopen_live v).2.preimage (hw w))
      ((isClosed_discrete {p : Palette d j × Palette d j | p.1 ≠ p.2}).preimage
        (((continuous_apply j).comp (hc (v ++ w))).prodMk
          ((continuous_apply j).comp (hc w))))

instance [Finite S] : CompactSpace D.Full :=
  isCompact_iff_compactSpace.mp D.closed_proper.isCompact

omit [DiscreteTopology S] in
theorem continuous_move (i : C) : Continuous (D.move i) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ((D.continuous_turn i).comp continuous_subtypeVal.fst) ?_
  exact continuous_pi fun w => (continuous_apply (w ++ [i])).comp continuous_subtypeVal.snd

def graph : Graph D.Full C where
  left := {z | D.side (D.star z.val.1) = false}
  left_clopen := (isClopen_discrete {s | D.side s = false}).preimage
    (D.continuous_star.comp continuous_subtypeVal.fst)
  active i := {z | z.val.1 ∈ D.present i}
  clopen i := (D.clopen_present i).preimage continuous_subtypeVal.fst
  turn i := ⟨⟨D.move i,D.move i,D.move_invol i,D.move_invol i⟩,
    D.continuous_move i,D.continuous_move i⟩
  invol := D.move_invol
  stays i z h := (D.neighbor i _ h).1
  changes i z h := by
    have he := (D.neighbor i z.val.1 h).2.1
    change D.side (D.star (D.turn i z.val.1)) = false ↔ D.side (D.star z.val.1) ≠ false
    cases a : D.side (D.star (D.turn i z.val.1)) <;>
      cases b : D.side (D.star z.val.1) <;> simp_all
  unique := D.distinct_neighbors

end Topology

section Forest

variable [TopologicalSpace S] [DiscreteTopology S]

theorem graph_regular [Fintype C] (h : ∀ s, {i | D.has s i}.ncard = d) : D.graph.Regular d := by
  classical
  intro z
  unfold Graph.unitLoad
  rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
  have e : (↑(Finset.univ.filter fun i => z ∈ D.graph.active i) : Set C) =
      {i | D.has (D.star z.val.1) i} := by
    ext i
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [e,h]

/-- Reading a trail backwards gives a genuine reduced word. A repeated
color would repeat an undirected edge in the trail. -/
theorem trail_path {x y : D.Full} (p : D.graph.graph.Walk x y) (hp : p.IsTrail) :
    ∃ w, Path D.move y w ∧ walk D.move w y = x ∧ (w = [] → p.Nil) ∧
      ∀ i ∈ w.head?, s(x,D.move i x) ∈ p.edges := by
  induction p with
  | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,by simp,by simp⟩
  | @cons x y z h p ih =>
    obtain ⟨ht,hf⟩ := (SimpleGraph.Walk.isTrail_cons h p).mp hp
    obtain ⟨w,hw,he,_,hf'⟩ := ih ht
    obtain ⟨i,hi,hi'⟩ := (show D.graph.adj x y from h)
    change D.move i x = y at hi'
    have back : D.move i y = x := by rw [← hi',D.move_invol]
    refine ⟨i::w,⟨⟨hw.1,?_⟩,List.isChain_cons.mpr ⟨?_,hw.2⟩⟩,?_,by simp,?_⟩
    · rw [he,back]
      exact fun e => (D.move_ne_iff i x).mpr hi (hi'.trans e.symm)
    · rintro j hj rfl
      have bad := hf' _ hj
      rw [back,Sym2.eq_swap] at bad
      exact hf bad
    · change D.move i (walk D.move w z) = x
      rw [he,back]
    · simp [hi']

theorem graph_acyclic : D.graph.graph.IsAcyclic := by
  intro x p hp
  obtain ⟨w,hw,he,hn,_⟩ := D.trail_path p hp.isTrail
  exact D.no_return x w (fun h => hp.not_nil (hn h)) hw he

end Forest

section Embed

variable [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- The word-coordinate marking chosen on the rigid subspace satisfies
the finite tests on the compact marked space. -/
def embed (z : Marked D.rigidMoves.total d) : D.Full :=
  ⟨(z.val.1.val,z.val.2),by
    refine ⟨?_,?_,?_⟩
    · intro w i u h
      apply z.property.1
      apply Subtype.ext
      rw [map_walk D.rigid_total,map_walk D.rigid_total,walk_append,walk_append]
      exact congrArg (walk D.turn u) (D.absent i _ h)
    · intro w i u
      apply z.property.1
      apply Subtype.ext
      rw [map_walk D.rigid_total,map_walk D.rigid_total,walk_append,walk_append]
      exact congrArg (walk D.turn u) (D.invol i _)
    · intro w v j hn hj hc hl
      apply Ne.symm
      apply z.property.2
      refine ⟨?_,v,hj,(walk_append _ v w _).symm⟩
      intro he
      have eq := congrArg Subtype.val he
      rw [map_walk D.rigid_total,map_walk D.rigid_total,walk_append] at eq
      exact no_loop z.val.1.property w hn ⟨hl,hc⟩ eq⟩

theorem measurable_embed : Measurable D.embed := by
  have hv : Measurable (fun z : Marked D.rigidMoves.total d => z.val) := measurable_subtypeVal
  exact (hv.fst.subtypeVal.prodMk hv.snd).subtype_mk

theorem embed_reroot (i : C) (z : Marked D.rigidMoves.total d) :
    D.embed (reroot i z) = D.move i (D.embed z) :=
  Subtype.ext (Prod.ext (D.rigid_total i z.val.1) rfl)

end Embed

end Rules
end Paper2.Rooted
