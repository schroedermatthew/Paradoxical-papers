import Mathlib.Topology.Maps.Proper.Basic

/-!
# Reconnecting one cell at a time (§§4 and 10.3)

An edge is directed and includes its name. The relation on consecutive edges
tests whether they concatenate without immediate reversal. The parameter
space M can consist of charge-preserving or monoid-value-preserving maps.

The geometric inputs are explicit in 'LocalMoves' below. We prove the gap
argument, the last-cell argument, openness via compact witnesses, induction
on the bound and the simultaneous Baire conclusion.
-/

namespace Paper2.CycleAvoidance

variable {M E : Type*}

/-- A family of presentations with the old edges always present and a new
matching. Both orientations of every new edge belong to 'fresh'. -/
structure Family (M E : Type*) where
  present : M → E → Prop
  step : E → E → Prop
  fresh : Set E

namespace Family
variable {D : Family M E} {f g : M} {n : ℕ} {c : Set E}

/-- A nontrivial cyclically reduced closed word in a loopless presentation.
Cut at each occurrence in turn, repeating the cut edge at the end. This
includes length two with distinct edge names. -/
def Cycle (D : Family M E) (w : List E) : Prop :=
  2 ≤ w.length ∧ ∀ a e b, w = a ++ e :: b → (e :: ((b ++ a) ++ [e])).IsChain D.step

/-- It suffices to check one traversal with the starting edge repeated
at the end. Cutting elsewhere simply interchanges the two subchains. -/
theorem cycle_cons (e : E) (w : List E) :
    D.Cycle (e :: w) ↔ 2 ≤ (e :: w).length ∧ (e :: (w ++ [e])).IsChain D.step := by
  constructor
  · intro h
    exact ⟨h.1,by simpa using h.2 [] e w rfl⟩
  rintro ⟨hn,h⟩
  refine ⟨hn,fun a d b he => ?_⟩
  cases a with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    simpa using h
  | cons x a =>
    simp only [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [List.append_assoc,List.cons_append,List.isChain_cons_split] at h ⊢
    exact ⟨h.2,h.1⟩

def Uses (D : Family M E) (f : M) (w : List E) := ∀ e ∈ w, D.present f e

def Clear (D : Family M E) (n : ℕ) : Set M :=
  {f | ∀ w, D.Cycle w → D.Uses f w → n < w.length}

/-- A segment of the remaining graph, between two directed cell edges.
The edges e and d themselves do not count towards the length of the gap. -/
def Gap (D : Family M E) (f : M) (c : Set E) (e d : E) (a : List E) : Prop :=
  (e :: (a ++ [d])).IsChain D.step ∧ D.Uses f a ∧ ∀ y ∈ a, y ∉ c

/-- Reconnect just one cell, avoiding every short return to the same edge.
Separation between distinct visits is a separate neighborhood condition. -/
structure Move (D : Family M E) (n : ℕ) (c : Set E) (f g : M) : Prop where
  fixed : ∀ e, e ∉ c → D.present g e → D.present f e
  avoid : ∀ e ∈ c, D.present g e → ∀ a, D.Gap g c e e a → 0 < a.length → n - 1 < a.length

/-- Finite local data at one length. Each cell includes both directions
of its edges. The set W keeps the cell images and separation tests fixed. -/
structure LocalMoves (D : Family M E) (n : ℕ) (W : Set M) (cells : List (Set E)) : Prop where
  cover : ∀ e ∈ D.fresh, ∃ c ∈ cells, e ∈ c
  matching : ∀ g ∈ W, ∀ c ∈ cells, ∀ e ∈ c, ∀ d ∈ c,
    D.present g e → D.present g d → ¬ D.step e d
  separate : ∀ g ∈ W, ∀ c ∈ cells, ∀ e ∈ c, ∀ d ∈ c, D.present g e → D.present g d →
    ∀ a, D.Gap g c e d a → 0 < a.length → n - 2 < a.length
  reconnect : ∀ f ∈ W, ∀ c ∈ cells, ∃ g ∈ W, D.Move n c f g

private theorem first_visit (c : Set E) (w : List E) (h : ¬∀ e ∈ w, e ∉ c) :
    ∃ a d b, w = a ++ d :: b ∧ d ∈ c ∧ ∀ y ∈ a, y ∉ c := by
  induction w with
  | nil => simp at h
  | cons e w ih =>
    by_cases he : e ∈ c
    · exact ⟨[],e,w,rfl,he,by simp⟩
    have hw : ¬∀ d ∈ w, d ∉ c := fun hw => h (by simpa [he] using hw)
    obtain ⟨a,d,b,rfl,hd,ha⟩ := ih hw
    exact ⟨e :: a,d,b,rfl,hd,by simpa [he] using ha⟩

variable {W : Set M} {cells : List (Set E)}

/-- Cutting at a visit gives either a return of length at most n−1 or
a gap of length at most n−2. The matching property excludes zero gaps. -/
theorem LocalMoves.eliminate (L : D.LocalMoves n W cells) (hg : g ∈ W) (hc : c ∈ cells)
    (move : D.Move n c f g) {w : List E} (hw : D.Cycle w) (hu : D.Uses g w)
    (hn : w.length ≤ n) : ∀ e ∈ w, e ∉ c := by
  intro e he hec
  have hge := hu e he
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp he
  have hchain := hw.2 p e q rfl
  have hlen := hw.1
  simp only [List.length_append, List.length_cons] at hlen hn
  have huse : D.Uses g (q ++ p) := by
    intro y hy
    apply hu
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto
  have le : (q ++ p).length ≤ n - 1 := by simp only [List.length_append]; omega
  have pos : 0 < (q ++ p).length := by simp only [List.length_append]; omega
  by_cases hs : ∀ y ∈ q ++ p, y ∉ c
  · exact (move.avoid e hec hge _ ⟨hchain,huse,hs⟩ pos).not_ge le
  obtain ⟨a,d,b,ha,hd,ho⟩ := first_visit c (q ++ p) hs
  rw [ha] at huse hchain le
  rw [List.append_assoc, List.cons_append] at hchain
  have hseg := (List.isChain_cons_split.mp hchain).1
  have hgd := huse d (by simp)
  have hpos : 0 < a.length := by
    cases a with
    | nil => exact (L.matching g hg c hc e hec d hd hge hgd
        (List.isChain_cons_cons.mp hseg).1).elim
    | cons => simp
  have hgap : D.Gap g c e d a :=
    ⟨hseg,fun y hy => huse y (List.mem_append_left _ hy),ho⟩
  have hlt := L.separate g hg c hc e hec d hd hge hgd a hgap hpos
  simp only [List.length_append,List.length_cons] at le
  omega

/-- Run a finite list of moves. Pull each surviving word back through
the list in reverse order. Its last contributing cell would eliminate it,
so it avoids every processed cell and already occurred at the start. -/
theorem LocalMoves.process (L : D.LocalMoves n W cells) (todo : List (Set E))
    (sub : todo ⊆ cells) (hf : f ∈ W) :
    ∃ g ∈ W, ∀ w, D.Cycle w → D.Uses g w → w.length ≤ n →
      D.Uses f w ∧ ∀ c ∈ todo, ∀ e ∈ w, e ∉ c := by
  induction todo generalizing f with
  | nil => exact ⟨f,hf,fun _ _ hu _ => ⟨hu,by simp⟩⟩
  | cons c todo ih =>
    have hc := sub (List.mem_cons_self (a := c) (l := todo))
    obtain ⟨k,hk,mv⟩ := L.reconnect f hf c hc
    obtain ⟨g,hg,hback⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) hk
    refine ⟨g,hg,fun w hw hu hn => ?_⟩
    obtain ⟨hkw,hrest⟩ := hback w hw hu hn
    have ha := L.eliminate hk hc mv hw hkw hn
    refine ⟨fun e he => mv.fixed e (ha e he) (hkw e he),?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact ha
    · exact hrest d h

/-- An initial forest means that any cyclically reduced word present
in the presentation uses at least one of the new edges. -/
def OldForest (D : Family M E) : Prop :=
  ∀ f w, D.Cycle w → D.Uses f w → ∃ e ∈ w, e ∈ D.fresh

theorem LocalMoves.finish (L : D.LocalMoves n W cells) (old : D.OldForest) (hf : f ∈ W) :
    ∃ g ∈ W, g ∈ D.Clear n := by
  obtain ⟨g,hg,hback⟩ := L.process cells (fun _ h => h) hf
  refine ⟨g,hg,fun w hw hu => ?_⟩
  by_contra! h
  obtain ⟨e,he,hfresh⟩ := old g w hw hu
  obtain ⟨c,hc,hec⟩ := L.cover e hfresh
  exact (hback w hw hu h).2 c hc e he hec

variable [TopologicalSpace E] [TopologicalSpace M]

/-- For a finite alphabet use the compact space of named directed edges.
Incidence and unequal inverse names give the closed step test. -/
structure ClosedTests (D : Family M E) : Prop where
  step : IsClosed {p : E × E | D.step p.1 p.2}
  present : IsClosed {p : M × E | D.present p.1 p.2}

private theorem closed_forall {X I : Type*} [TopologicalSpace X] (p : X → I → Prop)
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

omit [TopologicalSpace M] in
private theorem closed_chain {I : Type*} (hs : IsClosed {p : E × E | D.step p.1 p.2})
    (w : List I) : IsClosed {v : I → E | (w.map v).IsChain D.step} := by
  induction w with
  | nil => simp
  | cons i w ih =>
    cases w with
    | nil => simp
    | cons j w =>
      simp only [List.map_cons,List.isChain_cons_cons]
      exact (hs.preimage ((continuous_apply i).prodMk (continuous_apply j))).inter ih

omit [TopologicalSpace M] in
private theorem closed_cycle {I : Type*} (hs : IsClosed {p : E × E | D.step p.1 p.2})
    (w : List I) : IsClosed {v : I → E | D.Cycle (w.map v)} := by
  let cuts := {z : List I × I × List I // w = z.1 ++ z.2.1 :: z.2.2}
  have eq : {v : I → E | D.Cycle (w.map v)} =
      {v | 2 ≤ w.length} ∩ {v | ∀ z : cuts,
        ((z.val.2.1 :: ((z.val.2.2 ++ z.val.1) ++ [z.val.2.1])).map v).IsChain D.step} := by
    ext v
    constructor
    · intro h
      refine ⟨by simpa using h.1,fun z => ?_⟩
      simpa using h.2 (z.val.1.map v) (v z.val.2.1) (z.val.2.2.map v)
        (by simpa only [List.map_append,List.map_cons] using congrArg (List.map v) z.property)
    · rintro ⟨hn,h⟩
      refine ⟨by simpa using hn,fun a e b he => ?_⟩
      obtain ⟨p,t,ht,rfl,ht'⟩ := List.map_eq_append_iff.mp he
      obtain ⟨i,q,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp ht'
      simpa using h ⟨(p,i,q),ht⟩
  rw [eq]
  have hc : IsClosed {v : I → E | 2 ≤ w.length} := by
    by_cases h : 2 ≤ w.length <;> simp [h]
  exact hc.inter (closed_forall _ fun _ => closed_chain hs _)

variable [CompactSpace E]

def bad (D : Family M E) (k : ℕ) : Set M :=
  {f | ∃ v : Fin k → E, D.Cycle (List.ofFn v) ∧ D.Uses f (List.ofFn v)}

/-- Project the compact tuple of k edges away from the closed witness set. -/
theorem ClosedTests.closed_bad (h : D.ClosedTests) (k : ℕ) : IsClosed (D.bad k) := by
  let T := {p : M × (Fin k → E) | D.Cycle (List.ofFn p.2) ∧ ∀ i, D.present p.1 (p.2 i)}
  have hc : IsClosed {v : Fin k → E | D.Cycle (List.ofFn v)} := by
    simpa only [List.map_ofFn,Function.comp_id] using
      closed_cycle h.step (List.ofFn (id : Fin k → Fin k))
  have ht : IsClosed T := by
    refine (hc.preimage continuous_snd).inter (closed_forall _ fun i => ?_)
    have hc' : Continuous (fun p : M × (Fin k → E) => (p.1,p.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact h.present.preimage hc'
  have eq : D.bad k = Prod.fst '' T := by
    ext f
    constructor
    · rintro ⟨v,hc,hu⟩
      exact ⟨(f,v),⟨hc,fun i => hu (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩,rfl⟩
    · rintro ⟨⟨f,v⟩,⟨hc,hu⟩,rfl⟩
      refine ⟨v,hc,fun e he => ?_⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hu i
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ht

theorem ClosedTests.open_clear (h : D.ClosedTests) (n : ℕ) : IsOpen (D.Clear n) := by
  have eq : D.Clear n = ⋂ k : Fin (n+1), (D.bad k.val)ᶜ := by
    ext f
    rw [Set.mem_iInter]
    constructor
    · rintro hf k ⟨v,hc,hu⟩
      have hlt := hf _ hc hu
      rw [List.length_ofFn] at hlt
      omega
    · intro hf w hc hu
      by_contra! hn
      exact hf ⟨w.length,by omega⟩ ⟨w.get,by simpa using hc,by simpa using hu⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun k => (h.closed_bad k.val).isOpen_compl

/-- The geometric input left to a particular map space. Around a map
without shorter cycles, choose a finite separated partition that allows
the individual small reconnections. No condition excluding length n
cycles is imposed on W. -/
def CanReconnect (D : Family M E) : Prop :=
  ∀ n, 2 ≤ n → ∀ U : Set M, IsOpen U → ∀ f ∈ U, f ∈ D.Clear (n-1) →
    ∃ W : Set M, IsOpen W ∧ f ∈ W ∧ W ⊆ U ∧
      ∃ cells : List (Set E), D.LocalMoves n W cells

theorem dense_clear (h : D.ClosedTests) (old : D.OldForest) (localMoves : D.CanReconnect)
    (n : ℕ) : Dense (D.Clear n) := by
  induction n with
  | zero =>
    exact dense_iff_inter_open.mpr fun _ _ ⟨f,hf⟩ =>
      ⟨f,hf,fun _ hw _ => lt_of_lt_of_le (by decide : 0 < 2) hw.1⟩
  | succ n ih =>
    apply dense_iff_inter_open.mpr
    intro U ho hu
    obtain ⟨f,hf,hshort⟩ := dense_iff_inter_open.mp ih U ho hu
    by_cases hn : 2 ≤ n+1
    · obtain ⟨W,_,hw,hsub,cells,L⟩ := localMoves (n+1) hn (U ∩ D.Clear n)
        (ho.inter (h.open_clear _)) f ⟨hf,hshort⟩ hshort
      obtain ⟨g,hg,hclear⟩ := L.finish old hw
      exact ⟨g,(hsub hg).1,hclear⟩
    exact ⟨f,hf,fun _ hw _ => lt_of_lt_of_le (not_le.mp hn) hw.1⟩

def Forest (D : Family M E) : Set M :=
  {f | ∀ w, D.Cycle w → D.Uses f w → False}

/-- Common category conclusion for Lemmas 4 and 8. It requires no
subtraction of values, only the local data and closed tests above. -/
theorem dense_forest [BaireSpace M] (h : D.ClosedTests) (old : D.OldForest)
    (localMoves : D.CanReconnect) : Dense D.Forest := by
  have eq : D.Forest = ⋂ n, D.Clear n := by
    ext f
    rw [Set.mem_iInter]
    exact ⟨fun hf _ w hw hu => (hf w hw hu).elim,
      fun hf w hw hu => (lt_irrefl _) (hf w.length w hw hu)⟩
  rw [eq]
  exact dense_iInter_of_isOpen_nat h.open_clear (dense_clear h old localMoves)

theorem exists_forest [BaireSpace M] [Nonempty M] (h : D.ClosedTests) (old : D.OldForest)
    (localMoves : D.CanReconnect) : ∃ f, ∀ w, D.Cycle w → D.Uses f w → False :=
  (dense_forest h old localMoves).nonempty

/-- Positive gaps of length at most n−2 are excluded. -/
def Separated (D : Family M E) (n : ℕ) (c : Set E) : Set M :=
  {f | ∀ e ∈ c, ∀ d ∈ c, D.present f e → D.present f d →
    ∀ a, D.Gap f c e d a → 0 < a.length → n - 2 < a.length}

private def gapBad (D : Family M E) (k : ℕ) (c : Set E) : Set M :=
  {f | ∃ e ∈ c, ∃ d ∈ c, D.present f e ∧ D.present f d ∧
    ∃ a, D.Gap f c e d a ∧ a.length = k}

private theorem ClosedTests.closed_gapBad (h : D.ClosedTests) (k : ℕ) (hc : IsClopen c) :
    IsClosed (D.gapBad k c) := by
  let I := Option (Option (Fin k))
  let i : I := none
  let j : I := some none
  let t : Fin k → I := fun u => some (some u)
  let w : List I := i :: (List.ofFn t ++ [j])
  let X := M × (I → E)
  let S := {p : X | (w.map p.2).IsChain D.step ∧ p.2 i ∈ c ∧ p.2 j ∈ c ∧
    D.present p.1 (p.2 i) ∧ D.present p.1 (p.2 j) ∧
    ∀ u, D.present p.1 (p.2 (t u)) ∧ p.2 (t u) ∉ c}
  have cp (r : I) : Continuous (fun p : X => p.2 r) :=
    (continuous_apply r).comp continuous_snd
  have cc (r : I) : IsClosed {p : X | D.present p.1 (p.2 r)} :=
    h.present.preimage (show Continuous (fun p : X => (p.1,p.2 r)) from
      continuous_fst.prodMk (cp r))
  have cs : IsClosed S := by
    refine ((closed_chain h.step w).preimage (show Continuous (fun p : X => p.2) from
      continuous_snd)).inter ((hc.1.preimage (cp i)).inter ((hc.1.preimage (cp j)).inter
      ((cc i).inter ((cc j).inter (closed_forall _ fun u => ?_)))))
    exact (cc (t u)).inter (hc.2.isClosed_compl.preimage (cp (t u)))
  have eq : D.gapBad k c = Prod.fst '' S := by
    ext f
    constructor
    · rintro ⟨e,he,d,hd,hfe,hfd,a,⟨hs,ha,ho⟩,rfl⟩
      let v : Option (Option (Fin a.length)) → E
        | none => e
        | some none => d
        | some (some u) => a.get u
      refine ⟨(f,v),⟨?_,he,hd,hfe,hfd,fun u => ⟨ha _ (List.get_mem a u),ho _ (List.get_mem a u)⟩⟩,rfl⟩
      simp only [w,List.map_cons,List.map_append,List.map_nil,List.map_ofFn]
      change (e :: (List.ofFn a.get ++ [d])).IsChain D.step
      simpa using hs
    · rintro ⟨⟨f,v⟩,⟨hs,he,hd,hfe,hfd,ha⟩,rfl⟩
      refine ⟨v i,he,v j,hd,hfe,hfd,List.ofFn (v ∘ t),⟨?_,?_,?_⟩,List.length_ofFn⟩
      · simpa only [w,List.map_cons,List.map_append,List.map_nil,List.map_ofFn] using hs
      · intro e he
        obtain ⟨u,rfl⟩ := List.mem_ofFn.mp he
        exact (ha u).1
      · intro e he
        obtain ⟨u,rfl⟩ := List.mem_ofFn.mp he
        exact (ha u).2
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cs

/-- Separation persists in a neighborhood of the initial parameter. -/
theorem ClosedTests.open_separated (h : D.ClosedTests) (n : ℕ) (hc : IsClopen c) :
    IsOpen (D.Separated n c) := by
  have eq : D.Separated n c = ⋂ k : Fin (n-2), (D.gapBad (k.val+1) c)ᶜ := by
    ext f
    rw [Set.mem_iInter]
    constructor
    · rintro hf k ⟨e,he,d,hd,hfe,hfd,a,ha,hk⟩
      have hlt := hf e he d hd hfe hfd a ha (by omega)
      omega
    · intro hf e he d hd hfe hfd a ha hp
      by_contra! hn
      exact hf ⟨a.length-1,by omega⟩ ⟨e,he,d,hd,hfe,hfd,a,ha,by simp; omega⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun _ => (h.closed_gapBad _ hc).isOpen_compl

/-- The cells only need to be separated at the initial map. On the open
region V of fixed paired images the maps can be changed arbitrarily little
while avoiding the finite family of short returns to a cell edge. -/
structure PartitionAt (D : Family M E) (n : ℕ) (f : M) (V : Set M) (cells : List (Set E)) :
    Prop where
  cover : ∀ e ∈ D.fresh, ∃ c ∈ cells, e ∈ c
  clopen : ∀ c ∈ cells, IsClopen c
  separate : ∀ c ∈ cells, f ∈ D.Separated n c
  matching : ∀ g ∈ V, ∀ c ∈ cells, ∀ e ∈ c, ∀ d ∈ c,
    D.present g e → D.present g d → ¬ D.step e d
  reconnect : ∀ U : Set M, IsOpen U → U ⊆ V → ∀ g ∈ U, ∀ c ∈ cells, ∃ k ∈ U, D.Move n c g k

theorem ClosedTests.canReconnect (h : D.ClosedTests)
    (parts : ∀ n, 2 ≤ n → ∀ f ∈ D.Clear (n-1),
      ∃ V : Set M, IsOpen V ∧ f ∈ V ∧ ∃ cells, D.PartitionAt n f V cells) : D.CanReconnect := by
  intro n hn U ho f hf hs
  obtain ⟨V,hv,hfv,cells,p⟩ := parts n hn f hs
  let W := (U ∩ V) ∩ ⋂ i : Fin cells.length, D.Separated n (cells.get i)
  have hw : IsOpen W := (ho.inter hv).inter (isOpen_iInter_of_finite fun i =>
    h.open_separated n (p.clopen _ (List.get_mem cells i)))
  have sub : W ⊆ V := fun _ hx => hx.1.2
  refine ⟨W,hw,⟨⟨hf,hfv⟩,Set.mem_iInter.mpr fun i => p.separate _ (List.get_mem cells i)⟩,
    fun _ hx => hx.1.1,cells,p.cover,fun g hg => p.matching g (sub hg),?_,p.reconnect W hw sub⟩
  intro g hg c hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  exact Set.mem_iInter.mp hg.2 i

/-- Lemmas 4 and 8, reduced to the initial partitions and local moves. -/
theorem dense_forest_of_partitions [BaireSpace M] (h : D.ClosedTests) (old : D.OldForest)
    (parts : ∀ n, 2 ≤ n → ∀ f ∈ D.Clear (n-1),
      ∃ V : Set M, IsOpen V ∧ f ∈ V ∧ ∃ cells, D.PartitionAt n f V cells) :
    Dense D.Forest :=
  dense_forest h old (h.canReconnect parts)

end Family
end Paper2.CycleAvoidance
