import Paper7.GeodesicTree

/-! # Paper 7 §15.1. Opposite crossings at a physical edge

Reversing the part of the word already traveled locates a start at
every lift of the specified colored edge. The two starts in a tree are
distinct because one reduced path cannot visit a vertex twice.
-/

noncomputable section
open Set Function Classical Paper7.Threshold Paper2.Rooted Paper2.Marks
namespace Paper7.TreeGame.Fine.Choice
open Geodesic
variable {n r : ℕ} {f : X n → X n} {V : Type} (s : Choice n r f)

def route (L : Lift n V) (u : V) :=
  record (L.atRoot u) (s.w (L.atRoot u)).val

def Crosses (L : Lift n V) (i : Palette n) (v u : V) :=
  ∃ a b, s.route L u = a ++ i :: b ∧ walk L.next b u = v ∧
    walk L.next (i::b) u = L.next i v

theorem endpoint (L : Lift n V) (u : V) :
    walk L.next (s.route L u) u = walk L.next (s.w (L.atRoot u)).val u :=
  L.preserve _ _

theorem shortest (L : Lift n V) (h : L.Unique) (u : V) :
    ∀ w, walk L.next w u = walk L.next (s.w (L.atRoot u)).val u →
      (s.route L u).length ≤ w.length :=
  fun _ e => Lift.shortest h _ _ _ e.symm

theorem locate (L : Lift n V) (i : Palette n) (v : V) (h : s.shorten.Uses i (L.atRoot v)) :
    ∃ u, s.Crosses L i v u := by
  obtain ⟨x,a,b,e,g⟩ := h
  let u := walk L.next b.reverse v
  have at_u : L.atRoot u = x := by
    rw [show L.atRoot u = walk turn b.reverse (L.atRoot v) from map_walk L.acts _ _,
      ← g,smul_word,reverse_walk invol]
  have hit : walk L.next b u = v := by
    simpa only [List.reverse_reverse] using reverse_walk L.back b.reverse v
  refine ⟨u,a,b,?_,hit,?_⟩
  · rw [route,at_u]
    exact e
  · exact congrArg (L.next i) hit

theorem physical [NeZero n] (hn : 2 ≤ n) (h : Within n r f) :
    ∃ (i : Palette n) (x : X n), (star x).has i ∧
      ∀ {V : Type} (L : Lift n V) (v : V), L.atRoot v = x →
        v ≠ L.next i v ∧ ∃ u w, s.Crosses L i v u ∧ s.Crosses L i (L.next i v) w := by
  obtain ⟨i,x,a,hu,hw⟩ := s.shorten.opposition hn h
  refine ⟨i,x,a,?_⟩
  intro V L v e
  subst x
  obtain ⟨u,tu⟩ := s.locate L i v hu
  rw [← L.acts] at hw
  obtain ⟨w,tw⟩ := s.locate L i (L.next i v) hw
  refine ⟨fun eq => active.mpr a ?_,u,w,tu,tw⟩
  exact (L.acts i v).symm.trans (congrArg L.atRoot eq.symm)

private theorem suffix {x : X n} {w a b : List (Palette n)} {i : Palette n}
    (hp : Path turn x w) (e : w = a ++ i :: b) :
    Path turn x (i::b) ∧ Path turn x b := by
  subst w
  have he : Path turn x (i :: b) :=
    ⟨((live_append _ _ _).mp hp.1).2,(List.isChain_append.mp hp.2).2.1⟩
  exact ⟨he,he.1.1,he.2.tail⟩

theorem starts_differ {L : Lift n V} (h : L.Unique) {i : Palette n} {v u w : V}
    (a : s.Crosses L i v u) (b : s.Crosses L i (L.next i v) w) : u ≠ w := by
  rintro rfl
  obtain ⟨p,q,e,hq,hq'⟩ := a
  obtain ⟨p',d,g,hd,hd'⟩ := b
  have hp : Path turn (L.atRoot u) (s.route L u) := record_path _ _
  obtain ⟨hq₀,hq₁⟩ := suffix hp e
  obtain ⟨hd₀,hd₁⟩ := suffix hp g
  rw [L.back] at hd'
  have eq₁ := congrArg List.length (h u _ _ hq₀ hd₁ (hq'.trans hd.symm))
  have eq₂ := congrArg List.length (h u _ _ hd₀ hq₁ (hd'.trans hq.symm))
  simp only [List.length_cons] at eq₁ eq₂
  omega

def lifted (L : Lift n V) (u : V) := walk L.next (s.route L u) u

theorem lifted_type (L : Lift n V) (u : V) :
    L.atRoot (s.lifted L u) = f (L.atRoot u) := by
  rw [lifted,s.endpoint,map_walk L.acts,← smul_word,s.move]

theorem lifted_injective (L : Lift n V) (hi : Injective f) :
    Injective (s.lifted L) := by
  intro u v e
  have root := hi ((s.lifted_type L u).symm.trans
    ((congrArg L.atRoot e).trans (s.lifted_type L v)))
  rw [lifted,lifted,route,route,root] at e
  exact (LeftInverse.injective
    (show LeftInverse (walk L.next (s.route L v).reverse) (walk L.next (s.route L v)) from
      reverse_walk L.back _)) e

def Minimal (L : Lift n V) (u : V) :=
  (s.route L u).length ≤ r ∧ s.lifted L u = walk L.next (s.w (L.atRoot u)).val u ∧
  ∀ w, walk L.next w u = s.lifted L u → (s.route L u).length ≤ w.length

theorem minimal (L : Lift n V) (h : L.Unique) (u : V) : s.Minimal L u :=
  ⟨(record_length _ _).trans (s.w _).property,s.endpoint L u,
    fun w e => s.shortest L h u w (e.trans (s.endpoint L u))⟩

/-- In one physical tree, shortest paths with the very same endpoints
as the original routing cross a specified edge in opposite directions. -/
theorem geodesic_opposition [NeZero n] (hn : 2 ≤ n) (h : Within n r f) :
    ∃ (x : X n) (i : Palette n) (u w : Vertex x),
      let L := tree x
      L.Connected ∧ L.Unique ∧ Injective (s.lifted L) ∧ (∀ y, s.Minimal L y) ∧
      (star x).has i ∧ origin x ≠ L.next i (origin x) ∧ u ≠ w ∧
      s.Crosses L i (origin x) u ∧ s.Crosses L i (L.next i (origin x)) w := by
  obtain ⟨i,x,ha,all⟩ := s.physical hn h
  obtain ⟨ne,u,w,a,b⟩ := all (tree x) (origin x) rfl
  exact ⟨x,i,u,w,tree_connected x,tree_unique x,s.lifted_injective _ h.2.1,
    s.minimal _ (tree_unique x),ha,ne,s.starts_differ (tree_unique x) a b,a,b⟩

end Paper7.TreeGame.Fine.Choice
