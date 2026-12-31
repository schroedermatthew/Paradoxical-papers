import Paper7.MeetingLemma
import Paper7.MeetingBinaryTree
import Paper7.Geodesic

/-! # Paper 7, §§14–15. Lifting the meetings into a single physical tree

Each incoming step selects one of n colors. A sequence of such choices
is a reduced live walk. Its address distinguishes the physical vertices
even when their rooted types coincide. The selected path starts at one
fixed root and each step increases its physical depth by one.
-/

noncomputable section
open Function Set Classical MeasureTheory Paper7.Threshold Paper2.Rooted Paper2.Marks
open Paper7.TreeGame.Fine.Geodesic
namespace Paper7.TreeGame
variable {n : ℕ} {V : Type}

namespace Fine.Geodesic.Lift
variable (L : Lift n V)

/-- Following any prefix bijects the two fibers of physical lifts. -/
theorem bijective_word (x : X n) (w : List (Palette n)) :
    BijOn (walk L.next w) {v | L.atRoot v = x} {v | L.atRoot v = walk turn w x} := by
  have inv : LeftInverse (walk L.next w.reverse) (walk L.next w) := reverse_walk L.back w
  refine ⟨fun v hv => ?_,inv.injective.injOn,?_⟩
  · exact (map_walk L.acts w v).trans (congrArg (walk turn w) hv)
  · intro v hv
    refine ⟨walk L.next w.reverse v,?_,?_⟩
    · change L.atRoot v = _ at hv
      rw [mem_ofPred_eq,map_walk L.acts,hv,reverse_walk invol]
    · simpa only [List.reverse_reverse] using reverse_walk L.back w.reverse v

/-- Each lift of a covered type receives one end, including stationary paths. -/
theorem covered {f : X n → X n} {r : ℕ} (s : Choice n r f) (hi : Injective f) (v : V) :
    L.atRoot v ∈ range f ↔ ∃! u, s.lifted L u = v := by
  constructor
  · rintro ⟨x,hx⟩
    have ty : L.atRoot v = walk turn (s.w x).val x := by rw [← smul_word,s.move,hx]
    obtain ⟨u,hu,eq⟩ := (L.bijective_word x (s.w x).val).surjOn ty
    have end_at : s.lifted L u = v := by
      rw [Choice.lifted,s.endpoint,show L.atRoot u = x from hu]
      exact eq
    exact ⟨u,end_at,fun _ e => s.lifted_injective L hi (e.trans end_at.symm)⟩
  · rintro ⟨u,rfl,_⟩
    exact ⟨_,(s.lifted_type L u).symm⟩

/-- A change of root along the orbit can be realized in the same tree. -/
theorem move_root (v : V) (g : Paper7.Arrays.Example.Γ n) : ∃ u, L.atRoot u = g • L.atRoot v := by
  obtain ⟨w,rfl⟩ := as_word g
  exact ⟨walk L.next w v,by rw [map_walk L.acts,smul_word]⟩

end Fine.Geodesic.Lift

namespace InputsBelow

def input (x : X n) : Fin n ≃ ↥(star x).inc :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,Star.sizeIn])

def route (x : X n) : (h : ℕ) → (Fin h → Fin n) → List (Palette n)
  | 0, _ => []
  | h+1, q =>
    let i := (input x (q 0)).val
    route (turn i x) h (Fin.tail q) ++ [i]

theorem route_path (x : X n) (h : ℕ) (q : Fin h → Fin n) :
    (route x h q).length = h ∧ Path turn x (route x h q) ∧
      ∀ i, (route x h q).getLast? = some i → i ∈ (star x).inc := by
  induction h generalizing x with
  | zero => exact ⟨rfl,⟨trivial,by simp [route]⟩,by simp [route]⟩
  | succ h ih =>
    let i := (input x (q 0)).val
    have hi : i ∈ (star x).inc := (input x (q 0)).property
    obtain ⟨len,pa,last⟩ := ih (turn i x) (Fin.tail q)
    change (route (turn i x) h (Fin.tail q) ++ [i]).length = _ ∧ _
    rw [List.length_append,len]
    rw [route]
    refine ⟨rfl,⟨(live_append _ _ _).mpr ⟨pa.1,trivial,active.mpr (.inl hi)⟩,
      pa.2.append (by simp) ?_⟩,?_⟩
    · simp only [List.head?_cons]
      intro a ha b hb
      have eb : b = i := (Option.some.inj hb).symm
      subst b
      exact fun e => (star _).unique (last _ ha) (e.symm ▸ (linked' _ _).mp hi)
    · simp

theorem route_inj (x : X n) (h : ℕ) : Injective (route x h) := by
  induction h generalizing x with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ h ih =>
    intro a b e
    rw [route,route] at e
    obtain ⟨paths,letters⟩ := List.append_inj' e rfl
    have first := (input x).injective (Subtype.ext (List.cons.inj letters).1)
    rw [first] at paths
    have tails := ih _ paths
    exact funext (Fin.cases first (fun i => congrFun tails i))

theorem route_iff (x : X n) (h : ℕ) (y : X n) :
    InputsBelow h x y ↔ ∃ q : Fin h → Fin n, walk turn (route x h q) x = y := by
  induction h generalizing x with
  | zero => exact ⟨fun e => ⟨Fin.elim0,e⟩,fun ⟨_,e⟩ => e⟩
  | succ h ih =>
    constructor
    · rintro ⟨i,hi,hy⟩
      obtain ⟨q,hq⟩ := (ih _).mp hy
      obtain ⟨b,hb⟩ := (input x).surjective ⟨i,hi⟩
      refine ⟨Fin.cons b q,?_⟩
      rw [route,Fin.cons_zero,hb,Fin.tail_cons,walk_append]
      exact hq
    · rintro ⟨q,e⟩
      refine ⟨_,(input x (q 0)).property,(ih _).mpr ⟨Fin.tail q,?_⟩⟩
      rw [route,walk_append] at e
      exact e

/-- The very same physical center realizes all predecessor types at this
depth. There are n^h distinct addresses and distinct physical endpoints. -/
theorem physical (L : Lift n V) (unique : L.Unique) (v : V) (h : ℕ) :
    ∃ a : (Fin h → Fin n) → V, Injective a ∧
      Fintype.card (Fin h → Fin n) = n ^ h ∧
      (∀ q, ∃ w : List (Palette n), w.length = h ∧ Path turn (L.atRoot v) w ∧
        walk L.next w v = a q) ∧
      ∀ y, InputsBelow h (L.atRoot v) y ↔ ∃ q, L.atRoot (a q) = y := by
  refine ⟨fun q => walk L.next (route (L.atRoot v) h q) v,?_,by simp,?_,?_⟩
  · intro a b e
    exact route_inj _ _ (unique _ _ _ (route_path _ h a).2.1 (route_path _ h b).2.1 e)
  · intro q
    exact ⟨_,(route_path _ h q).1,(route_path _ h q).2.1,rfl⟩
  · intro y
    simp only [map_walk L.acts,route_iff]

end InputsBelow

namespace Meetings
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t)

def physicalPath (z : Ω) : ℕ → Vertex (M.vertex 0 z)
  | 0 => origin _
  | k+1 => go (t (M.vertex k z)) (physicalPath z k)

theorem physical_type (z : Ω) (k : ℕ) : read (M.physicalPath z k) = M.vertex k z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [physicalPath,go_type,ih,M.step]

/-- Lemma 5. All arrows of a realization lie on a single simple directed path.
Each incoming color lifts at that same meeting, including the previous arrow. -/
theorem physical_path [NeZero n] (P : Propagation p g t d) (z : Ω) :
    Injective (M.physicalPath z) ∧
      ∀ k, (M.physicalPath z k).val.length = k ∧
        (∀ b, read (go (M.enumerate k z b).val (M.physicalPath z (k+1))) =
          M.vertex k (M.move k b z)) ∧
        go (M.enumerate k z 1).val (M.physicalPath z (k+1)) = M.physicalPath z k := by
  have len (k) : (M.physicalPath z k).val.length = k ∧
      ∀ i, (M.physicalPath z k).val.head? = some i → i ∈ (star (M.vertex k z)).inc := by
    induction k with
    | zero => simp [physicalPath,origin]
    | succ k ih =>
      have out := P.outgoing (M.vertex k z)
      have ne : (M.physicalPath z k).val.head? ≠ some (t (M.vertex k z)) :=
        fun e => (star _).unique (ih.2 _ e) out
      have live : (star (read (M.physicalPath z k))).has (t (M.vertex k z)) :=
        by rw [M.physical_type]; exact .inr out
      have eq : (M.physicalPath z (k+1)).val =
          t (M.vertex k z) :: (M.physicalPath z k).val := by
        rw [physicalPath,go,dite_eq_left live]
        exact ite_eq_right ne
      rw [eq,List.length_cons,ih.1]
      exact ⟨rfl,fun i e => Option.some.inj e ▸ (by rw [← M.step]; exact (linked _ _).mp out)⟩
  refine ⟨fun a b e => (len a).1.symm.trans
    ((congrArg (fun v => v.val.length) e).trans (len b).1),fun k => ⟨(len k).1,?_,?_⟩⟩
  · intro b
    rw [go_type,M.physical_type,M.enumerate_apply,M.preceding]
  · rw [M.enumerate_apply,M.identity,physicalPath,go_back]

end Meetings
end Paper7.TreeGame
