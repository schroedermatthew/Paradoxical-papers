import Paper7.AutoTraversal

/-!
# Paper 7, §9.1. Word and graph distance bounds

Remove identity padding on paths, or include a finite move family in its
symmetric closure. Discarding a loop costs no graph edges. Each remaining
letter adds a single undirected edge to an actual walk.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {G X I J : Type} [Group G] [MulAction G X]

def strip : List (Letter (Option I)) → List (Letter I)
  | [] => []
  | (_,none) :: w => strip w
  | (b,some i) :: w => (b,i) :: strip w

theorem strip_length (w : List (Letter (Option I))) : (strip w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    obtain ⟨b,(_|i)⟩ := e
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem read_strip (s : I → G) (w : List (Letter (Option I))) (x : X) :
    read (moves s) (strip w) x = read (moves (pad s)) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨(_|_),(_|i)⟩ := e <;> simp [strip,read,act,pad,moves,ih]

def renameWord (e : I → J) (w : List (Letter I)) : List (Letter J) :=
  w.map fun p => (p.1,e p.2)

theorem read_rename (s : I → G) (t : J → G) (e : I → J) (he : ∀ i, t (e i) = s i)
    (w : List (Letter I)) (x : X) :
    read (moves t) (renameWord e w) x = read (moves s) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rw [renameWord,List.map_cons,read,read]
    have h : act (moves t) (p.1,e p.2) x = act (moves s) p x := by simp [act,moves,he]
    rw [h]
    exact ih _

/-- Zero or one genuine edge per letter, including fixed points of moves. -/
theorem letter_walk (s : I → G) (e : Letter I) (x : X) :
    x = act (moves s) e x ∨ (orbitGraph s).Adj x (act (moves s) e x) := by
  refine or_iff_not_imp_left.mpr fun hn => ⟨hn,e.2,?_⟩
  obtain ⟨(_|_),i⟩ := e
  · exact Or.inr ((moves s i).apply_symm_apply x)
  · exact Or.inl rfl

theorem word_walk (s : I → G) (w : List (Letter I)) (x : X) :
    ∃ p : (orbitGraph s).Walk x (read (moves s) w x), p.length ≤ w.length := by
  induction w generalizing x with
  | nil => exact ⟨.nil,le_rfl⟩
  | cons e w ih =>
    rw [read,List.length_cons]
    rcases letter_walk s e x with h | h
    · rw [← h]
      obtain ⟨p,hp⟩ := ih x
      exact ⟨p,Nat.le_succ_of_le hp⟩
    · obtain ⟨p,hp⟩ := ih (act (moves s) e x)
      exact ⟨.cons h p,Nat.succ_le_succ hp⟩

variable [TopologicalSpace X] [MeasurableSpace X]

theorem Routed.recode [Countable I] {g : I → X ≃ X} {f : X → X}
    (h : Routed g f) (u : List (Letter I) → List (Letter J)) (g' : J → X ≃ X)
    (hu : ∀ w, (u w).length ≤ w.length)
    (he : ∀ w x, read g' (u w) x = read g w x) : Routed g' f := by
  obtain ⟨w,hw,hl,hr⟩ := h
  exact ⟨u ∘ w,hw.comp u,fun x => (hu _).trans (hl x),fun x => (he _ _).trans (hr x)⟩

theorem Traversal.strip [Countable I] {s : I → G} {F : X ≃ᵐ X}
    (h : Traversal (moves (pad s)) F) : Traversal (moves s) F :=
  ⟨h.1.recode Auto.strip _ strip_length (read_strip s),
    h.2.1.recode Auto.strip _ strip_length (read_strip s), h.2.2⟩

theorem Traversal.rename [Countable I] {s : I → G} {F : X ≃ᵐ X}
    (h : Traversal (moves s) F) (t : J → G) (e : I → J) (he : ∀ i, t (e i) = s i) :
    Traversal (moves t) F := by
  have hlen (w : List (Letter I)) : (renameWord e w).length ≤ w.length := by simp [renameWord]
  exact ⟨h.1.recode (renameWord e) _ hlen (read_rename s t e he),
    h.2.1.recode (renameWord e) _ hlen (read_rename s t e he),h.2.2⟩

theorem Routed.bounded {s : I → G} {f : X → X} (h : Routed (moves s) f) (x : X) :
    (orbitGraph s).Reachable x (f x) ∧ (orbitGraph s).dist x (f x) ≤ 4 := by
  obtain ⟨w,_,hl,hr⟩ := h
  obtain ⟨p,hp⟩ := word_walk s (w x) x
  rw [← hr x]
  exact ⟨⟨p⟩,(SimpleGraph.dist_le p).trans (hp.trans (hl x))⟩

/-- Ordinary pointwise limits of continuous choices for the discrete
topology on words, in both directions. -/
theorem Routed.continuous_limit [ZeroDimensionalSpace X] [TopologicalSpace (List (Letter I))]
    {g : I → X ≃ X} {f : X → X} (h : Routed g f) :
    ∃ w : X → List (Letter I), (∀ x, (w x).length ≤ 4) ∧
      (∀ x, read g (w x) x = f x) ∧ ∃ v : ℕ → X → List (Letter I),
      (∀ n, Continuous (v n)) ∧ ∀ x, Tendsto (fun n => v n x) atTop (nhds (w x)) := by
  obtain ⟨w,hw,hl,hr⟩ := h
  obtain ⟨v,hv,he⟩ := hw.2 inferInstance
  exact ⟨w,hl,hr,v,fun n => (hv n).continuous,
    fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hx => hx.symm)⟩

end Paper7.Auto

