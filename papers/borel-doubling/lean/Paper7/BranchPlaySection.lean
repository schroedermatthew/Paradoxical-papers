import Paper7.BranchPlay
import Paper7.BranchColor

/-! # Paper 7, §13.2. Unconditional application to an arbitrary Borel complete section

For a complete section with no prescribed compression use the identically
zero field, as for the stationary map. Its two neutral strategies are
constant. This also tests a whole terminal level without any hypothesis
about vanishing scores.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set
namespace Paper7.TreeGame.Garden

variable {n : ℕ} [NeZero n] {A : Set (X n)}

/-- The same bound works for all pieces, for every opposing play on the
reserved edge, and for every legal alternating coloring. -/
theorem section_pieces (hn : 2 ≤ n) (ha : MeasurableSet A) (h : Complete turn A) :
    ∃ K : ℕ, ∀ (P : Coloring n) (U : Set (List (Fin (2*n)))), Leaves U →
      ∀ D : ℕ, (∀ u ∈ U, u.length ≤ D) →
      ∃ f : Stream → Stream, Causal f ∧ ∀ a, let z := head 0 a (f a)
        ∀ u ∈ U, P.Legal z 0 0 u ∧ h.dist (P.walk z 0 u) ≤ K+1 := by
  let p : EdgeField n := fun _ _ => 0
  have neutral : Neutral p := fun _ =>
    ⟨⟨fun _ _ => 0,fun _ => le_rfl⟩,⟨fun _ _ => 0,fun _ => le_rfl⟩⟩
  have hd : ∀ x, 0 ≤ div p x := by intro x; simp [div,p]
  obtain ⟨K,g⟩ := distance_bound hn p (fun _ => measurable_const) neutral hd
    ⟨0,fun _ _ => le_rfl⟩ h.dist
    (h.measurable ha (fun i => (continuous_turn i).measurable)) h.distance
  refine ⟨K,fun P U pref D bound => ?_⟩
  obtain ⟨f,hf,he⟩ := piece_of_inside P p hd h.dist h.distance K g U pref D bound
  exact ⟨f,hf,fun a => (he a).2 rfl⟩

/-- For each finite depth l, all (2n)^l distinct terminal types reachable
in l moves can simultaneously be placed within K+1 moves of A. -/
theorem full_level (hn : 2 ≤ n) (ha : MeasurableSet A) (h : Complete turn A) :
    ∃ K : ℕ, ∀ l : ℕ, ∃ f : Stream → Stream, Causal f ∧ ∀ a, let z := head 0 a (f a)
      ∃ B : Finset (X n), B.card = (2*n)^l ∧
        ∀ y ∈ B, (∃ v : List (Palette n), v.length = l ∧ v.foldr turn z = y) ∧
          ∃ w : List (Palette n), w.length ≤ K+1 ∧ w.foldr turn y ∈ A := by
  classical
  obtain ⟨K,hK⟩ := section_pieces hn ha h
  obtain ⟨P⟩ := coloring hn
  refine ⟨K,fun l => ?_⟩
  let U := Finset.univ.image (List.ofFn : (Fin l → Fin (2*n)) → List (Fin (2*n)))
  have len : ∀ u ∈ U, u.length = l := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact List.length_ofFn
  have pref : Leaves (U : Set (List (Fin (2*n)))) :=
    fun u hu v hv e => e.eq_of_length ((len u hu).trans (len v hv).symm)
  obtain ⟨f,hf,he⟩ := hK P U pref l (fun u hu => (len u hu).le)
  refine ⟨f,hf,fun a => ?_⟩
  obtain ⟨B,hB,src,route⟩ := P.terminal_count (head 0 a (f a)) U l
    (fun u hu => (he a u hu).1) len
  refine ⟨B,?_,fun y hy => ⟨route y hy,?_⟩⟩
  · rw [hB]
    unfold U
    rw [Finset.card_image_of_injective _ List.ofFn_injective,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  · obtain ⟨u,hu,rfl⟩ := src y hy
    obtain ⟨w,hw,hA⟩ := h.shortest (P.walk (head 0 a (f a)) 0 u)
    exact ⟨w,hw.trans_le (he a u hu).2,hA⟩

end Paper7.TreeGame.Garden
