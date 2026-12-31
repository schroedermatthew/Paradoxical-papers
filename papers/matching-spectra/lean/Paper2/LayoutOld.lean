import Paper2.LayoutSeed
import Paper2.LayoutJoin
import Paper2.OldRestriction

/-! Both original forests survive in the same graph. The embedding
of the zero-stream slice sees every incident name at a source. -/
noncomputable section
open Classical
namespace Paper2.Layout
open Rooted.Rows CompletionColors

variable {d t m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (n : Fin (d-1) → ℕ) (g : Fin t → ℕ)
local notation "W" => Sum.elim n g
local notation "L" => layered W hd hm
local notation "T" => terminal W hd hm
local notation "B" => Base hd hm n g
local notation "V" => Space hd hm n g
local notation "BaseG" => baseGraph hd hm n g
local notation "r" => site hd hm n g

def includeBase (b : Bool) (x : B) : V :=
  if b then Sum.inl x else Sum.inr (Sum.inl x)

variable {H : Graph (Space hd hm n g) (Name d g)}
  (J : Joined (baseGraph hd hm n g) (site hd hm n g) H)
include J

theorem included (b : Bool) (x : B) (i : Fin (d+1)) :
    includeBase hd hm n g b x ∈ H.active (orig i) ↔ x.1 ∈ (L).graph.active i := by
  rw [J.old]
  cases b <;> rfl

theorem turn_base (b : Bool) (x : B) (i : Fin (d+1)) :
    H.turn (orig i) (includeBase hd hm n g b x) =
      includeBase hd hm n g b ((L).graph.turn i x.1,x.2) := by
  rw [J.turn]
  cases b <;> rfl

theorem old_only (x : V) (hx : r x = .old) (a : Name d g) (ha : x ∈ H.active a) :
    ∃ i, x ∈ (BaseG).active i ∧ orig i = a := by
  rcases a with (i | b) | a
  · change x ∈ H.active (orig i) at ha
    rw [J.old] at ha
    exact ⟨i,ha,rfl⟩
  · change x ∈ H.active (mid b) at ha
    rw [J.center] at ha
    simp [fiber,hx] at ha
  · rw [J.maps] at ha
    exact False.elim (ha.elim (fun h => ((sides a _).1 h).1 hx) (fun h => ((sides a _).2 h).1 hx))

omit J in
private theorem full_borel {C A : Type} [Finite C] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (D : Rooted.Rules C A d) :
    BorelSpace D.Full := inferInstance

theorem old_bound (S : AddSubmonoid ℕ) (ht : ∀ k, StarTable d m k W → k ∈ S)
    (A : Set V) (hA : A = H.left ∨ A = H.leftᶜ) : H.borelCoverage A ⊆ (S : Set ℕ) := by
  let f (b) (x : (L).rules.Full) := includeBase hd hm n g b (x,fun _ => false)
  obtain ⟨b,hb⟩ : ∃ b, ∀ x, f b x ∈ A ↔ x ∈ (L).graph.left := by
    rcases hA with rfl | rfl
    · rw [J.left]
      exact ⟨false,fun _ => Iff.rfl⟩
    · rw [J.left]
      exact ⟨true,fun x => not_not⟩
  have hf : Measurable (f b) := by
    have h : Measurable (fun x : (L).rules.Full => (x,fun _ : ℕ => false)) :=
      measurable_id.prodMk measurable_const
    cases b
    · exact measurable_inr.comp (measurable_inl.comp h)
    · exact measurable_inl.comp h
  let e : Fin (d+1) ↪ Name d g := ⟨orig,fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  have hs (x) (hx : x ∈ (L).graph.left) (j) (hj : f b x ∈ H.active j) :
      ∃ i, x ∈ (L).graph.active i ∧ e i = j := by
    have hn : x ∉ T := fun h => terminal_right W hd hm h hx
    have hr : r (f b x) = .old := by
      cases b
      · exact site_old₁ hd hm n g _ hn
      · exact site_old₀ hd hm n g _ hn
    obtain ⟨i,hi,he⟩ := old_only hd hm n g J _ hr j hj
    exact ⟨i,(included hd hm n g J b (x,fun _ => false) i).mp (by rw [J.old]; exact hi),he⟩
  have : BorelSpace (L).rules.Full := full_borel _
  have sub := Graph.restrict_borel_coverage (G := (L).graph) (H := H) (f b) hf e
    (fun x i h => (included hd hm n g J b (x,fun _ => false) i).mpr h)
    (fun x i _ => (turn_base hd hm n g J b (x,fun _ => false) i).symm) hb hs
  intro k hk
  obtain ⟨v,hv,hb⟩ := sub hk
  exact ht k (obstruction W hd hm hv hb).some


theorem reach_aux (x : V) : ∃ y, H.graph.Reachable x y ∧ ∃ a, r y = .aux a := by
  have go (b) (z : B) :
      ∃ y, H.graph.Reachable (includeBase hd hm n g b z) y ∧ ∃ a, r y = .aux a := by
    obtain ⟨u,hu,hzu⟩ := reach W hd hm z.1
    let f (v : (L).rules.Full) := includeBase hd hm n g b (v,z.2)
    have path (u : (L).rules.Full) (hp : (L).graph.graph.Reachable z.1 u) :
        H.graph.Reachable (f z.1) (f u) := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hp
      induction hp with
      | refl => exact .rfl
      | @tail a c _ he ih =>
        obtain ⟨i,hi,rfl⟩ := he
        exact ih.trans (show H.graph.Adj (f a) _ from
          ⟨orig i,(included hd hm n g J b (a,z.2) i).mpr hi,turn_base hd hm n g J b _ i⟩).reachable
    let e := endCell hd hm n g (u,z.2) hu
    have ht : ∃ j : Map d g, f u ∈ H.active (.inr j) ∧ ∃ a, r (H.turn (.inr j) (f u)) = .aux a := by
      cases b
      · have hh : f u ∈ dst r (.terminal₁ e) := site₁ hd hm n g _ hu
        refine ⟨.terminal₁ e,by rw [J.maps]; exact Or.inr hh,.r₀ e,?_⟩
        rw [← J.move] at hh
        obtain ⟨v,hv,ev⟩ := hh
        rw [← ev,H.invol]
        exact hv
      · have hh : f u ∈ src r (.terminal₀ e) := site₀ hd hm n g _ hu
        refine ⟨.terminal₀ e,by rw [J.maps]; exact Or.inl hh,.r₁ e,?_⟩
        change H.turn (.inr (.terminal₀ e)) (f u) ∈ dst r (.terminal₀ e)
        rw [← J.move]
        exact ⟨_,hh,rfl⟩
    obtain ⟨j,hj,h⟩ := ht
    exact ⟨_,(path u hzu).trans
      (show H.graph.Adj (f u) (H.turn (.inr j) (f u)) from ⟨_,hj,rfl⟩).reachable,h⟩
  rcases x with x | x | x
  · exact go true x
  · exact go false x
  · exact ⟨_,.rfl,x.1,rfl⟩

end Paper2.Layout
