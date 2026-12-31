import Paper2.TowerVisits

/-! An exhaustion by permanent transitions. -/
noncomputable section
namespace Paper2.Towers
open Relation TopologicalSpace Classical

variable {X Q : Type*} [MetricSpace X] [ZeroDimensionalSpace X]
  {μ : Set X → Q}

/-- It suffices to be able to keep any prescribed nonempty clopen
part of the current bases as the next bases. -/
def CanReduce (μ : Set X → Q) : Prop :=
  ∀ s : Stage μ, ∀ R : Set X, IsClopen R → R.Nonempty → R ⊆ s.B →
    ∃ t : Stage μ, t.Extends s ∧ t.B = R

def Small (R : Set X) (ε : ℝ) := ∀ x ∈ R, ∀ y ∈ R, dist x y < ε

theorem shrink (h : CanReduce μ) (s : Stage μ)
    (U : Set X) (hu : IsOpen U) (hn : U.Nonempty) (ε : ℝ) (he : 0 < ε) :
    ∃ t : Stage μ, t.Extends s ∧ Small t.B ε ∧
      ∀ x, ∃ y ∈ U, Link t.F t.B x y := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨b,hb,hxb⟩ := s.reach x
  have hsat : b ∈ s.sat U := ⟨x,hx,.symm _ _ hxb⟩
  obtain ⟨R,hr,hbr,hr'⟩ := exists_isClopen_mem_of_isOpen
    ((s.cl.2.inter (s.sat_open hu)).inter (show IsOpen (Metric.ball b (ε/2)) from Metric.isOpen_ball))
    ⟨⟨hb,hsat⟩,Metric.mem_ball_self (half_pos he)⟩
  obtain ⟨t,ht,htb⟩ := h s R hr ⟨b,hbr⟩ (fun _ hx => (hr' hx).1.1)
  refine ⟨t,ht,?_,?_⟩
  · rw [htb]
    intro a ha c hc
    have h₁ := Metric.mem_ball.mp (hr' ha).2
    have h₂ := Metric.mem_ball.mp (hr' hc).2
    linarith [dist_triangle a b c,dist_comm c b]
  · intro a
    obtain ⟨c,hc,hac⟩ := t.reach a
    rw [htb] at hc
    obtain ⟨y,hy,hcy⟩ := (hr' hc).1.2
    exact ⟨y,hy,.trans _ _ _ hac (ht.link hcy)⟩

theorem advance (h : CanReduce μ) (s : Stage μ)
    (U : Set X) (hu : IsOpen U) (hn : U.Nonempty) (ε : ℝ) (he : 0 < ε) :
    ∃ u : Stage μ, u.Extends s ∧ Small u.B ε ∧ Small u.top ε ∧
      ∀ x, ∃ y ∈ U, Link u.F u.B x y := by
  obtain ⟨t,ht,hb,hv⟩ := shrink h s U hu hn ε he
  obtain ⟨v,hv',htop,_⟩ := shrink h t.reverse U hu hn ε he
  have hg : v.reverse.Extends t := by simpa using hv'.reverse
  refine ⟨v.reverse,hg.trans ht,fun _ hx _ hy => hb _ (hg.1 hx) _ (hg.1 hy),?_,?_⟩
  · rwa [Stage.reverse_top]
  · intro x
    obtain ⟨y,hy,p⟩ := hv x
    exact ⟨y,hy,hg.link p⟩

theorem minimal [Nonempty X] [CompactSpace X] (h : CanReduce μ) :
    ∃ L : X ≃ₜ X, (∀ U, IsClopen U → μ (L '' U) = μ U) ∧
      ∀ x, Dense {y | EqvGen (fun a b => L a = b) x y} := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let D := {C : Clopens X // (C : Set X).Nonempty}
  have : Nonempty D := ⟨⟨⊤,Set.univ_nonempty⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat D
  choose next hn hb ht hv using fun (s : Stage μ) (n : ℕ) =>
    advance h s _ (e n).val.isClopen.2 (e n).property (1 / (n+1 : ℝ)) (by positivity)
  let a : ℕ → Stage μ := Nat.rec (Stage.start μ) (fun n s => next s n)
  have ha (n m : ℕ) (hle : n ≤ m) : (a m).Extends (a n) := by
    induction hle with
    | refl => exact (a n).extends_refl
    | @step m _ ih => exact (hn (a m) m).trans ih
  let seq : TowerSequence X := {
    stage := fun n => (a n).F
    bases := fun n => (a n).B
    tops := fun n => (a n).top
    closes := fun n => Set.image_preimage_eq _ (a n).F.surjective
    fixed := fun n m hnm => (ha n m hnm).2
    small := by
      intro ε hε
      obtain ⟨n,hne⟩ := exists_nat_one_div_lt hε
      exact ⟨n+1,fun _ hx _ hy => (ht (a n) n _ hx _ hy).trans hne,
        fun _ hx _ hy => (hb (a n) n _ hx _ hy).trans hne⟩
    visits := by
      intro x y ε hε
      obtain ⟨U,hu,hy,hs⟩ := exists_isClopen_mem_of_isOpen Metric.isOpen_ball
        (Metric.mem_ball_self hε : y ∈ Metric.ball y ε)
      obtain ⟨n,hen⟩ := he ⟨⟨U,hu⟩,y,hy⟩
      obtain ⟨z,hz,p⟩ := hv (a n) n x
      rw [hen] at hz
      exact ⟨n+1,z,Metric.mem_ball.mp (hs hz),p⟩
  }
  exact seq.minimal_limit μ (fun n => (a n).pres)

end Paper2.Towers
