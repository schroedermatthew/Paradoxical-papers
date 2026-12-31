import Paper7.BandWalk
import Paper7.NetworkMeasurable
import Paper7.PortStar

/-! # Paper 7, §§12.2–12.3. A stationary law on completed interiors

Use normalized interval lengths. The cyclic offset makes each fixed
color available once per slot as the offset varies. Every change of
root acts by translations on countably many pieces. Complete the
exterior plays simultaneously before choosing a root. -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Paper2.EdgeGame Classical Function Set MeasureTheory
namespace Paper7.TreeGame.Port.Templates
variable {n : ℕ} (P : Templates n)

theorem exterior (hn : 2 ≤ n) {x : Ω n} {i : Palette n} (h : ¬P.inner x i) :
    i ∈ (P.label x).out := by
  have a : (P.label x).has i := by_contra fun e => h (.inr e)
  apply a.resolve_left
  intro hi
  obtain ⟨b,j,hj,rfl⟩ := (P.inc _ _ _).mp hi
  obtain ⟨y,hy,_⟩ := P.link_child hn x b j hj
  exact h (.inl ⟨y,.inl hy⟩)

theorem through (hn : 2 ≤ n) (x : Ω n) (i : Palette n)
    (h : 0 < heightLabel (word x)) : P.inner x i := by
  by_contra bad
  obtain ⟨j,hj,rfl⟩ := P.full _ _ h _ (P.exterior hn bad)
  obtain ⟨y,hy,_⟩ := P.link_parent hn x j hj
  exact bad (.inl ⟨y,.inr hy⟩)

theorem reserved (x : Ω n) (h : heightLabel (word x) = 0) : ¬P.inner x 0 := by
  rintro (⟨y,hy⟩|bad)
  · rcases hy with ⟨b,j,k,_,_,_,a,_⟩|⟨b,j,k,_,_,_,a,_⟩ <;>
      exact Fin.succ_ne_zero _ a.symm
  · exact bad (.inr (P.reserve _ _ h))

def child (x : Ω n) (b : Bool) := (P.input b 0 (off x)).succ

theorem descend (hn : 2 ≤ n) (x : Ω n) (b : Bool) :
    P.inner x (P.child x b) ∧ word (P.go (P.child x b) x) = b :: word x := by
  obtain ⟨y,hy,hz⟩ := P.link_child hn x b 0 (m_pos hn b)
  have a : P.Adj (P.child x b) x y := .inl hy
  exact ⟨.inl ⟨_,a⟩,by rw [P.via a,hz]⟩

variable [NeZero n]

theorem realize (hn : 2 ≤ n) (τ : Palette n → Second ℕ) :
    ∃ μ : Measure (Ω n), IsProbabilityMeasure μ ∧
      ∃ A : Samples n τ P.parent (Ω n) μ, ∀ x b,
        A.child x b ∈ (star (A.pt x)).inc := by
  obtain ⟨μ,hm,hp⟩ := P.stationary hn
  obtain ⟨z,mz,hs,step,port⟩ := Network.joined_measurable P.label P.go
    (fun x i => ∃ y, P.Adj i x y) P.meas_label P.go_meas
    (fun i => (Bundle.graph _ (P.meas_adj i) (fun _ _ _ h k => Adj.unique h k)).1)
    (fun x i h => by
      have a := (P.travel i x).resolve_right fun e => e.1 h
      exact ⟨⟨_,a.symm⟩,P.inverse i x,a.opposite⟩)
    (fun i => againstFirst (τ i)) (fun i => causal_second _)
  have proj (x i) (h : P.inner x i) : z (P.go i x) = turn i (z x) := by
    rcases P.travel i x with a|a
    · exact (step _ _ ⟨_,a⟩).symm
    · rw [a.2,absent (by rw [hs]; exact h.resolve_left a.1)]
  have prev (x) (h : word x ≠ []) : ∃ c, word (P.go c x) = (word x).tail ∧
      z (P.go c x) = P.parent (z x) := by
    obtain ⟨j,hj,he⟩ := P.read _ _ _ h (hs x)
    obtain ⟨y,hy,eq⟩ := P.link_parent hn x j hj
    have ha : P.Adj (P.output j (off x)).succ x y := .inr hy
    exact ⟨_,by rw [P.via ha,eq],(proj _ _ (.inl ⟨_,ha⟩)).trans he⟩
  have gate (x i) (h : ¬P.inner x i) : i ∈ (star (z x)).out ∧
      ∃ a, head i a (againstFirst (τ i) a) = turn i (z x) := by
    have ho := P.exterior hn h
    obtain ⟨a,ha⟩ := port x i (.inr ho) (fun e => h (.inl e))
    have hr : (P.label x).role i = false := decide_eq_false fun e => (P.label x).unique e ho
    rw [hr] at ha
    exact ⟨by rw [hs];exact ho,a,by rw [← ha];simp [atEnd,invol i _]⟩
  refine ⟨μ,hm,⟨z,mz,word,P.go,hp,P.inner,P.inner_meas,
    fun _ _ => P.closed,proj,fun _ _ => P.stay,P.through hn,P.lip,
    P.child,fun x b => (P.descend hn x b).1,fun x b => (P.descend hn x b).2,
    prev,fun x h => ⟨0,P.reserved x h⟩,gate⟩,?_⟩
  intro x b
  change P.child x b ∈ (star (z x)).inc
  rw [hs]
  exact (P.inc _ _ _).mpr ⟨b,0,m_pos hn b,rfl⟩

end Paper7.TreeGame.Port.Templates

namespace Paper7.TreeGame
open scoped Port
theorem stationary_interiors {n : ℕ} [NeZero n] (hn : 2 ≤ n) : StationaryInteriors n := by
  intro τ
  obtain ⟨P⟩ := Port.templates hn
  obtain ⟨μ,hμ,A,_⟩ := P.realize hn τ
  exact ⟨P.parent,P.cont,P.moves,Port.Ω n,inferInstance,μ,hμ,⟨A⟩⟩
end Paper7.TreeGame
