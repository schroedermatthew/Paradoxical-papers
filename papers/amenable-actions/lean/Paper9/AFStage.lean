import Paper9.AFMinimal

/-! Two distinguished edges per cycle. Ordinary edges never change.
If an old marked edge loses its status, all the other edges of that
old cycle become permanent immediately. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}

variable {b : Base R} {q : X}

structure Stage (b : Base R) (q : X) where
  k : ℕ
  T : X ≃ₜ X
  M : Set X
  D : Set X
  mark : Mark (b.rel k) M
  spare : Mark (b.rel k) D
  dis : Disjoint M D
  point : q ∈ M
  move : ∀ x, b.rel k x (T x)
  cycle : Cycle (b.rel k) univ T

def Stage.free (s : Stage b q) := s.M ∪ s.D

theorem Stage.cl (s : Stage b q) : IsClopen s.free := s.mark.cl.union s.spare.cl

structure Step (s t : Stage b q) : Prop where
  lt : s.k < t.k
  sub : t.M ⊆ s.M
  fix : ∀ x ∈ t.M, t.T x = s.T x
  keep : ∀ x ∉ s.free, t.T x = s.T x ∧ x ∉ t.free
  drop : ∀ a ∈ s.M, a ∉ t.M → ∀ z, b.rel s.k a z → z ≠ a → t.T z = s.T z ∧ z ∉ t.free

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [PerfectSpace X]

theorem start (b : Base R) (q : X) : Nonempty (Stage b q) := by
  obtain ⟨k,_,A,B,_,a,g,_,qa,_,_,_,d,_,_⟩ := b.three isOpen_univ (mem_univ q) 0
  obtain ⟨T,h⟩ := tour (b.t k) a g d isClopen_univ (subset_univ _) (subset_univ _)
  exact ⟨⟨k,T,A,B,a,g,d,qa,h.move,h.cycle⟩⟩

theorem next (s : Stage b q) {V : Set X} (ou : IsOpen U) (qu : q ∈ U)
    (ov : IsOpen V) (tv : s.T q ∈ V) :
    ∃ t : Stage b q, Step s t ∧ t.free ⊆ U ∧ MapsTo t.T t.free V := by
  let W := s.M ∩ (U ∩ s.T ⁻¹' V)
  have ow : IsOpen W := s.mark.cl.2.inter (ou.inter (ov.preimage s.T.continuous))
  obtain ⟨m,le,A,B,C,a,g,c,qa,aw,bw,cw,dab,dac,dbc⟩ :=
    b.three ow (show q ∈ W from ⟨s.point,qu,tv⟩) (s.k+1)
  let R₀ := b.rel s.k
  let D := (s.D ∩ sat R₀ A) ∪ (s.M \ sat R₀ A)
  have md : Mark R₀ D := switch (b.t _) s.mark s.spare a.cl
  have included {x} (hx : x ∈ W) (hn : x ∉ A) : x ∈ D := by
    refine .inr ⟨hx.1,?_⟩
    rintro ⟨z,hz,r⟩
    exact hn ((s.mark.thin hx.1 (aw hz).1 r).symm ▸ hz)
  have bd : B ⊆ D := fun _ h => included (bw h) (disjoint_right.mp dab h)
  have cd : C ⊆ D := fun _ h => included (cw h) (disjoint_right.mp dac h)
  obtain ⟨F,hf⟩ := tour (b.t m) g c dbc md.cl bd cd
  have mono := b.mono (Nat.le_of_succ_le le)
  have mm (z) := (b.t m).equiv.trans (hf.move z) (mono _ _ (s.move (F z)))
  have cy := splice (b.t s.k) (b.t m) mono s.move s.cycle md hf
  let t : Stage b q := ⟨m,F.trans s.T,A,B,a,g,dab,qa,mm,cy⟩
  have fix (x) (hx : x ∈ A) : t.T x = s.T x := by
    have hn : x ∉ D := by
      rintro (h|h)
      · exact disjoint_left.mp s.dis (aw hx).1 h.1
      · exact h.2 (sat_self (b.t _) hx)
    exact congrArg s.T (hf.out _ hn)
  have keep (x) (hx : x ∉ s.free) : t.T x = s.T x ∧ x ∉ t.free := by
    have hn : x ∉ D := fun h => h.elim (fun k => hx (.inr k.1)) (fun k => hx (.inl k.1))
    exact ⟨congrArg s.T (hf.out _ hn),fun h => h.elim
      (fun k => hx (.inl (aw k).1)) (fun k => hx (.inl (bw k).1))⟩
  refine ⟨t,⟨le,fun _ h => (aw h).1,fix,keep,?_⟩,?_,?_⟩
  · intro x hx hn z r ne
    have nz : z ∉ s.M := fun h => ne (s.mark.thin hx h r).symm
    have nd : z ∉ D := by
      rintro (⟨_,w,hw,rw⟩|h)
      · exact hn ((s.mark.thin hx (aw hw).1 ((b.t _).equiv.trans r rw)).symm ▸ hw)
      · exact nz h.1
    exact ⟨congrArg s.T (hf.out _ nd),fun h => h.elim (fun k => nz (aw k).1)
      (fun k => nz (bw k).1)⟩
  · rintro x (h|h)
    · exact (aw h).2.1
    · exact (bw h).2.1
  · rintro x (h|h)
    · rw [fix x h]; exact (aw h).2.2
    · exact (cw (hf.step _ h)).2.2

end Paper9.AF
