import Paper7.TreeTags
import Paper7.TreeEmbedding
import Paper7.TreeJoint

/-! # Paper 7. The example of Figure 1 and the equality case of §8.3 -/

noncomputable section
open Function Set Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7

section
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

/-- A clopen bijection from kn copies to n copies divides the n copies into
the images of k blocks. A block is carried to another one by changing its
number, which gives finitely many clopen pieces between the parts. -/
theorem ClopenEquiv.divide {k n : ℕ} (h : ClopenEquiv G X (k*n) n) :
    ∃ P : Fin k → Set (X × Fin n), (∀ a, IsClopen (P a)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ a, P a) = univ ∧ ∀ a b, ∃ w : Code G X n n, (range w).Finite ∧
        IsLocallyConstant w ∧ BijOn (dispatch w) (P a) (P b) := by
  obtain ⟨l,_,hl,bl⟩ := h
  let e := Equiv.ofBijective (dispatch l) bl
  have hc : Continuous e.symm := (e.toHomeomorphOfContinuousClosed
    (continuous_dispatch hl) (continuous_dispatch hl).isClosedMap).symm.continuous
  let part : X × Fin n → Fin k := fun q => (finProdFinEquiv.symm (e.symm q).2).1
  have hp : Continuous part := (continuous_of_discreteTopology
    (f := fun t : Fin (k*n) => (finProdFinEquiv.symm t).1)).comp hc.snd
  refine ⟨fun a => part ⁻¹' {a},fun a => (isClopen_discrete _).preimage hp,?_,?_,?_⟩
  · intro a b ne
    rw [Function.onFun,Set.disjoint_left]
    intro q ha hb
    exact ne (ha.symm.trans hb)
  · ext q
    simp
  intro a b
  let shift : X × Fin (k*n) → X × Fin (k*n) :=
    fun p => (p.1,finProdFinEquiv (b,(finProdFinEquiv.symm p.2).2))
  let w : Code G X n n := fun q =>
    ((l (shift (e.symm q))).1 * (l (e.symm q)).1⁻¹,(l (shift (e.symm q))).2)
  have hs : Continuous shift := continuous_fst.prodMk ((continuous_of_discreteTopology
    (f := fun t : Fin (k*n) => finProdFinEquiv (b,(finProdFinEquiv.symm t).2))).comp continuous_snd)
  have hw : IsLocallyConstant w := ((hl.comp_continuous (hs.comp hc)).prodMk
    (hl.comp_continuous hc)).comp fun u => (u.1.1 * u.2.1⁻¹,u.1.2)
  have rule : ∀ p, dispatch w (e p) = e (shift p) := by
    intro p
    change (((l (shift (e.symm (e p)))).1 * (l (e.symm (e p))).1⁻¹) • ((l p).1 • p.1),
      (l (shift (e.symm (e p)))).2) = ((l (shift p)).1 • p.1,(l (shift p)).2)
    rw [e.symm_apply_apply,mul_smul,inv_smul_smul]
  have at_part : ∀ p, part (e p) = (finProdFinEquiv.symm p.2).1 := fun p => by
    change (finProdFinEquiv.symm (e.symm (e p)).2).1 = _
    rw [e.symm_apply_apply]
  refine ⟨w,hw.range_finite,hw,?_,?_,?_⟩
  · intro q _
    obtain ⟨p,rfl⟩ := e.surjective q
    change part (dispatch w (e p)) = b
    rw [rule,at_part]
    simp [shift]
  · intro q hq q' hq' eq
    obtain ⟨p,rfl⟩ := e.surjective q
    obtain ⟨p',rfl⟩ := e.surjective q'
    change part (e p) = a at hq
    change part (e p') = a at hq'
    rw [at_part] at hq hq'
    rw [rule,rule] at eq
    have s := e.injective eq
    have one : (shift p).1 = (shift p').1 := congrArg Prod.fst s
    have two := finProdFinEquiv.injective (congrArg Prod.snd s)
    have index : finProdFinEquiv.symm p.2 = finProdFinEquiv.symm p'.2 :=
      Prod.ext (hq.trans hq'.symm) (Prod.mk.inj two).2
    exact congrArg e (Prod.ext one (finProdFinEquiv.symm.injective index))
  · intro q hq
    obtain ⟨p,rfl⟩ := e.surjective q
    change part (e p) = b at hq
    rw [at_part] at hq
    refine ⟨e (p.1,finProdFinEquiv (a,(finProdFinEquiv.symm p.2).2)),?_,?_⟩
    · change part _ = a
      rw [at_part]
      simp
    rw [rule]
    apply congrArg e
    refine Prod.ext rfl ?_
    change finProdFinEquiv (b,(finProdFinEquiv.symm (finProdFinEquiv (a,_))).2) = p.2
    rw [Equiv.symm_apply_apply,← hq]
    exact finProdFinEquiv.apply_symm_apply p.2

end

namespace TreeGame
variable {n : ℕ}

/-- §8.3. At m = n every positive number k of parts is possible. -/
theorem division_at_threshold (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Fin k → Set (X n × Fin n), (∀ a, IsClopen (P a)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ a, P a) = univ ∧ ∀ a b, ∃ w : Code (Γ n) (X n) n n, (range w).Finite ∧
        IsLocallyConstant w ∧ BijOn (dispatch w) (P a) (P b) :=
  ClopenEquiv.divide ((tree_upper n).above (Nat.le_mul_of_pos_left n hk) le_rfl)

/-- Two stars that agree on an edge occur at its ends in one tree. -/
theorem two_stars [NeZero n] {s t : Star n} {c : Palette n} (h : Opp s c t) :
    ∃ x : X n, star x = s ∧ star (turn c x) = t := by
  have hs : s.has c := h.elim (fun a => .inr a.1) (fun a => .inl a.1)
  obtain ⟨m,hm⟩ := (E n).realize_proposals c (fun _ => ((t,!s.role c),false))
  let u : Paper2.EdgeGame.Play (Palette n → ℕ) := fun r _ => m r
  have root : (D n).star (s.tree c u) = (s,s.role c) :=
    congrArg Prod.fst (s.own c hs u [] (by simp) ⟨trivial,by simp⟩)
  have path : Paper2.Rooted.Path (D n).turn (s.tree c u) [c] := by
    refine ⟨⟨trivial,((D n).turn_ne_iff _ _).mpr ?_⟩,by simp⟩
    change (D n).has ((D n).star (s.tree c u)) c
    rw [root]
    exact hs
  refine ⟨forget (s.tree c u),s.trace c hs u [] ⟨trivial,by simp⟩,?_⟩
  refine (s.trace c hs u [c] path).trans ((s.joint_edge u c []).trans ?_)
  have legal : (t,!s.role c) ∈ (E n).endSet c (!s.role c) := by
    rcases h with a | a
    · rw [show s.role c = false from decide_eq_false fun e => s.unique e a.1]
      exact ⟨a.2,rfl⟩
    · rw [show s.role c = true from decide_eq_true a.1]
      exact ⟨a.2,rfl⟩
  have entry : (E n).entry c (!s.role c) (Paper2.EdgeGame.branch u c) [] =
      ((t,!s.role c),false) := by
    refine hm 0 _ ?_
    cases s.role c <;> simp [Paper2.Rooted.Rules.Kinds.anchor]
  rw [Paper2.Rooted.Rules.Kinds.half,entry]
  exact congrArg Prod.fst (Paper2.Rooted.Rules.accept_legal _ legal)

theorem out_link (x : X n) (c : Palette n) :
    c ∈ range (outList x) ↔ c ∈ range (incList (generator c • x)) := by
  unfold incList outList
  rw [Ranks.range_sorted,Ranks.range_sorted,generator_turn]
  exact linked x c

/-- §3.1. The clopen bijection of the paper, with ranks counted from zero. -/
def rankMap (n : ℕ) : X n × Fin (n+1) → X n × Fin n :=
  dispatch (Ranks.tag generator (Ranks.rule generator outList incList out_link))

theorem rankMap_bijective (n : ℕ) : Bijective (rankMap n) :=
  Ranks.rank_bijection generator outList incList out_link

private theorem second (s : Finset (Palette 2)) (h : s.card = 3) (e : s = {0,5,8}) :
    s.orderEmbOfFin h 1 = 5 := by
  subst e
  have t : ({0,5,8} : Finset (Palette 2)).sort = [0,5,8] := by
    rw [Finset.sort_insert (a := (0 : Palette 2)) (s := {5,8}) (r := (· ≤ ·)) (by decide) (by decide),
      Finset.sort_insert (a := (5 : Palette 2)) (s := {8}) (r := (· ≤ ·)) (by decide) (by decide),
      Finset.sort_singleton]
  simp only [Finset.orderEmbOfFin_apply,t]
  rfl

private theorem first (s : Finset (Palette 2)) (h : s.card = 2) (e : s = {5,7}) :
    s.orderEmbOfFin h 0 = 5 := by
  subst e
  have t : ({5,7} : Finset (Palette 2)).sort = [5,7] := by
    rw [Finset.sort_insert (a := (5 : Palette 2)) (s := {7}) (r := (· ≤ ·)) (by decide) (by decide),
      Finset.sort_singleton]
  simp only [Finset.orderEmbOfFin_apply,t]
  rfl

/-- Figure 1, with colors and ranks counted from zero. The left vertex has the
outgoing colors 0, 5 and 8, the right one the incoming colors 5 and 7. The edge
of color 5 carries the second copy of x to the first copy of its neighbor. -/
theorem figure1 : ∃ x : X 2, (star x).out = {0,5,8} ∧ (star (turn 5 x)).inc = {5,7} ∧
    rankMap 2 (x,1) = (turn 5 x,0) := by
  let s : Star 2 := ⟨{1,2},{0,5,8},by decide,by decide,by decide⟩
  let t : Star 2 := ⟨{5,7},{0,1,2},by decide,by decide,by decide⟩
  obtain ⟨x,hx,hy⟩ := two_stars (s := s) (t := t) (c := 5) (.inl ⟨by decide,by decide⟩)
  have out : (star x).out = {0,5,8} := congrArg Star.out hx
  have inc : (star (turn 5 x)).inc = {5,7} := congrArg Star.inc hy
  refine ⟨x,out,inc,?_⟩
  have leave : outList x 1 = 5 := second _ (star x).sizeOut out
  have enter : incList (turn 5 x) 0 = 5 := first _ (star (turn 5 x)).sizeIn inc
  have spec := Ranks.rule_spec generator outList incList out_link (x,1)
  change incList (generator (outList x 1) • x) _ = outList x 1 at spec
  change (generator (outList x 1) • x,_) = (turn 5 x,(0 : Fin 2))
  rw [leave,generator_turn] at spec ⊢
  exact Prod.ext rfl ((incList (turn 5 x)).injective (spec.trans enter.symm))

end TreeGame
end Paper7
