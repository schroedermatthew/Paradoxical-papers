import Paper9.StabilizerRun

/-! §8.4. Every actual path reaches a canonical state with the
correct label. The simulated paths need only reach this state.
Their later decisions factor through its common selected point. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {G X S : Type} [Group G] [MulAction G X] {x y z : X}

theorem Orbit.symm (a : Orbit G x y) : Orbit G y x := by
  obtain ⟨g,rfl⟩ := a
  exact ⟨g⁻¹, inv_smul_smul ..⟩

theorem Orbit.trans (a : Orbit G x y) (b : Orbit G y z) : Orbit G x z := by
  obtain ⟨g,rfl⟩ := a
  obtain ⟨h,rfl⟩ := b
  exact ⟨h*g,mul_smul ..⟩

namespace Machine
variable [TopologicalSpace X] [PartialOrder S] [Countable S]
  (p : Machine G X S)

def terminal (H : S) (x : X) : Prop :=
  ∃ y, Orbit G x y ∧ p.c (p.label y) = p.label y ∧
    ∀ᶠ n in atTop, p.run n H x = p.run n (p.label y) y

def Bad (p : Machine G X S) := {q : S × X //
    p.c q.1 = q.1 ∧ q.1 ≤ p.label q.2 ∧ ¬p.terminal q.1 q.2}

theorem successor (q : p.Bad) :
    ∃ r : p.Bad, p.ahead q.val.1 r.val.1 ∧
      p.Step q.val.1 (p.label q.val.2) (p.label r.val.2) := by
  obtain ⟨⟨H,x⟩,e,h,bad⟩ := q
  change p.c H = H at e
  change H ≤ p.label x at h
  change ¬p.terminal H x at bad
  have lt : H < p.label x := by
    apply lt_of_le_of_ne h
    intro he
    subst H
    exact bad ⟨x,⟨1,one_smul ..⟩,e,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨z,hz,lz,mz,ez⟩ := p.freeze H x lt
  obtain ⟨K,hk,le,hc,ev⟩ := p.decide_eventually H z (p.priority H) lz
  let y := p.a K • z
  have oy : Orbit G x y := hz.trans ⟨p.a K,rfl⟩
  have sy : p.label y = p.jump K (p.label z) := p.shift K z
  have ly : p.c K ≤ p.label y := sy.symm ▸ p.encloses K _ le
  have fy : ∀ᶠ n in atTop, p.run n H x = p.run n (p.c K) y := by
    filter_upwards [ez,ev,eventually_gt_atTop (idx K),eventually_gt_atTop (idx (p.c K))]
      with n en hn h1 h2
    have good : K ∈ p.allowed n H := mem_filter.mpr ⟨mem_seg.mpr h1,hk,mem_seg.mpr h2⟩
    change p.pick n H z = K at hn
    rw [run,en]
    simp only [hn,dite_eq_left good]
    rfl
  have by' : ¬p.terminal (p.c K) y := by
    rintro ⟨u,ou,eu,fu⟩
    exact bad ⟨u,oy.trans ou,eu,(fy.and fu).mono fun _ e => e.1.trans e.2⟩
  refine ⟨⟨⟨p.c K,y⟩,p.canon K,ly,by'⟩,p.increases hk,?_⟩
  rcases hc with hc|hc
  · have ey : p.label y = p.c K := by rw [sy,← hc,p.stops]
    apply (by' _).elim
    exact ⟨y,⟨1,one_smul ..⟩,by rw [ey,p.canon],by rw [ey]; exact Eventually.of_forall fun _ => rfl⟩
  exact ⟨_,mz,hc.1,K,hc.2,sy⟩

theorem reaches (H : S) (x : X) (e : p.c H = H) (h : H ≤ p.label x) :
    p.terminal H x := by
  by_contra a
  choose next hn using p.successor
  let q : p.Bad := ⟨⟨H,x⟩,e,h,a⟩
  let r : ℕ → p.Bad := fun n => next^[n] q
  let I (n : ℕ) := (r n).val.1
  let Z (n : ℕ) := p.label (r n).val.2
  have tr (n : ℕ) : r (n+1) = next (r n) := Function.iterate_succ_apply' ..
  have lt (n : ℕ) : p.ahead (I n) (I (n+1)) := by
    unfold I
    rw [tr]
    exact (hn _).1
  have chain (i j : ℕ) (l : i < j) : p.ahead (I i) (I j) := by
    induction j, l using Nat.le_induction with
    | base => exact lt i
    | succ j _ ih => exact p.trans ih (lt j)
  have inj : Function.Injective I := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (p.irrefl _ (he ▸ chain _ _ hij)).elim
    · exact hij
    exact (p.irrefl _ (he ▸ chain _ _ hij)).elim
  apply p.no_path I Z inj
  intro n
  unfold I Z
  rw [tr]
  exact (hn _).2

include p in
theorem agreement [ContinuousConstSMul G X] : Agreement G X := by
  refine ⟨fun n => p.run n p.root,fun n => (p.good n _).1,fun n => (p.good n _).2,?_⟩
  intro x y o
  obtain ⟨u,ou,hu,eu⟩ := p.reaches _ x p.start (p.bottom x)
  obtain ⟨v,ov,hv,ev⟩ := p.reaches _ y p.start (p.bottom y)
  have w := ou.symm.trans (o.trans ov)
  have e : p.label v = p.label u := by
    obtain ⟨g,rfl⟩ := w
    exact hv.symm.trans ((p.same g u).trans hu)
  rw [e] at ev
  apply eventually_atTop.mp
  filter_upwards [eu,ev,p.agree _ _ _ rfl e w] with n a b c
  exact a.trans ((p.factors _ _ _ _ c).trans b.symm)

end Machine
end Paper9.Embed
