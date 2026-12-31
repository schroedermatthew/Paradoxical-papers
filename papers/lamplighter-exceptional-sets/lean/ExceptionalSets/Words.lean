import ExceptionalSets.Affine

/-! # §3. Concatenation, reversal and translation words -/

noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [Fact p.Prime] {T : Pair p}

namespace Path

def join (u v : Path T) : Path T where
  len := u.len + v.len
  atTime i := if i ≤ u.len then u.atTime i else (u.atTime u.len).trans (v.atTime (i-u.len))
  start x := by simp [u.start]
  step i hi := by
    by_cases a : i < u.len
    · simp only [ite_eq_left (show i+1 ≤ u.len from a),ite_eq_left a.le]
      exact u.step i a
    obtain ⟨b,h⟩ := v.step (i-u.len) (by omega)
    refine ⟨b,?_⟩
    have e : ∀ x, (if i ≤ u.len then u.atTime i else
        (u.atTime u.len).trans (v.atTime (i-u.len))) x =
        v.atTime (i-u.len) (u.atTime u.len x) := by
      intro x
      split
      · simp [show i = u.len by omega,v.start]
      · rfl
    simp only [ite_eq_right (show ¬ i+1 ≤ u.len by omega),e,Homeomorph.trans_apply,
      show i+1-u.len = i-u.len+1 by omega]
    exact h.imp (fun g x => g _) (fun g x => g _)
  metric i hi := by
    split
    · exact u.metric _ ‹_›
    · exact (v.metric _ (by omega)).comp (u.metric _ le_rfl)

theorem join_end (u v : Path T) (x) :
    (join u v).atTime (join u v).len x = v.atTime v.len (u.atTime u.len x) := by
  by_cases e : v.len = 0
  · simp [join,e,v.start]
  · simp [join,show ¬ u.len + v.len ≤ u.len by omega]

def rev (u : Path T) : Path T where
  len := u.len
  atTime i := (u.atTime u.len).symm.trans (u.atTime (u.len-i))
  start x := by simp
  step i hi := by
    obtain ⟨b,h⟩ := u.step (u.len-(i+1)) (by omega)
    rw [show u.len-(i+1)+1 = u.len-i by omega] at h
    exact ⟨b,h.symm.imp (fun g x => g _) (fun g x => g _)⟩
  metric i _ := by
    have inv : Isometry (u.atTime u.len).symm := by
      apply Isometry.of_dist_eq
      intro a b
      rw [← (u.metric _ le_rfl).dist_eq ((u.atTime u.len).symm a) ((u.atTime u.len).symm b)]
      simp
    exact (u.metric _ (by omega)).comp inv

theorem rev_end (u : Path T) (x) :
    u.rev.atTime u.rev.len x = (u.atTime u.len).symm x := by simp [rev,u.start]

def nil (T : Pair p) : Path T where
  len := 0
  atTime _ := Homeomorph.refl _
  start _ := rfl
  step _ h := by omega
  metric _ _ := isometry_id

def single (b : Bool) (h : Isometry (T b)) : Path T where
  len := 1
  atTime i := if i = 0 then Homeomorph.refl _ else T b
  start _ := rfl
  step i hi := by
    have : i = 0 := by omega
    subst i
    exact ⟨b,.inl fun _ => rfl⟩
  metric _ _ := by split; exact isometry_id; exact h

end Path

def Realizes (T : Pair p) (n : ℕ) (d : ℤ_[p]) :=
  ∃ w : Path T, w.len ≤ n ∧ ∀ x, w.atTime w.len x = x+d

theorem Realizes.sub {n m} {d e : ℤ_[p]} (u : Realizes T n d) (v : Realizes T m e) :
    Realizes T (n+m) (d-e) := by
  obtain ⟨a,ha,fa⟩ := u
  obtain ⟨b,hb,fb⟩ := v
  refine ⟨a.join b.rev,add_le_add ha hb,fun x => ?_⟩
  rw [Path.join_end,Path.rev_end,fa]
  apply (b.atTime b.len).injective
  rw [Homeomorph.apply_symm_apply,fb,add_assoc,sub_add_cancel]

end ExceptionalSets
