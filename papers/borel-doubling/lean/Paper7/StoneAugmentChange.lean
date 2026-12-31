import Paper7.StoneAugmentBase

/-! # Stone comparison. Certificates for one simultaneous augmentation

An old choice is relinquished only when its partner acquires the port.
A new choice either displaces its old partner or uses a vacant port
with the designated terminal bit. These local facts suffice to check
validity and control newly available walks.
-/

open Function Set
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] {P : Ports V}
    {s t : V → Option (Fin 3)} {b : Bool} {d : ℕ}

structure Change (P : Ports V) (s t : V → Option (Fin 3)) (b : Bool) (d : ℕ) : Prop where
  covered : ∀ x, t x = none → s x = none
  serves : ∀ x, s x = none → P.Way s b d x → t x ≠ none
  release : ∀ x i, s x = some i → t x ≠ some i →
    P.link x i = true ∧ t (P.dst x i) = some (P.rev x i)
  propose : ∀ x i, t x = some i → s x ≠ some i → P.link x i = true →
    (P.Taken s x i ∧ t (P.dst x i) ≠ some (P.rev x i)) ∨
    (¬P.Taken s x i ∧ P.bit x i = b)

namespace Change
variable (D : P.Change s t b d)
include D

theorem valid (vs : P.Valid s) : P.Valid t := by
  intro x i tx link ty
  have back := P.back x i link
  have flip := P.flip x i link
  by_cases ox : s x = some i
  · have old := vs x i ox link
    have e := D.propose _ _ ty old (P.linked x i link)
    rw [Taken,back,flip] at e
    exact e.elim (fun h => h.2 tx) (fun h => h.1 ⟨P.linked _ _ link,ox⟩)
  obtain ⟨_,ne⟩|⟨free,bit⟩ := D.propose _ _ tx ox link
  · exact ne ty
  have e := D.propose _ _ ty (fun eq => free ⟨link,eq⟩) (P.linked x i link)
  rw [Taken,back,flip] at e
  exact e.elim (fun h => h.2 tx) (fun h => P.diff _ _ link (h.2.trans bit.symm))

/-- From an unchanged vertex, a new walk either was already available
or yields a strictly shorter old walk. In the second case stop at the
first newly occupied port. The old terminal bit can be different. -/
theorem trace {a : Bool} {m : ℕ} {x : V} (same : s x = t x) (w : P.Way t a m x) :
    P.Way s a m x ∨ ∃ r < m, ∃ c, P.Way s c r x := by
  induction m generalizing x with
  | zero =>
    rw [Way] at w ⊢
    obtain ⟨i,ne,vac,bit⟩ := w
    refine .inl ⟨i,by rwa [same],?_,bit⟩
    rintro ⟨link,old⟩
    have e := (D.release _ _ old (fun h => vac ⟨link,h⟩)).2
    rw [P.back _ _ link,P.flip _ _ link] at e
    exact ne e
  | succ m ih =>
    rw [Way] at w ⊢
    obtain ⟨i,ne,used,tail⟩ := w
    have skip : s x ≠ some i := by rwa [same]
    by_cases h : P.Taken s x i
    · rcases ih (h.2.trans used.2.symm) tail with old|⟨r,lt,c,short⟩
      · exact .inl ⟨i,skip,h,old⟩
      · exact .inr ⟨r+1,Nat.succ_lt_succ lt,c,by rw [Way];exact ⟨i,skip,h,short⟩⟩
    · exact .inr ⟨0,Nat.succ_pos _,P.bit x i,by rw [Way];exact ⟨i,skip,h,rfl⟩⟩

end Change

def Clear (P : Ports V) (s : V → Option (Fin 3)) (d : ℕ) :=
  ∀ x, s x = none → ∀ r < d, ∀ a, ¬P.Way s a r x

theorem Change.keep (D : P.Change s t b d) (prior : P.Clear s d) :
    P.Clear t d ∧ ∀ x, t x = none → ∀ a, P.Way t a d x → a ≠ b ∧ P.Way s a d x := by
  constructor
  · intro x hx r lt a w
    have old := D.covered x hx
    rcases D.trace (old.trans hx.symm) w with h|⟨i,hi,c,h⟩
    · exact prior x old r lt a h
    · exact prior x old i (hi.trans lt) c h
  · intro x hx a w
    have old := D.covered x hx
    rcases D.trace (old.trans hx.symm) w with h|⟨i,hi,c,h⟩
    · exact ⟨fun e => D.serves x old (e ▸ h) hx,h⟩
    · exact (prior x old i hi c h).elim

end Paper7.Stone.Ports