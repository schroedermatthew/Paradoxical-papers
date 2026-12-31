import Paper9.GermFrame
import Paper9.GermGlue

/-! Lemma 6 and Proposition 7 on locally compact spaces. The recursive
bound is the largest class size on the current piece. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable [T2Space X] [LocallyCompactSpace X] [E.Proper] [ZeroDimensionalSpace X] [SecondCountableTopology X]

theorem common_bounded (n : ℕ) (hs : IsClopen s)
    (bound : ∀ z ∈ s, (slice E s z).ncard ≤ n) : Common E s := by
  induction n generalizing s with
  | zero =>
    intro I _ A
    have no (x : X) (hx : x ∈ s) : False := by
      have pos := (Set.ncard_pos (slice_finite E s x)).2 ⟨x,hx,E.eqv.refl x⟩
      exact (not_lt_of_ge (bound x hx)) pos
    obtain ⟨J,P,res⟩ := pieces A (fun x hx => (no x hx).elim)
    exact P.resolve hs A res
  | succ n ih =>
    intro I _ A
    suffices h : ∀ x ∈ s, ∀ y ∈ s, E.r x y → x ≠ y →
        ∃ v, IsClopen v ∧ v ⊆ s ∧ Sat E s v ∧ x ∈ v ∧ Resolved A v by
      obtain ⟨J,P,res⟩ := pieces A h
      exact P.resolve hs A res
    intro x hx y hy r ne
    let : Finite (slice E s x) := (slice_finite E s x).to_subtype
    obtain ⟨F⟩ := frame hs hx hy r ne
    obtain ⟨u,v,uo,vs,sat,xv,L,C⟩ := F.refine A hs hx
    refine ⟨v,L.total,vs,sat,xv,resolve_levels A L vs (fun i => (C i).some) (ih L.base ?_)⟩
    intro z hz
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (F.drop uo z hz) (bound z (F.os (uo hz))))

theorem common (E : Tame X) [E.Proper] (hs : IsClopen s) : Common E s := by
  obtain ⟨n,hn⟩ := E.bound
  exact common_bounded n hs fun x _ =>
    (Set.ncard_le_ncard (s := slice E s x) (fun _ h => h.2) (E.fin x)).trans (hn _)

theorem exists_full (E : Tame X) [E.Proper] : ∃ A : Atlas E univ, A.Full := by
  obtain ⟨A,h,_⟩ := common E isClopen_univ (fun i : Empty => i.elim)
  exact ⟨A,h⟩

omit [T2Space X] [LocallyCompactSpace X] [E.Proper] [ZeroDimensionalSpace X] [SecondCountableTopology X] in
theorem move_inverse {a : H X} (m : ∀ x, E.r x (a x)) (x : X) : E.r x (a.symm x) := by
  simpa using E.eqv.symm (m (a.symm x))

def Atlas.promote {D : Tame X} (A : Atlas D s) (le : ∀ x y, D.r x y → E.r x y) :
    Atlas E s :=
  { A with ends := fun h => ⟨(A.ends h).1,(A.ends h).2.1,le _ _ (A.ends h).2.2⟩ }

theorem extension {D : Tame X} (A : Atlas D univ) (le : ∀ x y, D.r x y → E.r x y) :
    ∃ B : Atlas E univ, B.Full ∧ ∀ {f x}, A.has f x → B.has f x := by
  obtain ⟨T,ht,ha⟩ := common E isClopen_univ (fun _ : Unit => A.promote le)
  obtain ⟨a,ma,_,ca⟩ := ha ()
  let B := T.pull a.symm isClopen_univ (fun _ _ => mem_univ _) (fun x _ => move_inverse ma x)
  refine ⟨B,?_,?_⟩
  · intro x _ y _ r
    have r' := E.eqv.trans (E.eqv.symm (move_inverse ma x)) (E.eqv.trans r (move_inverse ma y))
    obtain ⟨f,hf,e⟩ := ht _ (mem_univ _) _ (mem_univ _) r'
    refine ⟨adjust a.symm f,⟨mem_univ _,mem_univ _,T.germ hf ?_⟩,by simp [adjust,e]⟩
    exact Eventually.of_forall fun z => by simp [adjust]
  · intro f x hx
    refine ⟨mem_univ _,mem_univ _,ca ?_⟩
    rwa [a.apply_symm_apply]

end Paper9.Germ
