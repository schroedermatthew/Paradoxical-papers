import Paper7.CountableMerge
import Paper7.CountableAbsorb
import Paper7.CountableTowers
import Paper7.CountableColors
import Paper7.AutoHalfPack

/-! # Paper 7, §3.6. Orbit isomorphism without a finite move bound

Follow the third copy through the first two, and keep infinitely many
visits to one tag. On each of the two Borel parts obtained this way
we can forget the tag. Inserting the two parts in turn puts the extra
copy into X. This proves the implication used from FKSV26, Theorem 4.32.
-/

noncomputable section
open Set Function Classical
open scoped Paper7.Auto
namespace Paper7.Unrestricted
variable {G X : Type} [Group G] [MulAction G X]

/-- The product action changes the tag arbitrarily. -/
theorem copies_orbit (p q : X × Fin 2) :
    MulAction.orbitRel (G × Equiv.Perm (Fin 2)) (X × Fin 2) p q ↔
      MulAction.orbitRel G X p.1 q.1 := by
  simp only [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g,σ⟩,e⟩
    exact ⟨g,congrArg Prod.fst e⟩
  · rintro ⟨g,e⟩
    exact ⟨(g,Equiv.swap q.2 p.2),Prod.ext e (Equiv.swap_apply_left _ _)⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- A three-into-two packing gives a Borel bijection of two copies
onto one, carrying every orbit of the product action onto an orbit. -/
theorem orbit_iso (hg : ∀ g : G, Measurable (fun x : X => g • x)) (h : Packs G X 3 2) :
    ∃ w : X × Fin 2 ≃ᵐ X, (∀ p, ∃ g : G, g • p.1 = w p) ∧
      ∀ p q, MulAction.orbitRel (G × Equiv.Perm (Fin 2)) (X × Fin 2) p q ↔
        MulAction.orbitRel G X (w p) (w q) := by
  obtain ⟨f,mf,inj,step⟩ := towers hg h
  obtain ⟨c,e,mc,me,ie,tag⟩ := colors f mf
  let sel := fun p : X × ℕ => (p.1,e p)
  let a := fun p : X × ℕ => (f (sel p)).1
  have ma : Measurable a := mf.fst.comp (measurable_fst.prodMk me)
  have room (S : Set X) (ms : MeasurableSet S) (same : ∀ x ∈ S, ∀ y ∈ S, c x = c y) :
      Room G S := by
    refine absorb S ms a ma ?_ (fun p => step (sel p))
    rintro ⟨x,j⟩ hx ⟨y,k⟩ hy eq
    have ti : (f (x,e (x,j))).2 = (f (y,e (y,k))).2 :=
      (tag x j).trans ((same x hx y hy).trans (tag y k).symm)
    have iden : (x,e (x,j)) = (y,e (y,k)) := inj (Prod.ext eq ti)
    obtain ⟨rfl,t⟩ := Prod.mk.inj iden
    exact Prod.ext rfl (ie _ t)
  let S := {x | c x = 0}
  have ms : MeasurableSet S := mc (MeasurableSet.singleton _)
  have aa : Room G S :=
    room S ms (fun _ hx _ hy => (show _ = (0 : Fin 2) from hx).trans (Eq.symm hy))
  have bb : Room G Sᶜ := by
    apply room _ ms.compl
    intro x hx y hy
    change c x ≠ 0 at hx
    change c y ≠ 0 at hy
    omega
  obtain ⟨u,mu,iu,s⟩ := merge ms aa bb
  obtain ⟨w,hw⟩ := onto mu iu s
  refine ⟨w,hw,fun p q => ?_⟩
  rw [copies_orbit]
  let R := MulAction.orbitRel G X
  have hR (z) : R (w z) z.1 :=
    MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr (hw z))
  exact ⟨fun t => R.trans (hR p) (R.trans t (R.symm (hR q))),
    fun t => R.trans (R.symm (hR p)) (R.trans t (hR q))⟩

end Paper7.Unrestricted
