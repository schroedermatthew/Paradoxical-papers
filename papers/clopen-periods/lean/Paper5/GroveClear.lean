import Paper5.GroveLeaf

/-!
# Continuous finite clearing on a varying forest

Use a pass for each prospective leaf. One pass succeeds for the
actual graph. Subsequent passes fix the result. This avoids any global
choice of root or order on the components.
-/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X ι} {T E : Finset (V Γ ι)}

structure Safe (F : Family Γ X ι) (T E : Finset (V Γ ι)) (R : C(F.Stopped,F.Stopped)) : Prop where
  base : ∀ z, (R z).val.1 = z.val.1
  keep : ∀ z, (T : Set (V Γ ι)) ⊆ F.stops z → (T : Set (V Γ ι)) ⊆ F.stops (R z)
  reads : ∀ z w u, z.val.1 = w.val.1 →
    (∀ v, F.Linked z.val.1 u v → z.val.2 v = w.val.2 v) → (R z).val.2 u = (R w).val.2 u
  fixed : ∀ z u, (∀ v ∈ E, F.Linked z.val.1 u v → v ∈ F.stops z → v ∈ T) →
    (R z).val.2 u = z.val.2 u

theorem Safe.id : Safe F T E (ContinuousMap.id _) :=
  ⟨fun _ => rfl,fun _ h => h,fun _ _ _ _ e => e _ .self,fun _ _ _ => rfl⟩

theorem Safe.comp {R S : C(F.Stopped,F.Stopped)} (r : Safe F T E R) (s : Safe F T E S) :
    Safe F T E (S.comp R) := by
  refine ⟨fun z => (s.base _).trans (r.base z),fun z h => s.keep _ (r.keep z h),?_,?_⟩
  · intro z w u e eq
    apply s.reads _ _ u ((r.base z).trans (e.trans (r.base w).symm))
    rw [r.base]
    exact fun t ht => r.reads z w t e fun p hp => eq _ (ht.trans hp)
  · intro z u hz
    refine (s.fixed (R z) u ?_).trans (r.fixed z u hz)
    rw [r.base]
    intro v hv hv' hs
    have b := r.fixed z v fun p hp h => hz p hp (hv'.trans h)
    exact hz _ hv hv' ⟨by rw [←r.base z]; exact hs.1,b.symm.trans hs.2⟩

theorem Safe.done {R : C(F.Stopped,F.Stopped)} (r : Safe F T E R) (z : F.Stopped)
    (h : F.stops z ∩ (E : Set (V Γ ι)) ⊆ T) : R z = z :=
  Subtype.ext (Prod.ext (r.base z) (funext fun u => r.fixed z u fun _ hv _ e => h ⟨e,hv⟩))

local notation "W" => V Γ ι

theorem safe_clear (F : Family Γ X ι) (T E : Finset W) :
    ∃ R : C(F.Stopped,F.Stopped), Safe F T E R ∧
      ∀ z, F.stops (R z) ∩ (E : Set W) ⊆ T := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have pass (v : W) (hv : v ∈ E) :
        ∃ R : C(F.Stopped,F.Stopped), Safe F T E R ∧
          ∀ z, F.Leaf E v z.val.1 → F.stops (R z) ∩ (E : Set W) ⊆ T := by
      obtain ⟨R,hR,c⟩ := ih (E.erase v) (erase_ssubset hv)
      have sub : Safe F T E R := ⟨hR.base,hR.keep,hR.reads,
        fun z u h => hR.fixed z u fun v t => h v (mem_of_mem_erase t)⟩
      let S : C(F.Stopped,F.Stopped) := ⟨F.atLeaf T E v,F.leaf_cont T E v⟩
      have hs : Safe F T E S := ⟨F.leaf_base T E v,F.leaf_keep T E v,F.leaf_reads T E v,
        fun z u h => F.leaf_fixed T E v z u (h v hv)⟩
      refine ⟨_,sub.comp hs,?_⟩
      intro z h u hu
      obtain ⟨a,b⟩ := F.leaf_stops T E v (R z) (by rwa [hR.base]) hu
      by_cases e : u = v
      · exact e.symm ▸ (b.resolve_left (not_not.mpr e))
      exact c z ⟨a,mem_erase.mpr ⟨e,hu.2⟩⟩
    have many (A : Finset W) (ha : A ⊆ E) :
        ∃ R : C(F.Stopped,F.Stopped), Safe F T E R ∧
          ∀ z, (∃ v ∈ A, F.Leaf E v z.val.1) → F.stops (R z) ∩ (E : Set W) ⊆ T := by
      induction A using Finset.induction_on with
      | empty => exact ⟨_,Safe.id,by simp⟩
      | @insert v A hv hA =>
        obtain ⟨R,r,c⟩ := hA (Subset.trans (subset_insert _ _) ha)
        obtain ⟨S,s,d⟩ := pass v (ha (mem_insert_self _ _))
        refine ⟨_,r.comp s,?_⟩
        rintro z ⟨w,hw,h⟩
        rcases mem_insert.mp hw with rfl|hw
        · exact d _ (by rwa [r.base])
        have good := c z ⟨w,hw,h⟩
        rw [ContinuousMap.comp_apply,s.done _ good]
        exact good
    obtain ⟨R,r,c⟩ := many E (Subset.refl _)
    refine ⟨R,r,fun z => ?_⟩
    by_cases he : E.Nonempty
    · obtain ⟨v,hv⟩ := he
      apply c
      by_cases h : ∃ w ∈ E, w ≠ v
      · obtain ⟨w,hw,_,leaf⟩ := F.leaf_away z.val.1 E v h
        exact ⟨w,hw,leaf⟩
      exact ⟨v,hv,fun a b ha hb _ _ => (by_contra fun n => h ⟨a,ha,n⟩ : a = v).trans
        (by_contra fun n => h ⟨b,hb,n⟩ : b = v).symm⟩
    exact fun _ e => (he ⟨_,e.2⟩).elim

theorem clear_steps (A : Family Γ X ι) (T E : Finset W) :
    ∃ R : C(A.Stopped,A.Stopped), (∀ z, (R z).val.1 = z.val.1) ∧
      (∀ z, A.stops (R z) ∩ (E : Set W) ⊆ T) ∧
      (∀ z, (T : Set W) ⊆ A.stops z → (T : Set W) ⊆ A.stops (R z)) ∧
      (∀ z w u, z.val.1 = w.val.1 →
        (∀ v, A.Linked z.val.1 u v → z.val.2 v = w.val.2 v) → (R z).val.2 u = (R w).val.2 u) ∧
      ∀ z u, (∀ v, A.Linked z.val.1 u v → v ∈ A.stops z → v ∈ T) →
        (R z).val.2 u = z.val.2 u := by
  obtain ⟨R,r,h⟩ := A.safe_clear T E
  exact ⟨R,r.base,h,r.keep,r.reads,fun z u e => r.fixed z u fun v _ => e v⟩

end Paper5.Grove.Family
