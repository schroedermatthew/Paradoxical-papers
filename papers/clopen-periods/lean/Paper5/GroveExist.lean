import Paper5.GroveSlide

/-! # A stopped orientation with a prescribed root

Remove leaves away from the root on finite subgraphs. The product
of the finite sets of allowed choices at all vertices is compact,
so a compatible assignment exists on the whole forest.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical Finset
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L) (x : X) (p : Option (V Γ L))
local notation "W" => V Γ L

theorem leaf_except (U : Finset W) (h : ∃ v ∈ U, some v ≠ p) :
    ∃ v ∈ U, some v ≠ p ∧ ∀ i j, i ∈ U → j ∈ U → F.adj x v i → F.adj x v j → i = j := by
  cases p with
  | some w =>
    obtain ⟨u,hu,hn⟩ := h
    obtain ⟨v,hv,e,eq⟩ := F.leaf_away x U w ⟨u,hu,fun t => hn (congrArg some t)⟩
    exact ⟨v,hv,fun t => e (Option.some.inj t),eq⟩
  | none =>
    obtain ⟨v,hv,h⟩ := h
    by_cases e : ∃ w ∈ U, w ≠ v
    · obtain ⟨u,hu,_,eq⟩ := F.leaf_away x U v e
      exact ⟨u,hu,by simp,eq⟩
    exact ⟨v,hv,h,fun i _ hi _ a _ => (e ⟨i,hi,(F.adj_ne a).symm⟩).elim⟩

def LocalRoot (U : Finset W) (a : W → Option W) :=
  (∀ v ∈ U, (a v = none ↔ some v = p ∨ ¬ F.active x v) ∧
    ∀ i, a v = some i → F.adj x v i) ∧
  (∀ v ∈ U, ∀ i, F.adj x v i → i ∈ U → (a v = some i ↔ a i ≠ some v)) ∧
  ∀ v ∉ U, a v = none

theorem local_root (U : Finset W) : ∃ a, F.LocalRoot x p U a := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : ∃ v ∈ U, some v ≠ p
    · obtain ⟨v,hv,hp,uniq⟩ := F.leaf_except x p U h
      obtain ⟨a,ha,he,ho⟩ := ih _ (erase_ssubset hv)
      obtain ⟨t,ht,hm⟩ : ∃ t : Option W,
          ((t = none ↔ some v = p ∨ ¬ F.active x v) ∧ ∀ i, t = some i → F.adj x v i) ∧
          ∀ i, F.adj x v i → i ∈ U → (t = some i ↔ a i ≠ some v) := by
        by_cases hit : ∃ i, F.adj x v i ∧ i ∈ U
        · obtain ⟨i,hi,hj⟩ := hit
          have act := F.adj_active hi
          by_cases e : a i = some v
          · obtain ⟨j,hj',hn⟩ := F.alternative act i
            exact ⟨some j,by simp [hp,act,adj,hj'],fun l hl h =>
              by rw [uniq l i h hj hl hi];simp [hn,e]⟩
          exact ⟨some i,by simp [hp,act,hi],fun l hl h =>
            by rw [uniq l i h hj hl hi];simp [e]⟩
        · by_cases act : F.active x v
          · obtain ⟨i,hi⟩ := act
            exact ⟨some i,by simp [hp,show F.active x v from ⟨i,hi⟩,adj,hi],
              fun l e h => (hit ⟨l,e,h⟩).elim⟩
          exact ⟨none,by simp [act],fun l e h => (hit ⟨l,e,h⟩).elim⟩
      let b := fun w => if w = v then t else a w
      have ed (i) (h : F.adj x v i) (m : i ∈ U) :
          b v = some i ↔ b i ≠ some v := by
        unfold b
        rw [ite_eq_left rfl,ite_eq_right (F.adj_ne h).symm]
        exact hm i h m
      refine ⟨b,fun w hw => ?_,fun w hw i hi em => ?_,fun w hw => ?_⟩
      · by_cases e : w = v
        · subst w;simpa [b] using ht
        simpa [b,e] using ha _ (mem_erase.mpr ⟨e,hw⟩)
      · by_cases e : w = v
        · subst w;exact ed _ hi em
        by_cases e' : i = v
        · subst i
          have t' := ed _ (F.adj_symm hi) hw
          exact ⟨fun t c => t'.mp c t,fun t => by_contra fun c => t (t'.mpr c)⟩
        simpa only [b,ite_eq_right e,ite_eq_right e'] using
          he _ (mem_erase.mpr ⟨e,hw⟩) _ hi (mem_erase.mpr ⟨e',em⟩)
      · unfold b
        rw [ite_eq_right (show w ≠ v from fun e => hw (e.symm ▸ hv))]
        exact ho w (fun e => hw (mem_of_mem_erase e))
    · push Not at h
      exact ⟨fun _ => none,fun v hv => by simp [h v hv],fun v hv i h' hm =>
        (F.adj_ne h' (Option.some.inj ((h _ hv).trans (h _ hm).symm))).elim,fun _ _ => rfl⟩

theorem rooted : ∃ a, (∀ v, F.ClosedAt x a v) ∧
    ∀ v, a v = none ↔ some v = p ∨ ¬ F.active x v := by
  let K (v : W) := insert (none : Option W) ((F.nbr v).image some)
  have compact : IsCompact (Set.univ.pi (fun v => (K v : Set (Option W)))) :=
    isCompact_univ_pi fun v => (K v).finite_toSet.isCompact
  let good := fun (a : W → Option W) v =>
    F.ClosedAt x a v ∧ (a v = none ↔ some v = p ∨ ¬ F.active x v)
  let bad := fun v => {a | ¬good a v}
  have op (v) : IsOpen (bad v) := by
    have lc : IsLocallyConstant (fun a => good a v) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro a
      have l (w : W) : IsLocallyConstant (fun a : W → Option W => a w) :=
        (IsLocallyConstant.iff_continuous _).mpr (continuous_apply w)
      filter_upwards [(l v).eventually_eq a,(Filter.eventually_all_finset (F.nbr v)).mpr
        (fun i _ => (l i).eventually_eq a)] with b h e
      change b v = a v at h
      simp only [good,ClosedAt,h]
      exact congrArg (fun t => ((_ ∧ t) ∧ _)) (propext (forall_congr' fun i =>
        forall_congr' fun hi => by rw [show b i = a i from e i (F.bound hi)]))
    exact lc {t : Prop | ¬t}
  suffices ∃ a, ∀ v, good a v from this.imp fun a h => ⟨fun v => (h v).1,fun v => (h v).2⟩
  by_contra! h
  obtain ⟨T,ht⟩ := compact.elim_finite_subcover bad op
    (fun a _ => Set.mem_iUnion.mpr (h a))
  let U := T ∪ T.biUnion F.nbr
  obtain ⟨a,ha,he,ho⟩ := F.local_root x p U
  have mem : a ∈ Set.univ.pi (fun v => (K v : Set (Option W))) := by
    intro v _
    change a v ∈ K v
    by_cases e : v ∈ U
    · cases q : a v with
      | none => exact mem_insert_self _ _
      | some i => exact mem_insert_of_mem (mem_image.mpr ⟨i,F.bound ((ha v e).2 _ q),rfl⟩)
    rw [ho v e]
    exact mem_insert_self _ _
  obtain ⟨v,hv,hbad⟩ := Set.mem_iUnion₂.mp (ht mem)
  have h' : v ∈ U := mem_union_left _ hv
  exact hbad ⟨⟨(ha _ h').2,fun i hi => he _ h' i hi
    (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,F.bound hi⟩))⟩,(ha _ h').1⟩

end Paper5.Grove.Family
