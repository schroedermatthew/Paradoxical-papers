import Paper10.Defs
import Paper10.Families

/-!
# Paper 10: the sets of the search are Borel (Section 5)

The set `K` in which the paths run may depend on a parameter `a`. In Section 5 it is one of the clusters, and the parameter is its
root. All conditions are quantifiers over finite sequences of points in one class, so the results of `Relation.lean` apply.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {m : X → X}
  {α : Type*} [MeasurableSpace α] {K : α → Set X} {s k l : ℕ}

/-- The partner of a point belongs to its component. -/
theorem IsMatching.rel (hG : R.IsGraph G) (hm : IsMatching G m) (x : X) : R.r x (m x) := by
  by_cases h : m x = x
  · rw [h]; exact R.refl x
  · exact hG.rel (hm.adj x h)

theorem alt_iff {K : Set X} {p : ℕ → X} : Alt G m K s p l ↔ (∀ i ≤ l, p i ∈ K) ∧ (∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j) ∧
    (∀ i < l, G.Adj (p i) (p (i + 1))) ∧ ∀ i < l, (m (p i) = p (i + 1) ↔ Odd (s + i)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem Alt.rel {K : Set X} {p : ℕ → X} (hG : R.IsGraph G) (h : Alt G m K s p l) {i : ℕ} (hi : i ≤ l) : R.r (p 0) (p i) := by
  induction i with
  | zero => exact R.refl _
  | succ i ih => exact R.equiv.trans (ih (by omega)) (hG.rel (h.adj i (by omega)))

theorem Reach.rel {K : Set X} (hG : R.IsGraph G) {y v : X} (h : Reach G m K l y v) : R.r y v := by
  obtain ⟨p, hp, rfl, rfl⟩ := h; exact hp.rel hG le_rfl

variable [MeasurableEq X]

theorem measurable_alt (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × (ℕ → X) => Alt G m (K q.1) s q.2 l := by
  simp only [alt_iff]
  have hp : ∀ i, Measurable fun q : α × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun i => measurable_const.imp (hK.comp (measurable_fst.prodMk (hp i)))
  · exact Measurable.forall fun i => measurable_const.imp (Measurable.forall fun j => measurable_const.imp
      (((hp i).eq (hp j)).imp measurable_const))
  · exact Measurable.forall fun i => measurable_const.imp (hG.measurable.comp ((hp i).prodMk (hp (i + 1))))
  · exact Measurable.forall fun i => measurable_const.imp (((hm.comp (hp i)).eq (hp (i + 1))).iff measurable_const)

theorem measurable_reach (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) {y v : α → X}
    (hy : Measurable y) (hv : Measurable v) : Measurable fun a => Reach G m (K a) l (y a) (v a) := by
  have h : (fun a => Reach G m (K a) l (y a) (v a)) =
      fun a => ∃ p : ℕ → X, (∀ i ≤ l, R.r (y a) (p i)) ∧ (Alt G m (K a) 0 p l ∧ p 0 = y a ∧ p l = v a) := by
    funext a
    exact propext ⟨fun ⟨p, h1, h2, h3⟩ => ⟨p, fun i hi => h2 ▸ h1.rel hG hi, h1, h2, h3⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩
  rw [h]
  have hp : ∀ i, Measurable fun q : α × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine R.measurable_exists_path (Q := fun a p => Alt G m (K a) 0 p l ∧ p 0 = y a ∧ p l = v a) l hy
    ((measurable_alt hG hm hK).and (((hp 0).eq (hy.comp measurable_fst)).and ((hp l).eq (hv.comp measurable_fst)))) ?_
  rintro a p p' h1 ⟨h2, h3, h4⟩
  exact ⟨h2.congr h1, by rw [← h1 0 (Nat.zero_le _), h3], by rw [← h1 l le_rfl, h4]⟩

theorem measurable_free (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Free m (K q.1) :=
  hK.and ((hK.comp (measurable_fst.prodMk (hm.comp measurable_snd))).imp ((hm.comp measurable_snd).eq measurable_snd))

/-- The points that a path of length `l` from a root reaches. -/
theorem measurable_exists_reach (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => ∃ x ∈ Free m (K q.1), Reach G m (K q.1) l x q.2 := by
  have h : (fun q : α × X => ∃ x ∈ Free m (K q.1), Reach G m (K q.1) l x q.2) =
      fun q => ∃ x, R.r q.2 x ∧ (x ∈ Free m (K q.1) ∧ Reach G m (K q.1) l x q.2) := by
    funext q
    exact propext ⟨fun ⟨x, h1, h2⟩ => ⟨x, R.equiv.symm (h2.rel hG), h1, h2⟩, fun ⟨x, _, h⟩ => ⟨x, h⟩⟩
  rw [h]
  refine R.measurable_exists (Q := fun (q : α × X) x => x ∈ Free m (K q.1) ∧ Reach G m (K q.1) l x q.2) measurable_snd ?_
  refine ((measurable_free hm hK).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and ?_
  exact measurable_reach (K := fun q : (α × X) × X => K q.1.1) hG hm
    (hK.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)) measurable_snd
    (measurable_snd.comp measurable_fst)

theorem measurable_ev (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Ev G m (K q.1) k :=
  Measurable.exists fun _ => measurable_const.and (measurable_const.and (measurable_exists_reach hG hm hK))

theorem measurable_od (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Od G m (K q.1) k :=
  Measurable.exists fun _ => measurable_const.and (measurable_const.and (measurable_exists_reach hG hm hK))

theorem measurable_tail (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Tail G m (K q.1) k := (measurable_ev hG hm hK).and (measurable_od hG hm hK).not

theorem measurable_head (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Head G m (K q.1) k := (measurable_od hG hm hK).and (measurable_ev hG hm hK).not

theorem measurable_dbl (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : α × X => q.2 ∈ Dbl G m (K q.1) k := (measurable_ev hG hm hK).and (measurable_od hG hm hK)

section Fixed

variable {S : Set X}

theorem measurable_fixed (hS : MeasurableSet S) : Measurable fun q : Unit × X => q.2 ∈ S := hS.mem.comp measurable_snd

theorem measurableSet_of_fixed {T : Set X} (h : Measurable fun q : Unit × X => q.2 ∈ T) : MeasurableSet T :=
  measurable_mem.1 (h.comp (f := fun x : X => ((), x)) (measurable_const.prodMk measurable_id))

theorem measurableSet_ev (hG : R.IsGraph G) (hm : Measurable m) (hS : MeasurableSet S) : MeasurableSet (Ev G m S k) :=
  measurableSet_of_fixed (measurable_ev (K := fun _ => S) hG hm (measurable_fixed hS))

theorem measurableSet_od (hG : R.IsGraph G) (hm : Measurable m) (hS : MeasurableSet S) : MeasurableSet (Od G m S k) :=
  measurableSet_of_fixed (measurable_od (K := fun _ => S) hG hm (measurable_fixed hS))

end Fixed

/-- The points of `K` at bounded distance from `y` along alternating paths form a finite set. -/
theorem finite_reach (hG : R.IsGraph G) (K : Set X) (l : ℕ) (y : X) : {v | ∃ l' ≤ l, Reach G m K l' y v}.Finite := by
  have h : ∀ l, ({v | ∃ p : ℕ → X, p 0 = y ∧ p l = v ∧ ∀ i < l, G.Adj (p i) (p (i + 1))} : Set X).Finite := by
    intro l
    induction l with
    | zero => exact (finite_singleton y).subset (by rintro v ⟨p, h1, h2, -⟩; exact (h2.symm.trans h1 : v = y))
    | succ l ih =>
      refine (ih.biUnion fun v _ => hG.finite v).subset ?_
      rintro w ⟨p, h1, h2, h3⟩
      exact mem_biUnion (show p l ∈ _ from ⟨p, h1, rfl, fun i hi => h3 i (by omega)⟩) (h2 ▸ h3 l (Nat.lt_succ_self l))
  refine ((finite_Iic l).biUnion fun l' _ => h l').subset ?_
  rintro v ⟨l', hl', p, hp, h1, h2⟩
  exact mem_biUnion (mem_Iic.2 hl') ⟨p, h1, h2, hp.adj⟩

/-- Every set with the family property is finite. -/
theorem IsFamily.finite {K : Set X} {y : X} {F : Set X} (hG : R.IsGraph G) (h : IsFamily G m K k y F) : F.Finite := by
  refine (finite_reach (m := m) hG (insert y F) (2 * k + 1) y).subset fun v hv => ?_
  obtain ⟨a, b, -, -, h1, h2, -⟩ := h.paths v hv
  exact ⟨a, by omega, h2⟩

theorem finite_family {K : Set X} {y : X} (hG : R.IsGraph G) : (Family G m K k y).Finite := isFamily_family.finite hG

theorem eDist_le_iff {K : Set X} {y : X} {n : ℕ} : eDist G m K y ≤ n ↔
    (∃ l ≤ n, Even l ∧ ∃ x ∈ Free m K, Reach G m K l x y) ∨ ¬∃ l, Even l ∧ ∃ x ∈ Free m K, Reach G m K l x y := by
  by_cases h : ∃ l, Even l ∧ ∃ x ∈ Free m K, Reach G m K l x y
  · have hy : ∃ k, y ∈ Ev G m K k := by
      obtain ⟨l, h1, h2⟩ := h
      exact ⟨l, l, h1, by omega, h2⟩
    obtain ⟨k, hk⟩ := hy
    obtain ⟨h1, h2, -, h3⟩ := eDist_spec hk
    simp only [h, not_true_eq_false, or_false]
    exact ⟨fun h4 => ⟨_, h4, h2, h1⟩, fun ⟨l, h4, h5, h6⟩ => (h3 l h5 h6).trans h4⟩
  · simp only [h, not_false_eq_true, or_true, iff_true]
    have h1 : eLen G m K y = ⊤ := iInf₂_eq_top.2 fun l hl => absurd ⟨l, hl⟩ h
    rw [eDist, h1]
    exact Nat.zero_le n

theorem measurable_eDist_le (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) (n : ℕ) :
    Measurable fun q : α × X => eDist G m (K q.1) q.2 ≤ n := by
  simp only [eDist_le_iff]
  exact (Measurable.exists fun l => measurable_const.and (measurable_const.and (measurable_exists_reach hG hm hK))).or
    (Measurable.exists fun l => measurable_const.and (measurable_exists_reach hG hm hK)).not

/-- Membership in the family of `y` is a Borel condition. -/
theorem measurable_family (hG : R.IsGraph G) (hm : Measurable m) (hK : Measurable fun q : α × X => q.2 ∈ K q.1) :
    Measurable fun q : (α × X) × X => q.2 ∈ Family G m (K q.1.1) k q.1.2 := by
  classical
  let F : ℕ → (ℕ → X) → Set X := fun N p => {z | ∃ i ≤ N, p i = z}
  have h : (fun q : (α × X) × X => q.2 ∈ Family G m (K q.1.1) k q.1.2) =
      fun q => ∃ N, ∃ p : ℕ → X, (∀ i ≤ N, R.r q.1.2 (p i)) ∧ (IsFamily G m (K q.1.1) k q.1.2 (F N p) ∧ q.2 ∈ F N p) := by
    funext q
    refine propext ⟨?_, fun ⟨N, p, _, h1, h2⟩ => h1.le h2⟩
    rintro ⟨S, hS : IsFamily G m (K q.1.1) k q.1.2 S, hq⟩
    obtain ⟨n, f, -, hf⟩ := (hS.finite hG).fin_param
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · obtain ⟨i, -⟩ := (hf ▸ hq : q.2 ∈ range f)
        exact i.elim0
      · exact h0
    have hF : F (n - 1) (fun i => f ⟨i % n, Nat.mod_lt i hn⟩) = S := by
      rw [← hf]
      ext z
      constructor
      · rintro ⟨i, -, rfl⟩; exact mem_range_self _
      · rintro ⟨i, rfl⟩
        exact ⟨i, by omega, by simp only [Nat.mod_eq_of_lt i.2]⟩
    refine ⟨n - 1, _, fun i hi => ?_, hF ▸ hS, hF ▸ hq⟩
    have h1 : f ⟨i % n, Nat.mod_lt i hn⟩ ∈ S := hf ▸ mem_range_self _
    obtain ⟨a, -, -, -, -, h2, -⟩ := hS.paths _ h1
    exact h2.rel hG
  rw [h]
  refine Measurable.exists fun N => ?_
  have hp : ∀ i, Measurable fun q : ((α × X) × X) × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have hy : Measurable fun q : ((α × X) × X) × (ℕ → X) => q.1.1.2 := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have ha : Measurable fun q : ((α × X) × X) × (ℕ → X) => q.1.1.1 := measurable_fst.comp (measurable_fst.comp measurable_fst)
  refine R.measurable_exists_path (Q := fun (q : (α × X) × X) p => IsFamily G m (K q.1.1) k q.1.2 (F N p) ∧ q.2 ∈ F N p) N
    (measurable_snd.comp measurable_fst) ?_ ?_
  · refine Measurable.and ?_ (Measurable.exists fun i => measurable_const.and ((hp i).eq (measurable_snd.comp measurable_fst)))
    have h1 : (fun q : ((α × X) × X) × (ℕ → X) => IsFamily G m (K q.1.1.1) k q.1.1.2 (F N q.2)) = fun q =>
        (∀ i, i ≤ N → q.2 i ∈ K q.1.1.1) ∧ ∀ i, i ≤ N → ∃ a b, Even a ∧ Odd b ∧ (∃ n, a + b + n ≤ 2 * k + 1 ∧
          eDist G m (K q.1.1.1) q.1.1.2 ≤ n) ∧ Reach G m (insert q.1.1.2 (F N q.2)) a q.1.1.2 (q.2 i) ∧
          Reach G m (insert q.1.1.2 (F N q.2)) b q.1.1.2 (q.2 i) := by
      funext q
      refine propext ⟨fun h1 => ⟨fun i hi => h1.subset ⟨i, hi, rfl⟩, fun i hi => ?_⟩, fun h1 => ⟨?_, ?_⟩⟩
      · obtain ⟨a, b, h2, h3, h4, h5, h6⟩ := h1.paths _ ⟨i, hi, rfl⟩
        exact ⟨a, b, h2, h3, ⟨_, h4, le_rfl⟩, h5, h6⟩
      · rintro _ ⟨i, hi, rfl⟩; exact h1.1 i hi
      · rintro _ ⟨i, hi, rfl⟩
        obtain ⟨a, b, h2, h3, ⟨n, h4, h5⟩, h6⟩ := h1.2 i hi
        exact ⟨a, b, h2, h3, by omega, h6⟩
    rw [h1]
    have hins : Measurable fun q : (((α × X) × X) × (ℕ → X)) × X => q.2 ∈ insert q.1.1.1.2 (F N q.1.2) := by
      refine (measurable_snd.eq (hy.comp measurable_fst)).or (Measurable.exists fun i => measurable_const.and ?_)
      exact ((hp i).comp measurable_fst).eq measurable_snd
    refine (Measurable.forall fun i => measurable_const.imp (hK.comp (ha.prodMk (hp i)))).and
      (Measurable.forall fun i => measurable_const.imp (Measurable.exists fun a => Measurable.exists fun b =>
        measurable_const.and (measurable_const.and (Measurable.and (Measurable.exists fun n => measurable_const.and
          ((measurable_eDist_le hG hm hK n).comp (ha.prodMk hy))) (Measurable.and ?_ ?_)))))
    · exact measurable_reach hG hm hins hy (hp i)
    · exact measurable_reach hG hm hins hy (hp i)
  · rintro q p p' h1 h2
    have : F N p = F N p' := by
      ext z; exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [← h1 i hi, h]⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [h1 i hi, h]⟩⟩
    rwa [← this]

end Paper10
