import PolycyclicQuotients.Induction
import PolycyclicQuotients.Terms
import FiniteSeries.Exhaustion

/-! # Section 1: the terms of the two main theorems

The definitions of FC-groups, locally finite groups, factors, the condition (1) and slow series are
in `PolycyclicQuotients.Terms`. The theorems below unfold the other terms and prove the remarks on
(1). The theorems themselves are in `Printed/Main.lean`. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries FiniteSeries.Paint
open scoped Classical commutatorElement

/-- The definition of a hyperfinite action. -/
theorem hyperfinite_iff (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] :
    Hyperfinite G X ↔ ∃ R : ℕ → X → X → Prop, (∀ n, Equivalence (R n)) ∧
      (∀ n, MeasurableSet {z : X × X | R n z.1 z.2}) ∧ (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧ ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, R n x y :=
  ⟨fun ⟨F,fin,up,all⟩ => ⟨fun n => (F n).r,fun n => (F n).iseqv,
      fun n => measurableSet_setOfPred.mpr (F n).test,fin,up,all⟩,
    fun ⟨R,eq,br,fin,up,all⟩ =>
      ⟨fun n => ⟨⟨R n,eq n⟩,measurableSet_setOfPred.mp (br n)⟩,fin,up,all⟩⟩

/-! ### Polycyclic groups -/

/-- The definition of a polycyclic group. It has a series `⊤ = S 0 ≥ S 1 ≥ ⋯ ≥ S n = ⊥` in which
every term is normal in the term before it, with a cyclic factor. -/
theorem polycyclic_iff (G : Type) [Group G] : Polycyclic G ↔ ∃ (n : ℕ) (S : ℕ → Subgroup G),
    S 0 = ⊤ ∧ S n = ⊥ ∧ ∀ i < n, S (i+1) ≤ S i ∧
      ∃ _ : ((S (i+1)).subgroupOf (S i)).Normal, IsCyclic (S i ⧸ (S (i+1)).subgroupOf (S i)) := by
  constructor
  · intro p
    induction p with
    | trivial G => exact ⟨0,fun _ => ⊥,Subsingleton.elim _ _,rfl,fun i hi => by omega⟩
    | @step G _ N nm cyc q ih =>
      obtain ⟨n,S,top,bot,st⟩ := ih
      refine ⟨n+1,fun i => i.casesOn ⊤ fun i => (S i).map N.subtype,rfl,?_,fun i hi => ?_⟩
      · change (S n).map N.subtype = ⊥
        rw [bot,Subgroup.map_bot]
      rcases i with _|i
      · change (S 0).map N.subtype ≤ ⊤ ∧ ∃ _ : (((S 0).map N.subtype).subgroupOf ⊤).Normal,
          IsCyclic ((⊤ : Subgroup G) ⧸ ((S 0).map N.subtype).subgroupOf ⊤)
        rw [top,← MonoidHom.range_eq_map,Subgroup.range_subtype]
        refine ⟨le_top,inferInstance,?_⟩
        refine isCyclic_of_surjective (QuotientGroup.map N (N.subgroupOf ⊤)
          (Subgroup.topEquiv (G := G)).symm.toMonoidHom fun g hg => hg) ?_
        exact QuotientGroup.map_surjective_of_surjective _ _ _
          (QuotientGroup.mk_surjective.comp (Subgroup.topEquiv (G := G)).symm.surjective) _
      · obtain ⟨le,nm',cyc'⟩ := st i (by omega)
        change (S (i+1)).map N.subtype ≤ (S i).map N.subtype ∧
          ∃ _ : (((S (i+1)).map N.subtype).subgroupOf ((S i).map N.subtype)).Normal,
            IsCyclic ((S i).map N.subtype ⧸
              ((S (i+1)).map N.subtype).subgroupOf ((S i).map N.subtype))
        let f := N.subtype.subgroupMap (S i)
        have sur : Function.Surjective f := N.subtype.subgroupMap_surjective (S i)
        have e : ((S (i+1)).map N.subtype).subgroupOf ((S i).map N.subtype) =
            ((S (i+1)).subgroupOf (S i)).map f := by
          ext ⟨g,hg⟩
          constructor
          · rintro ⟨a,ha,e⟩
            exact ⟨⟨a,le ha⟩,ha,Subtype.ext e⟩
          · rintro ⟨a,ha,e⟩
            exact ⟨a.val,ha,congrArg Subtype.val e⟩
        have nm'' : (((S (i+1)).map N.subtype).subgroupOf ((S i).map N.subtype)).Normal := by
          rw [e]
          exact nm'.map f sur
        refine ⟨Subgroup.map_mono le,nm'',isCyclic_of_surjective
          (QuotientGroup.map ((S (i+1)).subgroupOf (S i)) _ f ?_) ?_⟩
        · rw [e]
          exact Subgroup.le_comap_map _ _
        · exact QuotientGroup.map_surjective_of_surjective _ _ _
            (QuotientGroup.mk_surjective.comp sur) _
  · rintro ⟨n,S,top,bot,st⟩
    induction n generalizing G with
    | zero =>
      have : Subsingleton G := (Subgroup.subsingleton_iff).mp
        ⟨fun a b => by
          have t (a : Subgroup G) : a = ⊥ := eq_bot_iff.mpr (le_top.trans (top.symm.trans bot).le)
          exact (t a).trans (t b).symm⟩
      exact .trivial G
    | succ n ih =>
      have anti (i : ℕ) (hi : i ≤ n) : S (i+1) ≤ S 1 := by
        induction i with
        | zero => exact le_rfl
        | succ i k => exact (st (i+1) (by omega)).1.trans (k (by omega))
      obtain ⟨-,nm,cyc⟩ := st 0 (by omega)
      have all (g : G) : g ∈ S 0 := top ▸ Subgroup.mem_top g
      have : (S 1).Normal := ⟨fun a ha g => nm.conj_mem ⟨a,all a⟩ ha ⟨g,all g⟩⟩
      have : IsCyclic (G ⧸ S 1) := isCyclic_of_surjective
        (QuotientGroup.map ((S 1).subgroupOf (S 0)) (S 1) (S 0).subtype fun g hg => hg)
        (QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp
          fun g => ⟨⟨g,all g⟩,rfl⟩) _)
      refine .step (S 1) (ih (S 1) (fun i => (S (i+1)).subgroupOf (S 1)) ?_ ?_ fun i hi => ?_)
      · exact Subgroup.subgroupOf_self _
      · rw [bot,Subgroup.bot_subgroupOf]
      · obtain ⟨le,nm',cyc'⟩ := st (i+1) (by omega)
        have le' := anti i (by omega)
        let f : S (i+1) →* (S (i+1)).subgroupOf (S 1) :=
          (Subgroup.subgroupOfEquivOfLe le').symm.toMonoidHom
        have sur : Function.Surjective f := (Subgroup.subgroupOfEquivOfLe le').symm.surjective
        have e : ((S (i+1+1)).subgroupOf (S 1)).subgroupOf ((S (i+1)).subgroupOf (S 1)) =
            ((S (i+1+1)).subgroupOf (S (i+1))).map f := by
          ext ⟨⟨g,h1⟩,hg⟩
          constructor
          · intro h
            exact ⟨⟨g,hg⟩,h,rfl⟩
          · rintro ⟨a,ha,e⟩
            have e : a.val = g := congrArg (fun u => u.val.val) e
            exact (show g ∈ S (i+1+1) from e ▸ ha)
        have nm'' : (((S (i+1+1)).subgroupOf (S 1)).subgroupOf
            ((S (i+1)).subgroupOf (S 1))).Normal := by
          rw [e]
          exact nm'.map f sur
        refine ⟨fun g hg => le hg,nm'',isCyclic_of_surjective
          (QuotientGroup.map ((S (i+1+1)).subgroupOf (S (i+1))) _ f ?_) ?_⟩
        · rw [e]
          exact Subgroup.le_comap_map _ _
        · exact QuotientGroup.map_surjective_of_surjective _ _ _
            (QuotientGroup.mk_surjective.comp sur) _

/-- The definition of a virtually polycyclic group. -/
theorem virtually_polycyclic_iff (G : Type) [Group G] :
    VirtuallyPolycyclic G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ Polycyclic H := Iff.rfl

/-- The definition of a locally virtually polycyclic group. -/
theorem local_iff (Q : Type) [Group Q] :
    LocalPoly Q ↔ ∀ H : Subgroup Q, Group.FG H → VirtuallyPolycyclic H := Iff.rfl

/-! ### Finite Hirsch length -/

/-- The elements `x 1, …, x d` of an abelian group are independent: `x 1 ^ m 1 ⋯ x d ^ m d = 1` with
integers `m j` holds only if all `m j` are zero. -/
def Independent {A : Type} [Group A] {d : ℕ} (x : Fin d → A) : Prop :=
  ∀ m : Fin d → ℤ, (List.ofFn fun j => x j ^ m j).prod = 1 → m = 0

/-- The rational rank of the abelian group `A` is `d`: this is the largest number of independent
elements. -/
def RationalRank (A : Type) [Group A] (d : ℕ) : Prop :=
  IsGreatest {d | ∃ x : Fin d → A, Independent x} d

/-- Independent elements stay independent if the first one is left out. -/
theorem independent_tail {A : Type} [Group A] {d : ℕ} {x : Fin (d+1) → A} (h : Independent x) :
    Independent fun j : Fin d => x j.succ := by
  intro m e
  have := h (Fin.cons 0 m) (by
    rw [List.ofFn_succ,List.prod_cons,Fin.cons_zero,zpow_zero,one_mul]
    simpa only [Fin.cons_succ] using e)
  funext j
  simpa using congrFun this j.succ

theorem independent_le {A : Type} [Group A] {d e : ℕ} (le : d ≤ e) :
    (∃ x : Fin e → A, Independent x) → ∃ x : Fin d → A, Independent x := by
  induction e,le using Nat.le_induction with
  | base => exact id
  | succ e _ ih => exact fun ⟨x,h⟩ => ih ⟨_,independent_tail h⟩

/-- The proofs use the rational rank of a factor in the form `RankLE`. -/
theorem rankLE_iff {G : Type} [Group G] (N M : Subgroup G) [N.Normal] (d : ℕ) :
    RankLE N M d ↔ ∀ e, (∃ x : Fin e → Factor N M, Independent x) → e ≤ d := by
  have red {k : ℕ} (y : Fin k → G) (hy : ∀ j, y j ∈ M) (m : Fin k → ℤ) :
      (List.ofFn fun j => ((⟨y j,hy j⟩ : M) : Factor N M) ^ m j).prod = 1 ↔
        (List.ofFn fun j => y j ^ m j).prod ∈ N := by
    have a := map_powers (QuotientGroup.mk' (N.subgroupOf M)) (fun j => (⟨y j,hy j⟩ : M)) m
    have b := map_powers M.subtype (fun j => (⟨y j,hy j⟩ : M)) m
    have c : ((List.ofFn fun j => (⟨y j,hy j⟩ : M) ^ m j).prod : Factor N M) = 1 ↔
        (List.ofFn fun j => (⟨y j,hy j⟩ : M) ^ m j).prod ∈ N.subgroupOf M :=
      QuotientGroup.eq_one_iff _
    rw [Subgroup.mem_subgroupOf] at c
    exact (Eq.congr_left a.symm).trans (c.trans (by rw [show ((List.ofFn fun j =>
      (⟨y j,hy j⟩ : M) ^ m j).prod).val = (List.ofFn fun j => y j ^ m j).prod from b]))
  constructor
  · intro h e ex
    by_contra no
    obtain ⟨x,hx⟩ := independent_le (show d+1 ≤ e by omega) ex
    choose y hy using fun j => QuotientGroup.mk_surjective (x j)
    obtain ⟨m,ne,hm⟩ := h (fun j => (y j).val) fun j => (y j).property
    refine ne (hx m ?_)
    rw [← (red _ (fun j => (y j).property) m)] at hm
    simpa only [Subtype.coe_eta,hy] using hm
  · intro h y hy
    by_contra no
    push Not at no
    have := h (d+1) ⟨fun j => ((⟨y j,hy j⟩ : M) : Factor N M),fun m e => by
      by_contra ne
      exact no m ne ((red y hy m).mp e)⟩
    omega

/-- An abelian group has a finite rational rank if there is a bound for the number of independent
elements. -/
theorem rank_exists {A : Type} [Group A] {d : ℕ}
    (h : ∀ e, (∃ x : Fin e → A, Independent x) → e ≤ d) : ∃ e ≤ d, RationalRank A e := by
  have ne : {e | ∃ x : Fin e → A, Independent x}.Nonempty :=
    ⟨0,Fin.elim0,fun m _ => Subsingleton.elim _ _⟩
  have bd : BddAbove {e | ∃ x : Fin e → A, Independent x} := ⟨d,fun e he => h e he⟩
  have m := Nat.sSup_mem ne bd
  exact ⟨_,h _ m,m,fun e he => le_csSup bd he⟩

/-- The definition of a group of finite Hirsch length. -/
theorem finite_hirsch_iff (H : Type) [Group H] : FiniteHirsch H ↔
    ∃ (n : ℕ) (M : ℕ → Subgroup H) (_ : ∀ i, (M i).Normal), Finite (H ⧸ M 0) ∧ M n = ⊥ ∧
      (∀ i, M (i+1) ≤ M i) ∧ ∀ i < n, (∀ a b : Factor (M (i+1)) (M i), a*b = b*a) ∧
        ∃ d, RationalRank (Factor (M (i+1)) (M i)) d := by
  constructor
  · rintro ⟨n,M,nm,d,fin,bot,down,fac⟩
    refine ⟨n,M,nm,fin,bot,down,fun i hi => ⟨(comm_iff _ _).mpr (fac i hi).1,?_⟩⟩
    obtain ⟨e,-,he⟩ := rank_exists ((rankLE_iff _ _ _).mp (fac i hi).2)
    exact ⟨e,he⟩
  · rintro ⟨n,M,nm,fin,bot,down,fac⟩
    choose d hd using fun i : Fin n => (fac i.val i.isLt).2
    refine ⟨n,M,nm,fun i => if h : i < n then d ⟨i,h⟩ else 0,fin,bot,down,
      fun i hi => ⟨(comm_iff _ _).mp (fac i hi).1,(rankLE_iff _ _ _).mpr fun e he => ?_⟩⟩
    change e ≤ if h : i < n then d ⟨i,h⟩ else 0
    rw [dite_eq_left hi]
    exact (hd ⟨i,hi⟩).2 he

/-- The definition of a group that is locally of finite Hirsch length. -/
theorem local_hirsch_iff (Q : Type) [Group Q] :
    LocalHirsch Q ↔ ∀ H : Subgroup Q, Group.FG H → FiniteHirsch H := Iff.rfl

/-- Virtually polycyclic groups are of finite Hirsch length. -/
theorem polycyclic_hirsch (H : Type) [Group H] (h : VirtuallyPolycyclic H) : FiniteHirsch H :=
  h.finiteHirsch

/-- Locally virtually polycyclic groups are locally of finite Hirsch length. -/
theorem local_polycyclic_hirsch (Q : Type) [Group Q] (h : LocalPoly Q) : LocalHirsch Q := h.hirsch

/-! ### Condition (1) -/

/-- The number `E_k(a)` is `tower a k`. -/
theorem tower_iff (a k : ℕ) : tower a 0 = a ∧ tower a (k+1) = 2^tower a k := ⟨rfl,rfl⟩

/-- The number `log* a` is the least `k` with `a ≤ E_k(1)`. -/
theorem star_iff (a : ℕ) : IsLeast {k | a ≤ tower 1 k} (logStar a) :=
  ⟨star_le.mp le_rfl,fun _ => star_le.mpr⟩

variable {G : Type} [Group G]

/-- Condition (1) holds for a factor `M/N` with finite conjugacy classes. Here `M` lies in the
locally finite normal subgroup `L`. -/
theorem condition1_fc (L N M : Subgroup G) [L.Normal] [N.Normal] [M.Normal]
    (loc : LocallyFiniteGroup L) (le : M ≤ L) (fc : FCGroup (Factor N M)) : Growth N M :=
  growth_fc loc le N fc

/-- Condition (1) holds for a factor `M/N` if the orders of the groups in (1) are at most `E_k(i)`
for a number `k` that does not depend on `i`. -/
theorem condition1_bound (N M : Subgroup G) [N.Normal] (h : ∀ C S : Finset G, (∀ u ∈ C, u ∈ M) →
    1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) →
    ∃ k, ∀ i, Nat.card ((conjugates C S i).map (QuotientGroup.mk' N)) ≤ tower i k) :
    Growth N M := growth_bound N M h

/-! ### Condition (a) -/

/-- The group `H` has normal subgroups `H ≥ M 0 ≥ M 1 ≥ ⋯ ≥ M m = 1` as in condition (a) of
Theorem 2. -/
def HasSeries (H : Type) [Group H] : Prop :=
  ∃ (m : ℕ) (M : ℕ → Subgroup H) (_ : ∀ i, (M i).Normal),
    (∀ i, M (i+1) ≤ M i) ∧ M m = ⊥ ∧ Finite (H ⧸ M 0) ∧ ∀ i < m,
      ((∀ a b : Factor (M (i+1)) (M i), a*b = b*a) ∧
        ∃ d, RationalRank (Factor (M (i+1)) (M i)) d) ∨
      (LocallyFiniteGroup (Factor (M (i+1)) (M i)) ∧
        SlowSeries ((M i).map (QuotientGroup.mk' (M (i+1)))))

/-- **Condition (a)** of Theorem 2 for the group `Q = G/N 0`. -/
def CondA (Q : Type) [Group Q] : Prop := ∀ H : Subgroup Q, Group.FG H → HasSeries H

/-- The proofs use these series in the form `SeriesA`. -/
theorem series_iff (H : Type) [Group H] : HasSeries H ↔ SeriesA H := by
  constructor
  · rintro ⟨m,M,nm,down,bot,fin,fac⟩
    refine ⟨m,M,nm,fin,bot,down,fun i hi => (fac i hi).imp ?_ fun h =>
      (mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp h.1,h.2⟩⟩
    rintro ⟨ab,d,hd⟩
    exact ⟨(comm_iff _ _).mp ab,d,(rankLE_iff _ _ _).mpr fun _ he => hd.2 he⟩
  · rintro ⟨m,M,nm,fin,bot,down,fac⟩
    refine ⟨m,M,nm,down,bot,fin,fun i hi => (fac i hi).imp ?_ fun h => ?_⟩
    · rintro ⟨ab,d,hd⟩
      obtain ⟨e,-,he⟩ := rank_exists ((rankLE_iff _ _ _).mp hd)
      exact ⟨(comm_iff _ _).mpr ab,e,he⟩
    · obtain ⟨a,b⟩ := (mild_iff _).mp h
      exact ⟨(locallyFinite_factor _ _).mpr a,b⟩

theorem condA_iff (Q : Type) [Group Q] : CondA Q ↔ LocalA Q :=
  forall_congr' fun H => imp_congr Iff.rfl (series_iff H)

/-- Condition (a) holds if the group is locally of finite Hirsch length. -/
theorem condA_hirsch (Q : Type) [Group Q] (h : LocalHirsch Q) : CondA Q :=
  (condA_iff Q).mpr h.localA

end PolycyclicQuotients.Printed
