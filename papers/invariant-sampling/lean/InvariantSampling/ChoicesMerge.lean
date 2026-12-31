import InvariantSampling.ChoicesDefs
import InvariantSampling.ChoicesFinite
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! §2, Lemma 1. The sets bounding the old and new cells need not be
symmetric here. We explicitly invert the last step when returning from
a representative. Adding the identity to each test makes it possible to
test the whole window by comparisons with its center. -/

namespace InvariantSampling.Choices

open Finset
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G]

/-- Test the translates containing all potential old representatives. -/
def window (L S : Finset G) : Finset G :=
  insert 1 ((L ×ˢ S).image fun a => a.1 * a.2)

/-- Old displacement, one partition move, then an old displacement backwards. -/
def advance (L B : Finset G) : Finset G :=
  insert 1 (((L ×ˢ B) ×ˢ L).image fun a => a.2⁻¹ * a.1.2 * a.1.1)

variable [MulAction G X] [MeasurableSpace X]

private def Supported (D : Finset G) (F : BorelEq X) : Prop :=
  ∀ x y, F.rel x y → ∃ g ∈ D, g • x = y

private theorem Supported.finite {D : Finset G} {F : BorelEq X} (h : Supported D F)
    (x : X) : {y | F.rel x y}.Finite := by
  refine (D.image (fun g => g • x)).finite_toSet.subset ?_
  intro y hy
  exact mem_image.mpr (h x y hy)

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

private theorem representative {D : Finset G} (F : BorelEq X) (h : Supported D F) :
    ∃ r : X → X, Measurable r ∧ (∀ x, F.rel x (r x)) ∧
      (∀ x y, F.rel x y → r x = r y) := by
  obtain ⟨f,hf⟩ := MeasureTheory.exists_measurableEmbedding_real X
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let P (n : ℕ) (x : X) := F.rel x (e n • x) ∧
    ∀ g : G, F.rel x (g • x) → f (e n • x) ≤ f (g • x)
  have ex (x : X) : ∃ n, P n x := by
    let C := (h.finite x).toFinset
    have hn : C.Nonempty := ⟨x, (Set.Finite.mem_toFinset _).mpr (F.equiv.refl x)⟩
    obtain ⟨y,hy,min⟩ := C.exists_min_image f hn
    have hxy : F.rel x y := (Set.Finite.mem_toFinset _).mp hy
    obtain ⟨g,_,hg⟩ := h x y hxy
    obtain ⟨n,rfl⟩ := he g
    refine ⟨n, ?_⟩
    unfold P
    rw [hg]
    exact ⟨hxy, fun a ha => min _ ((Set.Finite.mem_toFinset _).mpr ha)⟩
  have rel (g : G) : Measurable (fun x => F.rel x (g • x)) :=
    F.borel.comp (measurable_id.prodMk (measurable_const_smul g))
  have val (g : G) : Measurable (fun x : X => f (g • x)) :=
    hf.measurable.comp (measurable_const_smul g)
  have hm (n : ℕ) : MeasurableSet {x | P n x} :=
    ((rel (e n)).and (Measurable.forall fun g =>
      (rel g).imp (measurableSet_le (val (e n)) (val g)).mem)).setOf
  let r := fun x => e (Nat.find (ex x)) • x
  have hr (x : X) : P (Nat.find (ex x)) x := Nat.find_spec (ex x)
  have least (x y : X) (a : F.rel x y) : f (r x) ≤ f (r y) :=
    by
      have hxy : F.rel x (r y) := F.equiv.trans a (hr y).1
      obtain ⟨g,_,hg⟩ := h _ _ hxy
      have le := (hr x).2 g (by rwa [hg])
      rwa [hg] at le
  refine ⟨r, ?_, fun x => (hr x).1, fun x y a => hf.injective
    (le_antisymm (least x y a) (least y x (F.equiv.symm a)))⟩
  exact Measurable.find (f := fun n (x : X) => e n • x) (p := P)
    (fun n => measurable_const_smul (e n)) hm ex

variable (L : ℕ → Finset G) (P : ℕ → Family G X)
  (s : ∀ n, X → Fin (P n).d)

private structure Stage (n : ℕ) where
  F : BorelEq X
  bound : Supported (L n) F
  tails : ∀ x y, F.rel x y → ∀ i ≥ n, s i x = s i y

omit [Countable G] [MeasurableConstSMul G X] in
private def first (zero : L 0 = {1}) : Stage L P s 0 where
  F := ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩,
    measurable_fst.eq measurable_snd⟩
  bound := by
    intro x y h
    exact ⟨1, by simp [zero], (one_smul _ _).trans h⟩
  tails := fun _ _ h i _ => congrArg (s i) h

variable (S : ℕ → Finset G)

private theorem next_stage
    (update : ∀ n, L (n+1) = advance (L n) (P n).moves)
    (hs : ∀ i, Measurable (s i)) (n : ℕ) (old : Stage L P s n) :
    ∃ new : Stage L P s (n+1),
    (∀ x y, old.F.rel x y → new.F.rel x y) ∧
    ∀ x y z, (∃ a ∈ S n, a • x = y) → (∃ b ∈ S n, b • x = z) →
      (∀ i ≥ n, s i x = s i y) → (∀ i ≥ n, s i x = s i z) →
      s n x ∉ (P n).bad (window (L n) (S n)) x → new.F.rel y z := by
  obtain ⟨r,hr,here,agree⟩ := representative old.F old.bound
  let p (x : X) := (P n).name (s n x) (r x)
  have hp : Measurable p := by
    have h : Measurable (fun z : X × Fin (P n).d => (P n).name z.2 z.1) :=
      measurable_from_prod_countable_left (P n).borel
    exact h.comp (hr.prodMk (hs n))
  let R (x y : X) := (∀ i ≥ n, s i x = s i y) ∧ p x = p y
  have he : Equivalence R :=
    ⟨fun _ => ⟨fun _ _ => rfl,rfl⟩,
     fun a => ⟨fun i hi => (a.1 i hi).symm, a.2.symm⟩,
     fun a b => ⟨fun i hi => (a.1 i hi).trans (b.1 i hi), a.2.trans b.2⟩⟩
  have hm : Measurable (fun z : X × X => R z.1 z.2) :=
    (Measurable.forall fun i => measurable_const.imp
      (((hs i).comp measurable_fst).eq ((hs i).comp measurable_snd))).and
        ((hp.comp measurable_fst).eq (hp.comp measurable_snd))
  let F : BorelEq X := ⟨R,he,hm⟩
  have bound : Supported (L (n+1)) F := by
    intro x y h
    change R x y at h
    obtain ⟨a,ha,hx⟩ := old.bound _ _ (here x)
    obtain ⟨b,hb,hy⟩ := old.bound _ _ (here y)
    have eq : (P n).name (s n x) (r x) = (P n).name (s n x) (r y) := by
      exact h.2.trans (by unfold p; rw [h.1 n le_rfl])
    obtain ⟨g,hg,hg'⟩ := (P n).bound _ _ _ eq
    rw [update]
    refine ⟨b⁻¹ * g * a, mem_insert_of_mem (mem_image.mpr
      ⟨((a,g),b),mem_product.mpr ⟨mem_product.mpr ⟨ha,hg⟩,hb⟩,rfl⟩), ?_⟩
    rw [mul_smul, hx, mul_smul, hg', ← hy, inv_smul_smul]
  refine ⟨⟨F,bound,fun _ _ h i hi => h.1 i (Nat.le_of_succ_le hi)⟩, ?_, ?_⟩
  · intro x y h
    refine ⟨old.tails x y h, ?_⟩
    unfold p
    rw [old.tails x y h n le_rfl, agree x y h]
  · intro x y z hy hz ty tz good
    have key (u : X) (hu : ∃ a ∈ S n, a • x = u) (tu : ∀ i ≥ n, s i x = s i u) :
        (P n).name (s n x) x = p u := by
      obtain ⟨a,ha,ha'⟩ := hu
      obtain ⟨b,hb,hb'⟩ := old.bound _ _ (here u)
      have inTest : b * a ∈ window (L n) (S n) :=
        mem_insert_of_mem (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩)
      by_contra fail
      apply good
      refine mem_filter.mpr ⟨mem_univ _,b * a,inTest,?_⟩
      rw [mul_smul,ha',hb']
      unfold p at fail
      rw [← tu n le_rfl] at fail
      exact fail
    exact ⟨fun i hi => (ty i hi).symm.trans (tz i hi),
      (key _ hy ty).symm.trans (key _ hz tz)⟩

/-- Lemma 1. A single successful point per orbit suffices. No assumption
about the frequency of successful times is needed beyond unboundedness. -/
theorem merging
    (zero : L 0 = {1})
    (update : ∀ n, L (n+1) = advance (L n) (P n).moves)
    (exhaust : ∀ g : G, ∃ N, ∀ n ≥ N, g ∈ S n)
    (hs : ∀ i, Measurable (s i)) (coh : Coherent G s)
    (succ : Success G (fun n => (P n).bad (window (L n) (S n))) s) :
    Hyperfinite G X := by
  let step := next_stage L P s S update hs
  let st : ∀ n, Stage L P s n := Nat.rec (first L P s zero)
    fun n old => (step n old).choose
  refine ⟨fun n => (st n).F, fun n => (st n).bound.finite,
    fun n => (step n (st n)).choose_spec.1, ?_⟩
  intro y z
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨x,⟨a,ha⟩,win⟩ := succ y
    have hb : (g * a) • x = z := by rw [mul_smul,ha,hg]
    obtain ⟨i,ti⟩ := coh x y ⟨a,ha⟩
    obtain ⟨j,tj⟩ := coh x z ⟨g*a,hb⟩
    obtain ⟨u,hu⟩ := exhaust a
    obtain ⟨v,hv⟩ := exhaust (g*a)
    obtain ⟨n,hn,good⟩ := win (max (max i j) (max u v))
    refine ⟨n+1, (step n (st n)).choose_spec.2 x y z
      ⟨a,hu n (by omega),ha⟩ ⟨g*a,hv n (by omega),hb⟩ ?_ ?_ good⟩
    · exact fun k hk => ti k (by omega)
    · exact fun k hk => tj k (by omega)
  · rintro ⟨n,h⟩
    obtain ⟨g,_,hg⟩ := (st n).bound y z h
    exact ⟨g,hg⟩

/-- Every bounded Borel equivalence relation can be presented as a partition by
equality of Borel names. The converse holds for any such Borel name. -/
theorem presentation (D : Finset G) (R : BorelEq X)
    (h : ∀ x y, R.rel x y → ∃ g ∈ D, g • x = y) :
    ∃ r : X → X, Measurable r ∧ ∀ x y, R.rel x y ↔ r x = r y := by
  obtain ⟨r,hr,here,agree⟩ := representative R (D := D) h
  refine ⟨r,hr,fun x y => ⟨agree x y,fun eq => ?_⟩⟩
  exact R.equiv.trans (here x) (R.equiv.symm (by rw [eq]; exact here y))

/-- Lemma 1 stated for an arbitrary family of Borel equivalence relations.
The tests compare each translate with x since the identity is included. -/
theorem lemma1 (B : ℕ → Finset G) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (R : ∀ n, Fin (d n) → BorelEq X)
    (bd : ∀ n a x y, (R n a).rel x y → ∃ g ∈ B n, g • x = y)
    (zero : L 0 = {1}) (update : ∀ n, L (n+1) = advance (L n) (B n))
    (exhaust : ∀ g : G, ∃ N, ∀ n ≥ N, g ∈ S n)
    (v : ∀ n, X → Fin (d n)) (hv : ∀ i, Measurable (v i)) (coh : Coherent G v)
    (succ : ∀ y, ∃ x, SameOrbit G x y ∧ ∀ N : ℕ, ∃ n ≥ N,
      ∀ t ∈ window (L n) (S n), (R n (v n x)).rel x (t • x)) :
    Hyperfinite G X := by
  choose r hr hrel using fun n a => presentation (B n) (R n a) (bd n a)
  let P' (n : ℕ) : Family G X :=
    ⟨d n, hd n, r n, hr n, B n,
      fun a x y eq => bd n a x y ((hrel n a x y).mpr eq)⟩
  refine merging L P' v S zero update exhaust hv coh ?_
  intro y
  obtain ⟨x,hx,win⟩ := succ y
  refine ⟨x,hx,fun N => ?_⟩
  obtain ⟨n,hn,h⟩ := win N
  refine ⟨n, hn, fun bad => ?_⟩
  obtain ⟨t,ht,ne⟩ := (mem_filter.mp bad).2
  exact ne ((hrel n _ _ _).mp (h t ht))

omit [Countable G] [MeasurableConstSMul G X] in
/-- A partition specified by a Borel name gives a Borel equivalence relation. -/
def Family.relation (p : Family G X) (a : Fin p.d) : BorelEq X where
  rel x y := p.name a x = p.name a y
  equiv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  borel := ((p.borel a).comp measurable_fst).eq ((p.borel a).comp measurable_snd)

omit [Countable G] [MeasurableConstSMul G X] in
theorem Family.good (p : Family G X) (T : Finset G) (x : X) (a : Fin p.d) :
    a ∉ p.bad T x ↔ ∀ t ∈ T, (p.relation a).rel x (t • x) := by
  simp [bad, relation]

end

end InvariantSampling.Choices
