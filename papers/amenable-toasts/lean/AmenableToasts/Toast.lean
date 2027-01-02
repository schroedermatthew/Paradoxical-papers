import AmenableToasts.Merging

/-! # Toasts for an action

A toast is a sequence of Borel families of finite cells. The cells of one stage are apart, and a
cell of an earlier stage that comes near a cell of a later stage lies inside it with a margin. Here
one sequence serves all finite sets of group elements. For each finite set the conditions hold from
some stage on. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves)

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

variable (G) in
/-- **A toast for the action**, the conditions (T0), (T1) and (T2) of the paper. The class of `x`
under `K n` is the cell of stage `n` that contains `x`, and it is empty if there is no such cell. -/
structure Toast (K : ℕ → X → X → Prop) : Prop where
  family : ∀ n, Family (K n)
  bounded : ∀ n, ∃ D : Finset G, ∀ x y, K n x y → Adj D x y
  apart : ∀ F : Finset G, ∃ N, ∀ n ≥ N, ∀ x y, K n x x → K n y y → Adj F x y → K n x y
  nest : ∀ F : Finset G, ∃ N, ∀ m ≥ N, ∀ n > m, ∀ a a' b c, K m a a' → K n b b → Adj F a b →
    Adj F a' c → K n b c

namespace Toast
variable {K : ℕ → X → X → Prop} (t : Toast G K)
include t

theorem borel (n : ℕ) : MeasurableSet {p : X × X | K n p.1 p.2} := (t.family n).borel

theorem symm (n : ℕ) (x y : X) (h : K n x y) : K n y x := (t.family n).symm x y h

theorem trans (n : ℕ) (x y z : X) (h : K n x y) (k : K n y z) : K n x z :=
  (t.family n).trans x y z h k

end Toast

variable (G) in
/-- Condition (T3) for the point `x`. Any two points of its orbit lie together in cells of
arbitrarily late stages. -/
def Captures (K : ℕ → X → X → Prop) (x : X) : Prop :=
  ∀ g h : G, ∀ N, ∃ n ≥ N, K n (g • x) (h • x)

/-- **Lemma 5, the merging lemma.** Let `A k` be finite symmetric sets that exhaust the group, and
let `E k` be finite sets that contain `1`, such that `A (k+1)` is large compared with `A k` and `E
k`. Let `Φ k` be families of cells that are bounded by `E k`, such that no element of `A k` leads
from one cell to another. Then there is a toast that captures every point that lies in cells of
infinitely many of these families. -/
theorem lemma5 [Countable G] [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x)
    {A E : ℕ → Finset G} (symm : ∀ k, SymmMoves (A k)) (one : ∀ k, 1 ∈ E k)
    (all : ∀ g : G, ∃ k, g ∈ A k)
    (growth : ∀ k, (A k*E k*A k*A k*(A k*E k*A k))^4 ⊆ A (k+1))
    {Φ : ℕ → X → X → Prop} (family : ∀ k, Family (Φ k))
    (bounded : ∀ k x y, Φ k x y → Adj (E k) x y)
    (apart : ∀ k x y, Φ k x x → Φ k y y → Adj (A k) x y → Φ k x y) :
    ∃ K, Toast G K ∧ ∀ x : X, (∀ N, ∃ k ≥ N, Φ k x x) → Captures G K x := by
  have f : Families A E Φ :=
    { symm := symm
      one := one
      growth := growth
      bounded := fun k => ⟨(family k).borel,bounded k⟩
      rev := fun k => (family k).symm
      join := fun k => (family k).trans
      apart := fun k x y e h h' => apart k x y h h' e }
  have up : Monotone A := monotone_nat_of_le_succ fun k => by
    refine (f.inner_le k).trans ?_
    exact f.size_le (k+1)
  -- a finite set lies in all late sets of steps
  have late (F : Finset G) : ∃ N, ∀ n ≥ N, F ⊆ steps A n := by
    choose k hk using all
    refine ⟨F.sup k+1,fun n hn g hg => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact up ((Finset.le_sup (f := k) hg).trans (by omega)) (hk g)
  refine ⟨cell A Φ,⟨fun n => ⟨(f.cell_bounded hm n).borel,fun _ _ => (f.stage hm n).one_rev,
    fun _ _ _ => (f.stage hm n).one_join⟩,fun n => ⟨_,(f.cell_bounded hm n).near⟩,fun F => ?_,
    fun F => ?_⟩,fun x hx g h N => ?_⟩
  · obtain ⟨N,hN⟩ := late F
    exact ⟨N,fun n hn x y p q e => f.cell_apart hm p q (adj_mono (hN n hn) e)⟩
  · obtain ⟨N,hN⟩ := late F
    exact ⟨N,fun m hm' n hn a a' b c p q r t =>
      f.cell_nest hm hn p q (adj_mono (hN m hm') r) (adj_mono (hN m hm') t)⟩
  · obtain ⟨M,hM⟩ := late {g,h}
    obtain ⟨n,hn,p⟩ := hx (max N M)
    have sub := hM n (le_of_max_le_right hn)
    exact ⟨n,le_of_max_le_left hn,(f.stage hm n).one_of p ⟨g,sub (by simp),rfl⟩
      ⟨h,sub (by simp),rfl⟩⟩

/-- **Section 5.1. A toast gives an exhaustion by finite relations.** Cells of late stages with a
common point are nested. So the unions of finitely many stages are equivalence relations with finite
classes. -/
theorem Toast.hyperfinite [StandardBorelSpace X] {K : ℕ → X → X → Prop} (t : Toast G K)
    (all : ∀ x : X, Captures G K x) :
    ∃ P : ℕ → X → X → Prop, (∀ n, Equivalence (P n)) ∧
      (∀ n, MeasurableSet {p : X × X | P n p.1 p.2}) ∧ (∀ n x, {y | P n x y}.Finite) ∧
      (∀ n x y, P n x y → P (n+1) x y) ∧ ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, P n x y := by
  obtain ⟨N,hN⟩ := t.nest {1}
  have self (x : X) : Adj ({1} : Finset G) x x := adj_self (Finset.mem_singleton_self 1) x
  -- cells with a common point are nested
  have nested {m n : ℕ} (hm : N ≤ m) (h : m < n) {x y z : X} (p : K m x y) (q : K n y z) :
      K n x z :=
    t.trans _ _ _ _ (t.symm _ _ _ (hN m hm n h y x y x (t.symm _ _ _ p)
      (t.trans _ _ _ _ q (t.symm _ _ _ q)) (self y) (self x))) q
  refine ⟨fun n x y => x = y ∨ ∃ m, (N ≤ m ∧ m ≤ n) ∧ K m x y,fun n => ⟨fun _ => Or.inl rfl,?_,?_⟩,
    fun n => ?_,fun n x => ?_,?_,fun x y => ⟨?_,?_⟩⟩
  · rintro x y (h|⟨m,hm,h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨m,hm,t.symm _ _ _ h⟩
  · rintro x y z (rfl|⟨m,hm,h⟩) (rfl|⟨m',hm',h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m',hm',h'⟩
    · exact Or.inr ⟨m,hm,h⟩
    · rcases lt_trichotomy m m' with l|rfl|l
      · exact Or.inr ⟨m',hm',nested hm.1 l h h'⟩
      · exact Or.inr ⟨m,hm,t.trans _ _ _ _ h h'⟩
      · exact Or.inr ⟨m,hm,t.symm _ _ _ (nested hm'.1 l (t.symm _ _ _ h') (t.symm _ _ _ h))⟩
  · have e : {p : X × X | p.1 = p.2 ∨ ∃ m, (N ≤ m ∧ m ≤ n) ∧ K m p.1 p.2} =
        {p | p.1 = p.2} ∪ ⋃ (m : ℕ) (_ : N ≤ m ∧ m ≤ n), {p | K m p.1 p.2} := by
      ext p
      simp
    rw [e]
    exact (measurableSet_eq_fun measurable_fst measurable_snd).union
      (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => t.borel m)
  · refine ((Set.finite_singleton x).union ((Set.finite_Iic n).biUnion fun m _ =>
      (?_ : {y | K m x y}.Finite))).subset ?_
    · obtain ⟨D,hD⟩ := t.bounded m
      exact Bounded.finite ⟨t.borel m,hD⟩ x
    · rintro y (h|⟨m,hm,h⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Set.mem_biUnion (Set.mem_Iic.mpr hm.2) h)
  · rintro n x y (h|⟨m,hm,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m,⟨hm.1,hm.2.trans (Nat.le_succ n)⟩,h⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨n,hn,h⟩ := all x 1 g N
    rw [one_smul] at h
    exact ⟨n,Or.inr ⟨n,⟨hn,le_rfl⟩,h⟩⟩
  · rintro ⟨n,rfl|⟨m,-,h⟩⟩
    · exact ⟨1,one_smul _ _⟩
    · obtain ⟨D,hD⟩ := t.bounded m
      obtain ⟨g,-,e⟩ := hD x y h
      exact ⟨g,e⟩

/-! ### Finitely many toasts -/

omit [MeasurableSpace X] in
theorem Captures.smul {K : ℕ → X → X → Prop} {x : X} (k : G) :
    Captures G K (k • x) ↔ Captures G K x := by
  constructor
  · intro h g g' N
    simpa only [mul_smul,inv_smul_smul] using h (g*k⁻¹) (g'*k⁻¹) N
  · intro h g g' N
    simpa only [mul_smul] using h (g*k) (g'*k) N

theorem Toast.captures_borel [Countable G] {K : ℕ → X → X → Prop} (t : Toast G K)
    (hm : ∀ g : G, Measurable fun x : X => g • x) : MeasurableSet {x | Captures G K x} := by
  have e : {x | Captures G K x} = ⋂ (g : G) (h : G) (N : ℕ), ⋃ (n : ℕ) (_ : n ≥ N),
      {x | K n (g • x) (h • x)} := by
    ext x
    simp [Captures]
  rw [e]
  exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun h => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (t.borel n).preimage ((hm g).prodMk (hm h))

/-- **Lemma 6.** If each orbit is captured by one of finitely many toasts, then one toast captures
all orbits. On each orbit it is the first of the given toasts that captures it. -/
theorem lemma6 [Countable G] (hm : ∀ g : G, Measurable fun x : X => g • x) {J : Type*} [Finite J]
    {K : J → ℕ → X → X → Prop} (t : ∀ j, Toast G (K j)) (cover : ∀ x, ∃ j, Captures G (K j) x) :
    ∃ L, Toast G L ∧ ∀ x : X, Captures G L x := by
  have := Fintype.ofFinite J
  obtain ⟨ν,inj⟩ := exists_injective_nat J
  let First (j : J) (x : X) := Captures G (K j) x ∧ ∀ i, Captures G (K i) x → ν j ≤ ν i
  have same {i j : J} {x : X} (hi : First i x) (hj : First j x) : i = j :=
    inj (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))
  have exist (x : X) : ∃ j, First j x := by
    have ne : {m | ∃ i, Captures G (K i) x ∧ ν i = m}.Nonempty := by
      obtain ⟨j,hj⟩ := cover x
      exact ⟨ν j,j,hj,rfl⟩
    obtain ⟨j,hj,e⟩ := Nat.sInf_mem ne
    exact ⟨j,hj,fun i hi => e ▸ Nat.sInf_le ⟨i,hi,rfl⟩⟩
  have move (g : G) {j : J} {x : X} (h : First j x) : First j (g • x) :=
    ⟨(Captures.smul g).mpr h.1,fun i hi => h.2 i ((Captures.smul g).mp hi)⟩
  have along {i j : J} {n : ℕ} {x y : X} (h : First i x) (k : K j n x y) : First i y := by
    obtain ⟨D,hD⟩ := (t j).bounded n
    obtain ⟨g,-,rfl⟩ := hD x y k
    exact move g h
  have near {j : J} {F : Finset G} {x y : X} (h : First j x) (k : Adj F x y) : First j y := by
    obtain ⟨g,-,rfl⟩ := k
    exact move g h
  have borel (j : J) : MeasurableSet {x | First j x} := by
    have e : {x | First j x} = {x | Captures G (K j) x} ∩
        ⋂ (i : J) (_ : ¬ ν j ≤ ν i), {x | Captures G (K i) x}ᶜ := by
      ext x
      simp only [First,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
      exact and_congr_right fun _ => forall_congr' fun i => ⟨fun h k c => k (h c),
        fun h c => by_contra fun k => h k c⟩
    rw [e]
    exact ((t j).captures_borel hm).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun _ => ((t i).captures_borel hm).compl)
  refine ⟨fun n x y => ∃ j, First j x ∧ K j n x y,⟨fun n => ⟨?_,?_,?_⟩,fun n => ?_,fun F => ?_,
    fun F => ?_⟩,fun x g h N => ?_⟩
  · have e : {p : X × X | ∃ j, First j p.1 ∧ K j n p.1 p.2} =
        ⋃ j, {p : X × X | First j p.1} ∩ {p | K j n p.1 p.2} := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.iUnion fun j => ((borel j).preimage measurable_fst).inter ((t j).borel n)
  · rintro x y ⟨j,h,k⟩
    exact ⟨j,along h k,(t j).symm n x y k⟩
  · rintro x y z ⟨j,h,k⟩ ⟨i,h',k'⟩
    obtain rfl := same (along h k) h'
    exact ⟨j,h,(t j).trans n x y z k k'⟩
  · choose D hD using fun j => (t j).bounded n
    refine ⟨Finset.univ.biUnion D,?_⟩
    rintro x y ⟨j,-,k⟩
    exact adj_mono (Finset.subset_biUnion_of_mem D (Finset.mem_univ j)) (hD j x y k)
  · choose N hN using fun j => (t j).apart F
    refine ⟨Finset.univ.sup N,?_⟩
    rintro n hn x y ⟨j,h,k⟩ ⟨i,h',k'⟩ e
    obtain rfl := same (near h e) h'
    exact ⟨j,h,hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn) x y k k' e⟩
  · choose N hN using fun j => (t j).nest F
    refine ⟨Finset.univ.sup N,?_⟩
    rintro m hm' n hn a a' b c ⟨j,h,k⟩ ⟨i,h',k'⟩ p q
    obtain rfl := same (near h p) h'
    exact ⟨j,h',hN j m ((Finset.le_sup (Finset.mem_univ j)).trans hm') n hn a a' b c k k' p q⟩
  · obtain ⟨j,hj⟩ := exist x
    obtain ⟨n,hn,k⟩ := hj.1 g h N
    exact ⟨n,hn,j,move g hj,k⟩

end AmenableToasts
