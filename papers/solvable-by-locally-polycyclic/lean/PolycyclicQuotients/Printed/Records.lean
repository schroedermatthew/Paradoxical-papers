import PolycyclicQuotients.Induction
import PolycyclicQuotients.Printed.Introduction

/-! # Section 6: records, cells and division

A system of records over `Γ` on `X` is a term `D : Sys Γ X`. The fields of `Sys` are the length
`D.L`, the entries `D.bit x t j`, the ambient relation `D.link` with the Borel maps `D.move n`, and
the property of recurrence. The first theorems below unfold the definitions of Section 6.1. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries
open MetabelianHyperfinite (ProperIntegerLength)
open SolvableHyperfinite (Sys Part Test Batch BM BR Ambient Cell)
open scoped Classical Pointwise

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  (D : Sys Γ X)

/-! ### Section 6.1 -/

omit [MeasurableConstSMul Γ X] in
/-- The definition of a system of records, with the ambient relation `link`, the Borel maps `f n`
and the entries `bit x t j`. The last condition is recurrence. -/
theorem system_iff (L : ProperIntegerLength Γ) (link : X → X → Prop) (f : ℕ → X → X)
    (bit : X → ℕ → ℕ → Bool) :
    (∃ D : Sys Γ X, D.L = L ∧ D.link = link ∧ D.move = f ∧ D.bit = bit) ↔
      Equivalence link ∧ (∀ (g : Γ) x, link x (g • x)) ∧ (∀ n, Measurable (f n)) ∧
      (∀ x y, link x y ↔ ∃ n, f n x = y) ∧ (∀ t j, Measurable fun x => bit x t j) ∧
      (∀ x t, bit x t 0 ≠ true → ∀ j, bit x t j = false) ∧
      ∀ x (m l a : ℕ), ∃ a' ≥ a, ∀ t, a' < t → t ≤ a'+l → ∀ v : Γ, L.len v ≤ m*t^2 →
        bit (v • x) t 0 = true := by
  constructor
  · rintro ⟨D,rfl,rfl,rfl,rfl⟩
    exact ⟨D.equiv,D.orbit,D.bm_move,D.enum,D.borel,D.default,D.live⟩
  · rintro ⟨eq,orb,bf,en,bb,off,rec⟩
    exact ⟨⟨⟨L,bit,bb,off⟩,⟨link,eq,f,bf,en⟩,orb,rec⟩,rfl,rfl,rfl,rfl⟩

omit [MeasurableConstSMul Γ X] in
/-- An `N`-opening of `x`. -/
theorem opening_iff (N : ℕ) (x : X) (t : ℕ) : D.Opening N x t ↔
    2*N ≤ t ∧ ∀ s, t < s+N → s ≤ t → ∀ v : Γ, D.L.len v ≤ N → D.bit (v • x) s 0 = true := Iff.rfl

omit [MeasurableConstSMul Γ X] in
/-- The set `S_N(x) = {t | D.Reach N x t}` is the smallest set with the two properties. -/
theorem reach_least (N : ℕ) (x : X) :
    (∀ t, D.Opening N x t → D.Reach N x t) ∧
    (∀ h t, D.Reach N x h → h < t →
      (∃ v : Γ, N * D.L.len v ≤ h^2 ∧ D.bit (v • x) t 0 = true) → D.Reach N x t) ∧
    ∀ S : ℕ → Prop, (∀ t, D.Opening N x t → S t) → (∀ h t, S h → h < t →
      (∃ v : Γ, N * D.L.len v ≤ h^2 ∧ D.bit (v • x) t 0 = true) → S t) →
        ∀ t, D.Reach N x t → S t := by
  refine ⟨fun _ h => .start h,fun _ _ h l k => .renew h l k,fun S a b t h => ?_⟩
  induction h with
  | start o => exact a _ o
  | renew _ l k ih => exact b _ _ ih l k

/-- The relation `x →_N y`. -/
def Follows (N : ℕ) (x y : X) : Prop :=
  ∀ h, D.Reach N x h → ∀ t, h < t → ∀ v : Γ, N * D.L.len v ≤ h^2 → ∀ j, j ≤ h →
    D.bit (v • x) t j = D.bit (v • y) t j

omit [MeasurableConstSMul Γ X] in
/-- The relation `x ≈_N y`. -/
theorem approx_iff (N : ℕ) (x y : X) : D.P N x y ↔ Follows D N x y ∧ Follows D N y x := Iff.rfl

omit [MeasurableConstSMul Γ X] in
/-- The relation `J_p(x,g,y)` for `p ≥ 1`. -/
theorem cost_iff {p : ℕ} (hp : 1 ≤ p) (x : X) (g : Γ) (y : X) : D.J p x g y ↔
    D.link x y ∧ D.L.len g ≤ p ∧ D.P (12^p) y (g • x) ∧ D.P (12^p) x (g⁻¹ • y) :=
  ⟨fun h => ⟨h.front.ambient,h.len,h.front.pass,h.back.pass⟩,
    fun h => ⟨⟨h.1,h.2.2.1⟩,⟨D.toAmbient.rev h.1,h.2.2.2⟩,h.2.1,fun z => by omega⟩⟩

/-- The relation `J_0(x,g,y)`. -/
theorem cost_zero (x : X) (g : Γ) (y : X) : D.J 0 x g y ↔ x = y ∧ g = 1 := by
  refine ⟨fun h => h.small rfl,?_⟩
  rintro ⟨rfl,rfl⟩
  exact .refl D x 0

/-- **Lemma 17.** -/
theorem lemma17 [Countable Γ] [MeasurableEq X] :
    (∀ N M x y, D.P N x y → N ≤ M → D.P M x y) ∧
    (∀ N x y z, D.P N x y → D.P N y z → D.P (2*N) x z) ∧
    (∀ N x y (g : Γ), D.P N x y → D.P (2*N+D.L.len g) (g • x) (g • y)) ∧
    (∀ N p x y (g : Γ), D.link x y → D.P N y (g • x) → max 1 (2*N+D.L.len g) ≤ p →
      D.J p x g y) ∧
    (∀ p (g : Γ), MeasurableSet {z : X × X | D.J p z.1 g z.2}) ∧
    (∀ p q x (g : Γ) y, p ≤ q → D.J p x g y → D.J q x g y) ∧
    (∀ p x (g : Γ) y, D.J p x g y → D.J p y g⁻¹ x) ∧
    (∀ p q x (g : Γ) y (f : Γ) z, D.J p x g y → D.J q y f z → D.J (p+q) x (f*g) z) ∧
    ∀ x, D.J 0 x 1 x :=
  ⟨fun _ _ _ _ h => h.larger,fun _ _ _ _ h => h.comp,fun _ _ _ g h => h.shift g,
    fun _ _ _ _ _ l h k =>
      Sys.Move.j ⟨l,h⟩ ((le_max_left _ _).trans k) ((le_max_right _ _).trans k),
    fun p g => D.br_j p g,fun _ _ _ _ _ l h => h.mono l,fun _ _ _ _ h => h.rev,
    fun _ _ _ _ _ _ _ h => h.join,fun x => .refl D x 0⟩

/-- The relation `E` and the groups `K_x`. -/
theorem relation_E : (∀ x y, D.E x y ↔ ∃ p g, D.J p x g y) ∧ Equivalence D.E ∧
    (∀ x y, D.E x y → D.link x y) ∧ (∀ (g : Γ) x, D.E x (g • x)) ∧
    (∀ x (g : Γ), g ∈ D.K x ↔ ∃ p, D.J p x g x) ∧
    ∀ N x (g : Γ), D.link x (g • x) → D.P N x (g • x) → g ∈ D.K x := by
  refine ⟨fun x y => ⟨fun h => h.cost,fun ⟨_,_,h⟩ => h.goes.e⟩,
    ⟨fun x => .refl D x,fun h => h.rev,fun h k => h.join k⟩,fun _ _ h => h.ambient,
    fun g x => (D.action g x 0).goes.e,fun x g => ⟨Sys.Goes.cost,fun ⟨_,h⟩ => h.goes⟩,
    fun N x g l h => (show D.Move N x g x from ⟨D.refl,h⟩).goes⟩

/-- `E` is Borel. -/
theorem relation_E_borel [Countable Γ] [MeasurableEq X] :
    MeasurableSet {z : X × X | D.E z.1 z.2} := D.br_e

/-- **Lemma 18**, and the remark after it: for these records `E` is the orbit relation and `K_x` is
the stabilizer of `x`. -/
theorem lemma18 (Γ X : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul Γ X] : ∃ D : Sys Γ X,
      (∀ x y, D.link x y ↔ ∃ g : Γ, g • x = y) ∧ (∀ p x (g : Γ) y, D.J p x g y → y = g • x) ∧
      (∀ x y, D.E x y ↔ ∃ g : Γ, g • x = y) ∧ ∀ x (g : Γ), g ∈ D.K x ↔ g • x = x := by
  obtain ⟨f,hf,hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let D := SolvableHyperfinite.Orbit.system Γ hf
  have act (p : ℕ) (x : X) (g : Γ) (y : X) (h : D.J p x g y) : y = g • x :=
    SolvableHyperfinite.Orbit.exact_at Γ hf hi h.front.pass
  refine ⟨D,fun _ _ => Iff.rfl,act,fun x y => ⟨fun h => ?_,?_⟩,fun x g => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨p,g,h⟩ := h.cost
    exact ⟨g,(act p x g y h).symm⟩
  · rintro ⟨g,rfl⟩
    exact (D.action g x 0).goes.e
  · obtain ⟨p,h⟩ := Sys.Goes.cost h
    exact (act p x g x h).symm
  · have := (D.action g x 0).goes
    rwa [h] at this

/-! ### Section 6.2 -/

/-- A small set `P`. -/
def SmallSet (P : Set X) : Prop :=
  ∃ R : ℕ → X → X → Prop, (∀ p, Equivalence (R p)) ∧
    (∀ p, MeasurableSet {z : X × X | R p z.1 z.2}) ∧ (∀ p x y, R p x y → R (p+1) x y) ∧
    (∀ p x y, R p x y → ∃ g, D.J p x g y) ∧ ∀ x ∈ P, ∀ y, D.E x y → ∃ p, R p x y

omit [MeasurableConstSMul Γ X] in
/-- The proofs use small sets in the form `Sys.Small`. -/
theorem small_iff (P : Set X) : SmallSet D P ↔ D.Small (· ∈ P) := by
  constructor
  · rintro ⟨R,eq,br,up,b,c⟩
    refine ⟨⟨fun p => ⟨R p,br p,fun x y h => ?_,eq p⟩,fun n m l x y h => ?_,fun p x y => b p x y⟩,c⟩
    · obtain ⟨g,k⟩ := b p x y h
      exact k.front.ambient
    · induction m,l using Nat.le_induction with
      | base => exact h
      | succ m _ ih => exact up m x y ih
  · rintro ⟨F,c⟩
    exact ⟨fun p => (F.row p).rel,fun p => (F.row p).equiv,fun p => (F.row p).br,
      fun p x y h => F.mono (Nat.le_succ p) h,fun p x y h => F.bound h,c⟩

/-- **Lemma 19**, 1 and 2. -/
theorem lemma19_1_2 [Countable Γ] [MeasurableEq X] :
    (∀ P : Set X, SmallSet D P → ∃ Q : Set X, MeasurableSet Q ∧ (∀ x y, D.E x y → x ∈ Q → y ∈ Q) ∧
      SmallSet D Q ∧ P ⊆ Q) ∧
    ∀ P : ℕ → Set X, (∀ i, SmallSet D (P i)) → SmallSet D (⋃ i, P i) := by
  refine ⟨fun P h => ?_,fun P h => ?_⟩
  · obtain ⟨Q,hQ,inv,s,sub⟩ := ((small_iff D P).mp h).hull
    exact ⟨{x | Q x},hQ,fun _ _ e => inv e,(small_iff D _).mpr s,sub⟩
  · exact (small_iff D _).mpr ((Sys.Small.count fun i => (small_iff D _).mp (h i)).sub
      fun x hx => Set.mem_iUnion.mp hx)

/-- **Lemma 19**, 3. -/
theorem lemma19_3 [Countable Γ] [MeasurableEq X] (R : ℕ → X → X → Prop)
    (eq : ∀ n, Equivalence (R n)) (br : ∀ n, MeasurableSet {z : X × X | R n z.1 z.2})
    (b : ∀ n x, ∃ m, ∀ y, R n x y → ∃ g, D.J m x g y) (P : Set X)
    (h : ∀ x ∈ P, ∀ y, D.E x y → ∃ k, ∀ n ≥ k, R n x y) : SmallSet D P := by
  refine (small_iff D P).mpr (Sys.small_approx (fun n => ⟨R n,br n,fun x y k => ?_,eq n⟩) b h)
  obtain ⟨m,hm⟩ := b n x
  obtain ⟨g,j⟩ := hm y k
  exact j.front.ambient

/-- **Lemma 19**, 4: if records whose comparisons follow the action are regular, then the action is
hyperfinite. -/
theorem lemma19_4 [Countable Γ] (act : ∀ p x (g : Γ) y, D.J p x g y → y = g • x)
    (h : SmallSet D Set.univ) : Hyperfinite Γ X := by
  obtain ⟨R,eq,br,up,b,c⟩ := h
  refine (hyperfinite_iff Γ X).mpr ⟨R,eq,br,fun n x => ?_,up,fun x y => ⟨?_,?_⟩⟩
  · refine ((D.L.finite_ball n).image fun g => g • x).subset fun y hy => ?_
    obtain ⟨g,k⟩ := b n x y hy
    exact ⟨g,k.len,(act n x g y k).symm⟩
  · rintro ⟨g,rfl⟩
    exact c x (Set.mem_univ x) _ (D.action g x 0).goes.e
  · rintro ⟨n,k⟩
    obtain ⟨g,k⟩ := b n x y k
    exact ⟨g,(act n x g y k).symm⟩

/-- The records `D` are regular if and only if `X` is small. -/
theorem regular_iff [Countable Γ] [MeasurableEq X] : D.Regular ↔ SmallSet D Set.univ :=
  ⟨fun h => (small_iff D _).mpr (h.sub fun _ _ => trivial),
    fun h => ((small_iff D _).mp h).sub fun x _ => Set.mem_univ x⟩

/-! ### Section 6.3 -/

/-- **Theorem 20** (RayjunWang, `Sys.transfer`). -/
theorem theorem20 : ∃ (C : Type) (_ : Finite C), ∀ (Γ X : Type) [Group Γ] [Countable Γ]
    [MulAction Γ X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul Γ X]
    (D : Sys Γ X) (n N : ℕ) (F : Finset Γ),
    ∃ (Z : Bool → Set X) (χ : X → Bool) (R : Type) (_ : MeasurableSpace R)
      (_ : StandardBorelSpace R) (θ : Bool → X → R) (κ : Bool → Γ → X → C) (M : ℕ),
      (∀ i, MeasurableSet (Z i)) ∧ Measurable χ ∧ (∀ i, Measurable (θ i)) ∧
      (∀ i s c, MeasurableSet {x | κ i s x = c}) ∧
      -- (T1)
      (∀ x z, (∃ g, D.J n x g z) → z ∈ Z (χ x)) ∧
      -- (T2)
      (∀ i s x, κ i s (s • x) = κ i s x → θ i (s • x) = θ i x) ∧
      -- (T3)
      (∀ i x y, θ i x = θ i y → D.P M x y) ∧
      -- (T4)
      ∀ i x y, x ∈ Z i → D.link x y → ∀ g ∈ F, D.P N y (g • x) → ∀ a ∈ F, ∀ s ∈ F,
        θ i (a • y) = θ i (a • g • x) ∧ κ i s (a • y) = κ i s (a • g • x) := by
  refine ⟨SolvableHyperfinite.Clock.Color,inferInstance,?_⟩
  intro Γ X _ _ _ _ _ _ D n N F
  obtain ⟨W⟩ := Sys.transfer D n N F
  exact ⟨fun i => {x | W.good i x},W.pick,SolvableHyperfinite.Clock.Reading,inferInstance,
    inferInstance,W.read,W.color,W.cost,W.bm_good,W.bm_pick,W.bm_read,
    fun i s c => BM.code (W.bm_color i s) c,fun x z h => W.covers h,
    fun i s x h => (W.works i s x h.symm).symm,fun i x y h => W.bound i h,
    fun i x y hx l g hg p a ha s hs => W.same i hx ⟨l,p⟩ hg ha hs⟩

/-! ### Section 6.4 -/

omit [Group Γ] [MulAction Γ X] [MeasurableConstSMul Γ X] in
/-- The definition of a family on `Y` with the domain `E` and the relation `R` on it. -/
theorem family_iff {A : Ambient X} (E : Set X) (R : X → X → Prop) :
    (∃ F : Cell A, {x | F.dom x} = E ∧ F.rel = R) ↔ MeasurableSet E ∧
      MeasurableSet {z : X × X | R z.1 z.2} ∧ (∀ x y, R x y → x ∈ E ∧ y ∈ E ∧ A.link x y) ∧
      (∀ x ∈ E, R x x) ∧ (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y → R y z → R x z := by
  constructor
  · rintro ⟨F,rfl,rfl⟩
    exact ⟨F.bm,F.br,fun x y h => ⟨F.src h,F.dst h,F.ambient h⟩,fun _ h => h,fun _ _ h => F.rev h,
      fun _ _ _ h k => F.join h k⟩
  · rintro ⟨-,br,on,refl,symm,trans⟩
    refine ⟨⟨R,br,fun x y h => (on x y h).2.2,fun x y => symm x y,fun x y z => trans x y z⟩,?_,rfl⟩
    exact Set.ext fun x => ⟨fun h => (on x x h).1,refl x⟩

/-- **Proposition 21.** The type `Batch D.toAmbient k` consists of the collections of `k` families.
`(W i).atI j` is the family with the number `j`, `((W i).atI j).dom` is its domain, and
`(W i).atI j x y` means that `x` and `y` lie in one cell. The subgroup `L_x` is the witness `L`. -/
theorem proposition21 [Countable Γ] [StandardBorelSpace X] {I : Type} [Finite I] {H : Subgroup Γ}
    {c : I → ℕ} {P R : I → Finset Γ} {M : Set (Subgroup Γ × Subgroup Γ)} {T : Finset Γ}
    (chart : IsChart H c P R M T) :
    ∃ F : Finset Γ, (∀ g ∈ F, g ∈ H) ∧ ∀ (Y : Set X) (N : ℕ), MeasurableSet Y →
      (∀ x ∈ Y, ∃ L ≤ D.K x, (L,D.K x) ∈ M ∧ ∀ g ∈ F, g ∈ L → D.P N x (g • x)) →
      ∃ (W : ∀ i, Batch D.toAmbient (2*c i)) (N' : ℕ),
        (∀ i j x, ((W i).atI j).dom x → x ∈ Y) ∧ (∀ x ∈ Y, ∃ i j, ((W i).atI j).dom x) ∧
        (∀ i j x y, ((W i).atI j).dom x → ((W i).atI j).dom y → D.link x y →
          (∃ g ∈ P i, D.P N y (g • x)) → (W i).atI j x y) ∧
        ∀ i j x y, (W i).atI j x y → ∃ g ∈ (R i)⁻¹ * R i, D.P N' y (g • x) := by
  obtain ⟨F,hF,h⟩ := cells D chart
  refine ⟨F,hF,fun Y N hY hN => ?_⟩
  obtain ⟨W,N',a,b,c,d⟩ := h (· ∈ Y) N hY hN
  exact ⟨W,N',fun i j x h => a i x ⟨j,h⟩,b,c,d⟩

/-! ### Section 6.5 -/

section Division
variable [Countable Γ] [MeasurableEq X] {D} (H : D.Home) {k : ℕ → ℕ}
  (F : ∀ n, Batch D.toAmbient (k n))

omit [MeasurableConstSMul Γ X] [Countable Γ] [MeasurableEq X] in
/-- The definition of a home. -/
theorem home_iff (R : ℕ → X → X → Prop) : (∃ H : D.Home, ∀ n x y, H.row n x y ↔ R n x y) ↔
    (∀ n, Equivalence (R n)) ∧ (∀ n, MeasurableSet {z : X × X | R n z.1 z.2}) ∧
      (∀ n x y, R n x y → D.link x y) ∧ (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, D.E x y → ∃ n, R n x y := by
  constructor
  · rintro ⟨H,h⟩
    obtain rfl : R = fun n x y => H.row n x y := by
      funext n x y
      exact propext (h n x y).symm
    exact ⟨fun n => (H.row n).equiv,fun n => (H.row n).br,fun n x y h => (H.row n).ambient h,
      fun n x y h => H.mono (Nat.le_succ n) h,fun x y h => H.cover h⟩
  · rintro ⟨eq,br,amb,up,all⟩
    refine ⟨⟨fun n => ⟨R n,br n,fun x y => amb n x y,eq n⟩,fun n m l x y h => ?_,
      fun x y => all x y⟩,fun _ _ _ => Iff.rfl⟩
    induction m,l using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact up m x y ih

/-- The relation `B_n`. -/
theorem ball_iff (n : ℕ) (x y : X) : H.ball n x y ↔ (∃ g, D.J n x g y) ∧ H.row n x y := Iff.rfl

omit [MeasurableConstSMul Γ X] [Countable Γ] in
/-- The relation `c_n`. -/
theorem test_iff (n : ℕ) (x y : X) : (F n).test x y ↔ x = y ∨ ∃ i, (F n).atI i x y := Iff.rfl

/-- The relation `D_n = B_n ∪ C_n`. -/
def moves (n : ℕ) : Test D.toAmbient := (H.ball n).sum (H.cap F n)

/-- **(13)**. The relation `C_n` is `H.cap F n`, the relation `T_n` is `H.target F n`, and `path a`
stands for paths of `a` steps. -/
theorem equation13 :
    (∀ x y, H.cap F 0 x y ↔ x = y) ∧
    (∀ n x y, moves H F n x y ↔ H.ball n x y ∨ H.cap F n x y) ∧
    (∀ n x y, H.target F n x y ↔ (moves H F n).path (4*k (n+1)+4) x y) ∧
    ∀ n x y, H.cap F (n+1) x y ↔ ∃ u v, (moves H F n).path (2*k (n+1)+2) x u ∧ (F n).test u v ∧
      (moves H F n).path (2*k (n+1)+2) v y :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

/-- A controlled collection. -/
theorem controls_iff (n : ℕ) : H.Controls (F n).test ↔ ∀ x p, ∃ q, ∀ ⦃y z⦄,
    H.ball p x y → (F n).test y z → H.ball q x z := Iff.rfl

/-- **Proposition 22.** -/
theorem proposition22 (control : ∀ n, H.Controls (F n).test)
    (separated : ∀ n i x y, ((F n).atI i).dom x → ((F n).atI i).dom y → H.target F n x y →
      (F n).atI i x y) (P : Set X)
    (cover : ∀ x ∈ P, ∀ y, D.E x y → ∃ m, ∀ n ≥ m, ∃ i, ((F n).atI i).dom y) : SmallSet D P :=
  (small_iff D P).mpr (H.divide_control F control (fun n i x y => separated n i x y) cover)

end Division

end PolycyclicQuotients.Printed
