import PolycyclicQuotients.Merging
import PolycyclicQuotients.Tests
import SolvableProof.Orbit
import FiniteSeries.Exhaustion

/-! # The induction, and actions

Theorem 30 for systems of records, and Theorems 1 and 2 for actions. The return tests are the
preimages of the elements of the groups `Γ/S i`. -/

noncomputable section
namespace PolycyclicQuotients
open FiniteSeries Factors
open scoped Classical Pointwise commutatorElement
open SolvableHyperfinite (Sys)
open SolvableHyperfinite.Charts (Kernel)

/-! ### Conditions on the finitely generated subgroups -/

theorem LocalPoly.comap {A B : Type} [Group A] [Group B] (f : A →* B) (inj : Function.Injective f)
    (h : LocalPoly B) : LocalPoly A := by
  intro H fg
  have s := h (H.map f) (Group.fg_of_surjective (f.subgroupMap_surjective H))
  exact s.comap (H.equivMapOfInjective f inj).toMonoidHom (H.equivMapOfInjective f inj).injective

/-- If `f` is surjective, then the quotient by its kernel is isomorphic to its image. -/
theorem LocalPoly.ker {A B : Type} [Group A] [Group B] (h : LocalPoly B) (f : A →* B)
    (sur : Function.Surjective f) : LocalPoly (A ⧸ f.ker) :=
  h.comap (QuotientGroup.quotientKerEquivOfSurjective f sur).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f sur).injective

theorem LocalPoly.congr {G : Type} [Group G] {N M : Subgroup G} [N.Normal] [M.Normal] (e : N = M)
    (h : LocalPoly (G ⧸ M)) : LocalPoly (G ⧸ N) := by
  subst e
  exact h

/-- Every finitely generated subgroup is of finite Hirsch length. -/
def LocalHirsch (Q : Type) [Group Q] : Prop := ∀ H : Subgroup Q, Group.FG H → FiniteHirsch H

theorem LocalPoly.hirsch {Q : Type} [Group Q] (h : LocalPoly Q) : LocalHirsch Q :=
  fun H fg => (h H fg).finiteHirsch

theorem LocalHirsch.congr {G : Type} [Group G] {N M : Subgroup G} [N.Normal] [M.Normal] (e : N = M)
    (h : LocalHirsch (G ⧸ M)) : LocalHirsch (G ⧸ N) := by
  subst e
  exact h

/-! ### One more factor -/

/-- One step of the induction. All factors of the chain `S 0 ≥ S 1 ≥ ⋯ ≥ S n ≥ 1` are tractable. The
last factor is `A = S n`, and all systems of records over `Γ/A` are regular. -/
theorem step {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul Γ X] (D : Sys Γ X) (n : ℕ) (S : ℕ → Subgroup Γ)
    [nm : ∀ i, (S i).Normal] (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1))))) (last : Kernel (S n))
    (loc : LocalPoly (Γ ⧸ S 0)) (quot : AllRegular (Γ ⧸ S n)) : D.Regular := by
  have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (down j).trans ih
  -- the tests
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin (n+1) × Γ)
  let T (j : ℕ) : Set Γ := {f | (f : Γ ⧸ S (e j).1) = (e j).2}
  have invT : ∀ j, ∀ a ∈ S n, ∀ g ∈ T j, a*g*a⁻¹ ∈ T j := by
    intro j a ha g hg
    have e1 : (a : Γ ⧸ S (e j).1) = 1 :=
      (QuotientGroup.eq_one_iff a).mpr (anti (Nat.lt_succ_iff.mp (e j).1.isLt) ha)
    change ((a*g*a⁻¹ : Γ) : Γ ⧸ S (e j).1) = (e j).2
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,e1,one_mul,inv_one,mul_one]
    exact hg
  obtain ⟨V,H,hV,inv,rest,test⟩ := tests D (S n) last quot T invT
  have part (i : ℕ) : D.Small (V i) := by
    have : Countable (Γ ⧸ S 0) := (QuotientGroup.mk'_surjective (S 0)).countable
    refine small (H i) (hV i) (inv i) n S down fac last (fun B fg => charts B (loc B fg))
      (fun _ _ => rfl) fun j hj u m x => ?_
    -- condition (B)
    obtain ⟨f,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨t,ht⟩ := he (⟨j,Nat.lt_succ_of_le hj⟩,f)
    have eT : T t = {g : Γ | (g : Γ ⧸ S j) = f} := by
      change {g : Γ | (g : Γ ⧸ S (e t).1) = (e t).2} = _
      rw [ht]
    obtain ⟨b,hb⟩ := test i t m x
    refine ⟨b,fun y r v ⟨g,hg,q⟩ => ?_⟩
    obtain ⟨g',hg',k⟩ := hb y r v ⟨g,by rw [eT]; exact q,hg⟩
    rw [eT] at hg'
    exact ⟨g',hg',k⟩
  refine ((Sys.Small.count part).or rest).sub fun x _ => ?_
  by_cases h : ∃ i, V i x
  · exact Or.inl h
  · exact Or.inr (not_exists.mp h)

/-- The statement of Theorem 30 for chains with `n` factors. -/
def Holds (n : ℕ) : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (S : ℕ → Subgroup Γ) [∀ i, (S i).Normal], S n = ⊥ →
    (∀ i, S (i+1) ≤ S i) → (∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1))))) →
      LocalPoly (Γ ⧸ S 0) → AllRegular Γ

/-- It gives the hypothesis on `Γ/S n` for one more factor. -/
theorem Holds.quotient {n : ℕ} (h : Holds n) {Γ : Type} [Group Γ] [Countable Γ]
    (S : ℕ → Subgroup Γ) [nm : ∀ i, (S i).Normal] (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1)))))
    (loc : LocalPoly (Γ ⧸ S 0)) : AllRegular (Γ ⧸ S n) := by
  have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (down j).trans ih
  let p := QuotientGroup.mk' (S n)
  have sur : Function.Surjective p := QuotientGroup.mk'_surjective (S n)
  have : Countable (Γ ⧸ S n) := sur.countable
  refine h (Γ ⧸ S n) (fun i => (S i).map p) (QuotientGroup.map_mk'_self (S n))
    (fun i => Subgroup.map_mono (down i)) (fun i hi => ?_) ?_
  · have ker : ((QuotientGroup.mk' ((S (i+1)).map p)).comp p).ker = S (i+1) := by
      rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk',Subgroup.comap_map_eq,QuotientGroup.ker_mk']
      exact sup_eq_left.mpr (anti hi)
    have := (kernel_image (φ := (QuotientGroup.mk' ((S (i+1)).map p)).comp p)
      ((QuotientGroup.mk'_surjective _).comp sur) ker).mp (fac i hi)
    rwa [← Subgroup.map_map] at this
  · let e := QuotientGroup.quotientQuotientEquivQuotient (S n) (S 0) (anti (Nat.zero_le n))
    exact loc.comap e.toMonoidHom e.injective

/-- **Theorem 30.** Let `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be normal subgroups of `Γ` such that `Γ/S 0` is
locally virtually polycyclic, and such that `S i/S (i+1)` is a tractable normal subgroup of
`Γ/S (i+1)` for all `i < n`. Then all systems of records over `Γ` are regular. -/
theorem chain (n : ℕ) : Holds n := by
  induction n with
  | zero =>
    intro Γ _ _ S _ bot _ _ loc X _ _ _ _ D
    let e : Γ ≃* Γ ⧸ S 0 :=
      (QuotientGroup.quotientBot (G := Γ)).symm.trans (QuotientGroup.quotientMulEquivOfEq bot.symm)
    exact first D (loc.comap e.toMonoidHom e.injective)
  | succ n ih =>
    intro Γ _ _ S nm bot down fac loc X _ _ _ _ D
    have fac' : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1)))) :=
      fun i hi => fac i (Nat.lt_succ_of_lt hi)
    exact step D n S down fac' ((kernel_last bot).mp (fac n (Nat.lt_succ_self n))) loc
      (ih.quotient S down fac' loc)

/-! ### Actions -/

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] [Countable G]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- An action is hyperfinite if its records in Lemma 18 are regular. -/
theorem of_regular (h : ∀ D : Sys G X, (∀ p x g y, D.J p x g y → g • x = y) → D.Regular) :
    Hyperfinite G X := by
  obtain ⟨f,hf,hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  obtain ⟨F,eq,br,fin,step,all⟩ := SolvableHyperfinite.Orbit.of_regular G hf hi
    (h (SolvableHyperfinite.Orbit.system G hf) fun p x g y h =>
      (SolvableHyperfinite.Orbit.exact_at G hf hi h.front.pass).symm)
  exact ⟨fun n => { r := F n, iseqv := eq n, test := measurableSet_setOfPred.mp (br n) },fin,step,
    fun x y => ⟨fun h => (all x y).mp ((MulAction.orbitRel G X).symm h),
      fun h => (MulAction.orbitRel G X).symm ((all x y).mpr h)⟩⟩

/-- **Theorem 1.** Let the countable group `G` have a solvable normal subgroup `N` such that every
finitely generated subgroup of `G/N` is virtually polycyclic. Then every Borel action of `G` on a
standard Borel space is hyperfinite. -/
theorem solvable_by_local (N : Subgroup G) [N.Normal] (hN : Group.IsSolvable N)
    (hQ : LocalPoly (G ⧸ N)) : Hyperfinite G X := by
  obtain ⟨n,C,ab⟩ := Factors.solvable hN
  exact of_regular fun D _ => chain n G C.S C.bot C.down
    (fun i _ => basic_kernel (Or.inl (ab i))) (LocalPoly.congr C.top hQ) X D

omit [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] in
/-- Let the conjugacy classes of each factor `S i/S (i+1)` of a chain be finite, or let the factor
be locally finite with a slow series in `G/S (i+1)`. Then the chain has a refinement with tractable
factors. -/
theorem tractable_chain (n : ℕ) (S : ℕ → Subgroup G) [nm : ∀ i, (S i).Normal] (bot : S n = ⊥)
    (down : ∀ i, S (i+1) ≤ S i) (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨
      Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))) :
    ∃ C : Chain (S 0) (2*n), ∀ j < 2*n,
      Kernel ((C.S j).map (QuotientGroup.mk' (C.S (j+1)))) := by
  obtain ⟨C,ev,ref⟩ := Factors.refine (⟨S,rfl,bot,down,nm⟩ : Chain (S 0) n)
  refine ⟨C,fun j hj => ?_⟩
  rcases Nat.even_or_odd' j with ⟨i,rfl|rfl⟩
  · exact basic_kernel (Or.inl (ref i).1)
  by_cases fc : Paint.FC (S (i+1)) (S i)
  · exact basic_kernel ((ref i).2.1 fc)
  have : Countable (G ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
  exact kernel_factor (ev (i+1)).symm ((ref i).2.2 fc).symm
    (kernel_mild ((fac i (by omega)).resolve_left fc))

/-- **Theorem 2.** Let `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be normal subgroups of the countable group `G` such
that every finitely generated subgroup of `G/S 0` is virtually polycyclic. Let the conjugacy classes
of every factor `S i/S (i+1)` be finite, or let the factor be locally finite with a slow series in
`G/S (i+1)`. Then every Borel action of `G` on a standard Borel space is hyperfinite. -/
theorem finite_classes (n : ℕ) (S : ℕ → Subgroup G) [nm : ∀ i, (S i).Normal] (bot : S n = ⊥)
    (down : ∀ i, S (i+1) ≤ S i) (hQ : LocalPoly (G ⧸ S 0))
    (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨
      Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))) : Hyperfinite G X := by
  obtain ⟨C,fac⟩ := tractable_chain n S bot down fac
  exact of_regular fun D _ => chain (2*n) G C.S C.bot C.down fac (LocalPoly.congr C.top hQ) X D

/-- **Theorem 2**, free actions. Here it is enough that every finitely generated subgroup of `G/S 0`
is of finite Hirsch length. A trivial factor is added at the end of the chain. -/
theorem free_classes (free : ∀ (g : G) (x : X), g • x = x → g = 1) (n : ℕ) (S : ℕ → Subgroup G)
    [nm : ∀ i, (S i).Normal] (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i)
    (hQ : LocalHirsch (G ⧸ S 0)) (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨
      Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))) : Hyperfinite G X := by
  obtain ⟨C,fac⟩ := tractable_chain n S bot down fac
  have loc : LocalHirsch (G ⧸ C.S 0) := LocalHirsch.congr C.top hQ
  have : Countable (G ⧸ C.S 0) := (QuotientGroup.mk'_surjective (C.S 0)).countable
  refine of_regular fun D act => ?_
  have one {y : X} {g : G} (h : g ∈ D.K y) : g = 1 := by
    obtain ⟨p,k⟩ := Sys.Goes.cost h
    exact free g y (act p y g y k)
  refine small (Sys.Home.trivial D) (MeasurableSet.const _) (fun _ _ _ h => h) (2*n) C.S C.down
    fac (kernel_congr C.bot.symm kernel_trivial) (M := {(⊥,⊥)})
    (fun B fg => ?_) (fun x _ => ?_) fun i _ u m x => ?_
  · obtain ⟨k,hk⟩ := free_charts B (loc B fg)
    exact ⟨k,hk.sub (by rintro _ rfl; exact ⟨rfl,bot_inf_eq _⟩)⟩
  · have e : (D.K x).map (QuotientGroup.mk' (C.S 0)) = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).mpr ?_
      rintro _ ⟨g,hg,rfl⟩
      rw [one hg,map_one]
    rw [e]
    rfl
  · refine ⟨0,fun y _ _ ⟨g,h,q⟩ => ⟨1,?_,.refl D y 0⟩⟩
    rwa [one h] at q

end PolycyclicQuotients
