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

/-! ### One more factor -/

/-- One step of the induction. All factors of the chain `S 0 ≥ S 1 ≥ ⋯ ≥ S n ≥ 1` are tractable. The
last factor is `A = S n`, and all systems of records over `Γ/A` are regular. -/
theorem step {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul Γ X] (D : Sys Γ X) (n : ℕ) (S : ℕ → Subgroup Γ)
    [nm : ∀ i, (S i).Normal] (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1))))) (last : Kernel (S n))
    (loc : LocalCentral (Γ ⧸ S 0)) (quot : AllRegular (Γ ⧸ S n)) : D.Regular := by
  have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := antitone_nat_of_succ_le down h
  -- the tests are the preimages of the elements of the groups `Γ/S j`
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
    refine small (H i) (hV i) (inv i) n S down fac last (M := Set.univ)
      (fun B fg => (loc B fg).imp fun _ h => h.charts) (fun _ _ => Set.mem_univ _)
      fun j hj u m x => ?_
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

/-! ### The chain -/

/-- **Theorem 30.** Let `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be normal subgroups of `Γ` such that every factor
`S i/S (i+1)` is a tractable normal subgroup of `Γ/S (i+1)`. For every finitely generated subgroup
of `Γ/S 0` let some number of sets be enough. This follows from condition (a). Then all systems of
records over `Γ` are regular. -/
theorem chain {Γ : Type} [Group Γ] [Countable Γ] (n : ℕ) (S : ℕ → Subgroup Γ)
    [nm : ∀ i, (S i).Normal] (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1)))))
    (loc : LocalCentral (Γ ⧸ S 0)) : AllRegular Γ := by
  induction n generalizing Γ with
  | zero =>
    intro X _ _ _ _ D
    have : Countable (Γ ⧸ S 0) := (QuotientGroup.mk'_surjective (S 0)).countable
    exact first D (loc.comap (QuotientGroup.mk' (S 0)) (by
      rw [← MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_mk',bot]))
  | succ n ih =>
    have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := antitone_nat_of_succ_le down h
    have fac' : ∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1)))) :=
      fun i hi => fac i (Nat.lt_succ_of_lt hi)
    intro X _ _ _ _ D
    refine step D n S down fac'
      ((kernel_last bot).mp (fac n (Nat.lt_succ_self n))) loc ?_
    -- the quotient `Γ/S n` has a chain with `n` factors
    let p := QuotientGroup.mk' (S n)
    have sur : Function.Surjective p := QuotientGroup.mk'_surjective (S n)
    have : Countable (Γ ⧸ S n) := sur.countable
    refine ih (fun i => (S i).map p) (QuotientGroup.map_mk'_self (S n))
      (fun i => Subgroup.map_mono (down i)) (fun i hi => ?_) ?_
    · have ker : ((QuotientGroup.mk' ((S (i+1)).map p)).comp p).ker = S (i+1) := by
        rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk',Subgroup.comap_map_eq,QuotientGroup.ker_mk']
        exact sup_eq_left.mpr (anti hi)
      have := (kernel_image
        (φ := (QuotientGroup.mk' ((S (i+1)).map p)).comp p)
        ((QuotientGroup.mk'_surjective _).comp sur) ker).mp (fac' i hi)
      rwa [← Subgroup.map_map] at this
    · let e := QuotientGroup.quotientQuotientEquivQuotient (S n) (S 0) (anti (Nat.zero_le n))
      have : Countable ((Γ ⧸ S n) ⧸ (S 0).map p) := (QuotientGroup.mk'_surjective _).countable
      exact loc.comap e.toMonoidHom e.injective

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
finitely generated subgroup of `G/N` is of finite Hirsch length. Then every Borel action of `G` on a
standard Borel space is hyperfinite. -/
theorem solvable_by_hirsch (N : Subgroup G) [N.Normal] (hN : Group.IsSolvable N)
    (hQ : LocalHirsch (G ⧸ N)) : Hyperfinite G X := by
  obtain ⟨n,C,ab⟩ := Factors.solvable hN
  have : Countable (G ⧸ N) := (QuotientGroup.mk'_surjective N).countable
  exact of_regular fun D _ => chain n C.S C.bot C.down
    (fun i _ => basic_kernel (Or.inl (ab i))) (hQ.localA.central.congr C.top) X D

/-- The case of Theorem 1 in the title of the paper: every finitely generated subgroup of `G/N` is
virtually polycyclic. -/
theorem solvable_by_local (N : Subgroup G) [N.Normal] (hN : Group.IsSolvable N)
    (hQ : LocalPoly (G ⧸ N)) : Hyperfinite G X := solvable_by_hirsch N hN hQ.hirsch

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
that condition (a) holds for `G/S 0`. Let the conjugacy classes of every factor `S i/S (i+1)` be
finite, or let the factor be locally finite with a slow series in `G/S (i+1)`. Then every Borel
action of `G` on a standard Borel space is hyperfinite. -/
theorem finite_classes (n : ℕ) (S : ℕ → Subgroup G) [nm : ∀ i, (S i).Normal] (bot : S n = ⊥)
    (down : ∀ i, S (i+1) ≤ S i) (hQ : LocalA (G ⧸ S 0))
    (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨
      Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))) : Hyperfinite G X := by
  obtain ⟨C,fac⟩ := tractable_chain n S bot down fac
  have : Countable (G ⧸ S 0) := (QuotientGroup.mk'_surjective (S 0)).countable
  exact of_regular fun D _ =>
    chain (2*n) C.S C.bot C.down fac (hQ.central.congr C.top) X D

end PolycyclicQuotients
