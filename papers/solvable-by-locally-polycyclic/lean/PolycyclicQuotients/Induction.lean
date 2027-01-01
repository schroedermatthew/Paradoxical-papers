import PolycyclicQuotients.Merging
import PolycyclicQuotients.Tests
import SolvableProof.Orbit
import FiniteSeries.Exhaustion

/-! # The induction, and actions

Theorem 30 for systems of records, and Theorems 1 and 2 for actions. The return tests are the
conjugacy classes of the last factor `A` and the preimages of the elements of `Γ/S i`. -/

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

/-- One step of the induction. Let `A = S n` be the last factor, and suppose that all systems of
records over `Γ/A` are regular. Then the system `D` is regular if the conjugacy classes in `A` are
finite, or if for every `g` in `Γ` there is one bound for all points to which `g` returns. -/
theorem step {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul Γ X] (D : Sys Γ X) (n : ℕ) (S : ℕ → Subgroup Γ)
    [nm : ∀ i, (S i).Normal] (bot : S (n+1) = ⊥) (down : ∀ i, S (i+1) ≤ S i)
    (pas : ∀ i < n, Passes S (n+1) i) (last : Kernel (S n)) (loc : LocalPoly (Γ ⧸ S 0))
    (quot : AllRegular (Γ ⧸ S n))
    (own : (∀ a ∈ S n, {b | ∃ g ∈ S n, g*a*g⁻¹ = b}.Finite) ∨
      ∀ g, ∃ b, ∀ y, g ∈ D.K y → D.J b y g y) : D.Regular := by
  have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (down j).trans ih
  let A := S n
  -- the tests
  obtain ⟨e,he⟩ := exists_surjective_nat (A ⊕ (Fin (n+1) × Γ))
  let T (j : ℕ) : Set Γ := match e j with
    | .inl a => {b | ∃ g ∈ A, g*a.val*g⁻¹ = b}
    | .inr (i,g) => {f : Γ | (f : Γ ⧸ S i) = g}
  have invT : ∀ j, ∀ a ∈ A, ∀ g ∈ T j, a*g*a⁻¹ ∈ T j := by
    intro j a ha g hg
    simp only [T] at hg ⊢
    split at hg
    · obtain ⟨c,hc,rfl⟩ := hg
      exact ⟨a*c,A.mul_mem ha hc,by group⟩
    · rename_i i f _
      have m : a ∈ S i := anti (Nat.lt_succ_iff.mp i.isLt) ha
      have e1 : (a : Γ ⧸ S i) = 1 := (QuotientGroup.eq_one_iff a).mpr m
      change ((a*g*a⁻¹ : Γ) : Γ ⧸ S i) = f
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,e1,one_mul,inv_one,
        mul_one]
      exact hg
  obtain ⟨V,H,hV,inv,rest,test⟩ := tests D A last quot T invT
  -- an element over `f` that returns, with one bound for a whole class
  have lift (i : ℕ) (j : ℕ) (hj : j < n+1) (f : Γ) (m : ℕ) (x : X) : ∃ b, ∀ y,
      (H i).row m x y → V i y → (∃ g ∈ D.K y, (g : Γ ⧸ S j) = f) →
      ∃ g : Γ, (g : Γ ⧸ S j) = f ∧ D.J b y g y := by
    obtain ⟨t,ht⟩ := he (.inr (⟨j,hj⟩,f))
    have eT : T t = {g : Γ | (g : Γ ⧸ S j) = f} := by simp only [T,ht]
    obtain ⟨b,hb⟩ := test i t m x
    refine ⟨b,fun y e v ⟨g,hg,q⟩ => ?_⟩
    obtain ⟨g',hg',k⟩ := (hb y e v).1 ⟨g,by rw [eT]; exact q,hg⟩
    rw [eT] at hg'
    exact ⟨g',hg',k⟩
  have part (i : ℕ) : D.Small (V i) := by
    have : Countable (Γ ⧸ S 0) := (QuotientGroup.mk'_surjective (S 0)).countable
    refine small (H i) (hV i) (inv i) (n+1) S bot down (fun j hj => ?_)
      (fun B fg => charts B (loc B fg)) (fun _ _ => Set.mem_univ _) ?_ ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact pas j h
      · exact Or.inr ⟨rfl,last⟩
    · -- (B1)
      intro g m x
      rcases own with fin|all
      · obtain ⟨p,hp⟩ := lift i n (Nat.lt_succ_self n) g m x
        choose b hb using fun a : Γ =>
          show ∃ b, a ∈ A → ∀ y, (H i).row m x y → V i y → a ∈ D.K y → D.J b y a y by
            by_cases ha : a ∈ A
            · obtain ⟨t,ht⟩ := he (.inl ⟨a,ha⟩)
              have eT : T t = {b | ∃ g ∈ A, g*a*g⁻¹ = b} := by simp only [T,ht]
              obtain ⟨b,hb⟩ := test i t m x
              exact ⟨b,fun _ y e v k => (hb y e v).2 (by rw [eT]; exact fin a ha) a
                (by rw [eT]; exact ⟨1,A.one_mem,by simp⟩) k⟩
            · exact ⟨0,fun h => (ha h).elim⟩
        refine ⟨p+(ball D p).sup fun f => b (g*f⁻¹),fun y e v hg => ?_⟩
        obtain ⟨f,q,j⟩ := hp y e v ⟨g,hg,rfl⟩
        have ha : g*f⁻¹ ∈ A := by
          rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
          exact mul_inv_eq_one.mpr q.symm
        have k := hb _ ha y e v ((D.K y).mul_mem hg ((D.K y).inv_mem j.goes))
        have s := j.join (k.mono (Finset.le_sup (f := fun f => b (g*f⁻¹))
          ((mem_ball D).mpr j.len)))
        rwa [inv_mul_cancel_right] at s
      · obtain ⟨b,hb⟩ := all g
        exact ⟨b,fun y _ _ k => hb y k⟩
    · -- (B2)
      intro j hj u m x
      obtain ⟨f,rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨b,hb⟩ := lift i j hj f m x
      refine ⟨ball D b,fun y e v k => ?_⟩
      obtain ⟨g,q,t⟩ := hb y e v k
      exact ⟨g,(mem_ball D).mpr t.len,t.goes,q⟩
  refine ((Sys.Small.count part).or rest).sub fun x _ => ?_
  by_cases h : ∃ i, V i x
  · exact Or.inl h
  · exact Or.inr (not_exists.mp h)

/-- The statement of Theorem 30 for chains with `n` factors. -/
def Holds (n : ℕ) : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (S : ℕ → Subgroup Γ) [∀ i, (S i).Normal], S n = ⊥ →
    (∀ i, S (i+1) ≤ S i) → (∀ i < n, Basic (S (i+1)) (S i)) → LocalPoly (Γ ⧸ S 0) → AllRegular Γ

/-- It gives the hypothesis on `Γ/S n` for one more factor. -/
theorem Holds.quotient {n : ℕ} (h : Holds n) {Γ : Type} [Group Γ] [Countable Γ]
    (S : ℕ → Subgroup Γ) [nm : ∀ i, (S i).Normal] (down : ∀ i, S (i+1) ≤ S i)
    (fac : ∀ i < n, Basic (S (i+1)) (S i)) (loc : LocalPoly (Γ ⧸ S 0)) : AllRegular (Γ ⧸ S n) := by
  have anti {i j : ℕ} (h : i ≤ j) : S j ≤ S i := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (down j).trans ih
  have : Countable (Γ ⧸ S n) := (QuotientGroup.mk'_surjective (S n)).countable
  refine h (Γ ⧸ S n) (fun i => (S i).map (QuotientGroup.mk' (S n)))
    (QuotientGroup.map_mk'_self (S n)) (fun i => Subgroup.map_mono (down i))
    (fun i hi => (fac i hi).quotient (S n)) ?_
  let e := QuotientGroup.quotientQuotientEquivQuotient (S n) (S 0) (anti (Nat.zero_le n))
  exact loc.comap e.toMonoidHom e.injective

/-- **Theorem 30.** Let `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be normal subgroups of `Γ` such that `Γ/S 0` is
locally virtually polycyclic, and such that every factor is abelian, or locally finite with finite
conjugacy classes. Then all systems of records over `Γ` are regular. -/
theorem chain (n : ℕ) : Holds n := by
  induction n with
  | zero =>
    intro Γ _ _ S _ bot _ _ loc X _ _ _ _ D
    let e : Γ ≃* Γ ⧸ S 0 :=
      (QuotientGroup.quotientBot (G := Γ)).symm.trans (QuotientGroup.quotientMulEquivOfEq bot.symm)
    exact first D (loc.comap e.toMonoidHom e.injective)
  | succ n ih =>
    intro Γ _ _ S nm bot down fac loc X _ _ _ _ D
    have fac' : ∀ i < n, Basic (S (i+1)) (S i) := fun i hi => fac i (Nat.lt_succ_of_lt hi)
    obtain ⟨last,fin⟩ := basic_last bot (fac n (Nat.lt_succ_self n))
    exact step D n S bot down (fun i hi => Or.inl (basic_kernel (fac' i hi))) last loc
      (ih.quotient S down fac' loc) (Or.inl fin)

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

omit [Countable G] [StandardBorelSpace X] in
/-- In these records the element `g` returns at the cost `|g| + 1`. -/
theorem returns_at (D : Sys G X) (act : ∀ p x g y, D.J p x g y → g • x = y) (g : G) :
    ∃ b, ∀ y, g ∈ D.K y → D.J b y g y := by
  refine ⟨D.L.len g+1,fun y h => ?_⟩
  obtain ⟨p,k⟩ := Sys.Goes.cost h
  have := (D.action g y 0).j (p := D.L.len g+1) (by omega) (by omega)
  rwa [act p y g y k] at this

/-- **Theorem 1.** Let the countable group `G` have a solvable normal subgroup `N` such that every
finitely generated subgroup of `G/N` is virtually polycyclic. Then every Borel action of `G` on a
standard Borel space is hyperfinite. -/
theorem solvable_by_local (N : Subgroup G) [N.Normal] (hN : Group.IsSolvable N)
    (hQ : LocalPoly (G ⧸ N)) : Hyperfinite G X := by
  obtain ⟨n,C,ab⟩ := Factors.solvable hN
  exact of_regular fun D _ => chain n G C.S C.bot C.down (fun i _ => Or.inl (ab i))
    (LocalPoly.congr C.top hQ) X D

/-- **Theorem 2.** Let `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be normal subgroups of the countable group `G` such
that every finitely generated subgroup of `G/S 0` is virtually polycyclic. Let the conjugacy classes
of every factor `S i/S (i+1)` be finite. Instead, the last factor `S (n-1)` may be locally finite
with a slow series in `G`. Then every Borel action of `G` on a standard Borel space is
hyperfinite. -/
theorem finite_classes (n : ℕ) (S : ℕ → Subgroup G) [nm : ∀ i, (S i).Normal] (bot : S n = ⊥)
    (down : ∀ i, S (i+1) ≤ S i) (hQ : LocalPoly (G ⧸ S 0))
    (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨ (i+1 = n ∧ Mild (QuotientGroup.mk' (S i)))) :
    Hyperfinite G X := by
  obtain ⟨C,-,ref⟩ := Factors.refine (⟨S,rfl,bot,down,nm⟩ : Chain (S 0) n)
  have loc : LocalPoly (G ⧸ C.S 0) := LocalPoly.congr C.top hQ
  refine of_regular fun D act => ?_
  by_cases fc : ∀ i < n, Paint.FC (S (i+1)) (S i)
  · refine chain (2*n) G C.S C.bot C.down (fun j hj => ?_) loc X D
    rcases Nat.even_or_odd' j with ⟨i,rfl|rfl⟩
    · exact Or.inl (ref i).1
    · exact (ref i).2.1 (fc i (by omega))
  -- the last factor is locally finite with a slow series
  push Not at fc
  obtain ⟨i,hi,no⟩ := fc
  obtain ⟨rfl,mild⟩ := (fac i hi).resolve_left no
  have basic : ∀ j < 2*i+1, Basic (C.S (j+1)) (C.S j) := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨k,rfl|rfl⟩
    · exact Or.inl (ref k).1
    · exact (ref k).2.1 ((fac k (by omega)).resolve_right fun h => by have := h.1; omega)
  exact step D (2*i+1) C.S C.bot C.down (fun j hj => Or.inl (basic_kernel (basic j hj)))
    (kernel_congr ((ref i).2.2 no).symm (kernel_mild mild)) loc
    ((chain (2*i+1)).quotient C.S C.down basic loc) (Or.inr (returns_at D act))

/-- **Theorem 2**, free actions. Here it is enough that every finitely generated subgroup of `G/S 0`
is of finite Hirsch length, and every factor of the chain may be locally finite with a slow
series. -/
theorem free_classes (free : ∀ (g : G) (x : X), g • x = x → g = 1) (n : ℕ) (S : ℕ → Subgroup G)
    [nm : ∀ i, (S i).Normal] (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i)
    (hQ : LocalHirsch (G ⧸ S 0)) (fac : ∀ i < n, Paint.FC (S (i+1)) (S i) ∨
      Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))) :
    Hyperfinite G X := by
  obtain ⟨C,ev,ref⟩ := Factors.refine (⟨S,rfl,bot,down,nm⟩ : Chain (S 0) n)
  have loc : LocalHirsch (G ⧸ C.S 0) := LocalHirsch.congr C.top hQ
  have : Countable (G ⧸ C.S 0) := (QuotientGroup.mk'_surjective (C.S 0)).countable
  refine of_regular fun D act => ?_
  have one {y : X} {g : G} (h : g ∈ D.K y) : g = 1 := by
    obtain ⟨p,k⟩ := Sys.Goes.cost h
    exact free g y (act p y g y k)
  refine small (Sys.Home.trivial D) (MeasurableSet.const _) (fun _ _ _ h => h) (2*n) C.S C.bot
    C.down (fun j hj => Or.inl ?_) (M := {⊥}) (fun B fg => ?_) (fun x _ => ?_) ?_ ?_
  · rcases Nat.even_or_odd' j with ⟨i,rfl|rfl⟩
    · exact basic_kernel (Or.inl (ref i).1)
    · by_cases fc : Paint.FC (S (i+1)) (S i)
      · exact basic_kernel ((ref i).2.1 fc)
      · have : Countable (G ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
        exact kernel_factor (ev (i+1)).symm ((ref i).2.2 fc).symm
          (kernel_mild ((fac i (by omega)).resolve_left fc))
  · obtain ⟨k,hk⟩ := free_charts B (loc B fg)
    exact ⟨k,hk.sub (by rintro _ rfl; exact bot_inf_eq _)⟩
  · refine (Subgroup.eq_bot_iff_forall _).mpr ?_
    rintro _ ⟨g,hg,rfl⟩
    rw [one hg,map_one]
  · intro g m x
    refine ⟨0,fun y _ _ h => ?_⟩
    rw [one h]
    exact .refl D y 0
  · intro i _ u m x
    refine ⟨{1},fun y _ _ ⟨g,h,q⟩ => ?_⟩
    rw [one h] at q
    exact ⟨1,Finset.mem_singleton_self 1,(D.K y).one_mem,q⟩

end PolycyclicQuotients
