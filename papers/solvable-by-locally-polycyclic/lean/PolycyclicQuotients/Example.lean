import PolycyclicQuotients.Induction
import PolycyclicQuotients.Lamps
import PolycyclicQuotients.Terms
import PolycyclicQuotients.Extension
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # The examples

Propositions 4 and 5 about the groups `G = ℤ ≀ V` and `Λ = A₅ ≀ G`, where `V` is the group of
Section 2.1, and the group `ℤ ≀ (S ≀ V)` at the end of Section 2.3. -/

noncomputable section
namespace PolycyclicQuotients.Example
open Lamps Words FiniteSeries
open scoped commutatorElement

/-- The alternating group of degree five. -/
abbrev A₅ := alternatingGroup (Fin 5)

theorem A₅_not_comm : ¬ ∀ a b : A₅, a*b = b*a := by
  intro h
  have := h ⟨finRotate 5,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  exact absurd this (by decide)

open scoped Classical

/-! ### Quotients -/

/-- Every finitely generated subgroup has a nilpotent subgroup of finite index. -/
def LocalNil (Q : Type) [Group Q] : Prop :=
  ∀ H : Subgroup Q, Group.FG H → Group.IsVirtuallyNilpotent H

theorem virtual_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : Group.IsVirtuallyNilpotent A) : Group.IsVirtuallyNilpotent B := by
  obtain ⟨N,hN,hF⟩ := h
  refine ⟨N.map f,Group.nilpotent_of_surjective _ (f.subgroupMap_surjective N),⟨fun z => ?_⟩⟩
  exact hF.index_ne_zero (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd N sur))

/-- A quotient of a locally virtually nilpotent group is locally virtually nilpotent. -/
theorem nil_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalNil A) : LocalNil B := by
  intro H fg
  obtain ⟨K,fK,rfl⟩ := lift_fg f sur H fg
  exact virtual_map _ (f.subgroupMap_surjective K) (h K fK)

theorem local_V : LocalPoly V := fun H fg => .of_polycyclic (Words.local_V H fg)

theorem V_not_nil : ¬ LocalNil V := fun h => W_not_nilpotent (h _ (W_polycyclic 1).fg)

/-! ### Groups that map onto `V` -/

section Onto
variable {A : Type} [Group A] (φ : A →* V) (sur : Function.Surjective φ) (B : Subgroup A)
  [B.FiniteIndex]
include sur

theorem image_index : (B.map φ).FiniteIndex :=
  ⟨fun z => Subgroup.FiniteIndex.index_ne_zero (H := B)
    (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd B sur))⟩

/-- No subgroup of finite index is solvable. -/
theorem not_solvable : ¬ Group.IsSolvable B := by
  intro h
  have := image_index φ sur B
  exact Words.not_solvable (B.map φ) (Group.isSolvable_of_surjective (φ.subgroupMap_surjective B))

/-- An ascending chain of normal subgroups in a subgroup of finite index has a factor that is
neither abelian nor periodic. -/
theorem chains {ι : Type} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    (H : ι → Subgroup B) [nm : ∀ i, (H i).Normal] (bot : H ⊥ = ⊥) (top : H ⊤ = ⊤)
    (lim : ∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) :
    ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
      ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 := by
  by_contra no
  have := image_index φ sur B
  refine Words.no_chain (φ.subgroupMap B) (φ.subgroupMap_surjective B) H nm (fun j => ?_)
    (top_unique (top ▸ le_iSup H ⊤))
  rcases eq_or_ne j ⊥ with rfl|ne
  · exact Or.inl (bot ▸ bot_le)
  by_cases p : ∃ i, i ⋖ j
  · obtain ⟨i,hi⟩ := p
    refine Or.inr ⟨i,hi.lt,?_⟩
    by_cases ab : ∀ a b : Factor (H i) (H j), a*b = b*a
    · exact Or.inl ((comm_iff (H i) (H j)).mp ab)
    refine Or.inr fun a ha => ?_
    by_contra q
    refine no ⟨i,j,hi,ab,fun per => ?_⟩
    obtain ⟨m,hm,e⟩ := per ((⟨a,ha⟩ : H j) : Factor (H i) (H j))
    exact q ⟨m,hm,(QuotientGroup.eq_one_iff (N := (H i).subgroupOf (H j))
      ((⟨a,ha⟩ : H j)^m)).mp e⟩
  · refine Or.inl fun g hg => ?_
    obtain ⟨i,hi,k⟩ := (lim j (bot_lt_iff_ne_bot.mpr ne) p g).mp hg
    exact (le_iSup₂ (f := fun i (_ : i < j) => H i) i hi) k

end Onto

/-! ### The group `ℤ ≀ V` -/

/-- The wreath product `ℤ ≀ V`. -/
abbrev G := Wr Z V

theorem ker_solvable : Group.IsSolvable (right (F := Z) (J := V)).ker :=
  Group.isSolvable_of_comm fun a b => Subtype.ext (ker_comm mul_comm a.property b.property)

theorem free_Z (x : Z) (m : ℕ) (hm : 0 < m) (h : x^m = 1) : x = 1 := by
  have h : m • x.toAdd = 0 := h
  exact (smul_eq_zero.mp h).resolve_left (by omega)

theorem free_V (v : V) (m : ℕ) (hm : 0 < m) (h : v^m = 1) : v = 1 := torsion_free_V hm h

theorem free_G (g : G) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 :=
  Lamps.torsion_free free_Z free_V g m hm h

/-- An element of infinite order in `V`. -/
def one : V := SemidirectProduct.inl (t 0)

theorem one_ne : one ≠ 1 := fun h =>
  t_ne 0 (SemidirectProduct.inl_injective (h.trans (map_one SemidirectProduct.inl).symm))

/-- The powers of `one` are different. -/
theorem one_inj : Function.Injective (zpowersHom V one) := by
  refine (injective_iff_map_eq_one _).mpr fun x h => ?_
  have h : one^x.toAdd = 1 := h
  by_contra ne
  have pos : 0 < x.toAdd.natAbs := Int.natAbs_pos.mpr ne
  refine one_ne (torsion_free_V pos ?_)
  rcases Int.natAbs_eq x.toAdd with e|e
  · rw [e,zpow_natCast] at h
    exact h
  · rw [e,zpow_neg,zpow_natCast,inv_eq_one] at h
    exact h

/-- `G` contains `ℤ ≀ ℤ`. -/
theorem embeds : ∃ f : Wr Z Z →* G, Function.Injective f := embed _ one_inj

/-- `ℤ ≀ ℤ` is not of finite Hirsch length. Otherwise its abelian subgroup `ℤ^(ℤ)` has a finite
rational rank. But the elements with one lamp are independent. -/
theorem ZZ_not_hirsch : ¬ FiniteHirsch (Wr Z Z) := by
  intro h
  let x (j : ℤ) : Multiplicative (Z →₀ Additive Z) := Multiplicative.ofAdd
    (Finsupp.single (Multiplicative.ofAdd j) (Additive.ofMul (Multiplicative.ofAdd 1)))
  obtain ⟨d,hd⟩ := (h.comap (SemidirectProduct.inl (φ := turn Z Z))
    SemidirectProduct.inl_injective).rank
  obtain ⟨m,ne,hm⟩ := hd (fun j => x j.val) fun _ => Subgroup.mem_top _
  refine ne (funext fun i => ?_)
  -- the value at the coordinate `i`
  let f : Multiplicative (Z →₀ Additive Z) →* Z :=
    MonoidHom.mk' (fun u => (u.toAdd (Multiplicative.ofAdd (i.val : ℤ))).toMul) fun _ _ => rfl
  have one : f (x i.val) = Multiplicative.ofAdd 1 := by
    change (Finsupp.single _ _ _ : Additive Z).toMul = _
    rw [Finsupp.single_eq_same]
    rfl
  have rest (j : Fin (d+1)) (hj : j ≠ i) : f (x j.val) = 1 := by
    change (Finsupp.single _ _ _ : Additive Z).toMul = _
    rw [Finsupp.single_eq_of_ne fun e => hj (Fin.ext (by
      have e : (i.val : ℤ) = j.val := Multiplicative.ofAdd.injective e
      omega))]
    rfl
  have e := congrArg f (Subgroup.mem_bot.mp hm)
  rw [map_powers,map_one,List.prod_ofFn,Finset.prod_eq_single i
    (fun j _ hj => by rw [rest j hj,one_zpow]) (fun h => (h (Finset.mem_univ i)).elim),one] at e
  have e : m i • (1 : ℤ) = 0 := e
  simpa using e

theorem ZZ_not_local : ¬ LocalHirsch (Wr Z Z) := fun h => by
  have : Group.FG (Wr Z Z) := Lamps.fg
  exact ZZ_not_hirsch ((h ⊤ (Group.fg_def.mp this)).comap
    (Subgroup.topEquiv (G := Wr Z Z)).symm.toMonoidHom Subgroup.topEquiv.symm.injective)

theorem G_not_local : ¬ LocalHirsch G := by
  obtain ⟨f,inj⟩ := embeds
  exact fun h => ZZ_not_local (h.comap f inj)

theorem solvable_V (B : Subgroup V) [nm : B.Normal] (h : Group.IsSolvable B) : B = ⊥ := by
  have : (⊤ : Subgroup V).FiniteIndex := inferInstance
  have n : (B.subgroupOf ⊤).Normal := inferInstance
  have s : Group.IsSolvable (B.subgroupOf ⊤) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_top : B ≤ ⊤)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (le_top : B ≤ ⊤)).injective
  have e := Words.solvable_normal ⊤ _ s
  refine eq_bot_iff.mpr fun u hu => ?_
  have m : (⟨u,Subgroup.mem_top u⟩ : (⊤ : Subgroup V)) ∈ B.subgroupOf ⊤ := hu
  rw [e,Subgroup.mem_bot] at m
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val m)

/-- `G` has no solvable normal subgroup with a locally virtually nilpotent quotient. -/
theorem G_quotient (M : Subgroup G) [nm : M.Normal] (h : Group.IsSolvable M) :
    ¬ LocalNil (G ⧸ M) := by
  have : (M.map (right (F := Z) (J := V))).Normal := nm.map _ onto
  have e := solvable_V _ (Group.isSolvable_of_surjective (right.subgroupMap_surjective M))
  have le : M ≤ (right (F := Z) (J := V)).ker := by
    rw [← Subgroup.map_eq_bot_iff]
    exact e
  let f : G ⧸ M →* V := QuotientGroup.lift M right le
  exact fun h => V_not_nil (nil_map f (fun v => by
    obtain ⟨u,hu⟩ := onto (F := Z) v
    exact ⟨u,hu⟩) h)

/-! ### The group `A₅ ≀ G` -/

/-- The wreath product `A₅ ≀ G`. -/
abbrev Λ := Wr A₅ G

/-- The projection to `V`. -/
abbrev down : Λ →* V := right.comp right

theorem down_onto : Function.Surjective down := onto.comp onto

/-- The normal subgroups `A₅^(G) ⋊ ℤ^(V) ≥ A₅^(G) ≥ 1`. -/
def steps : ℕ → Subgroup Λ
  | 0 => down.ker
  | 1 => (right (F := A₅) (J := G)).ker
  | _ => ⊥

instance (i : ℕ) : (steps i).Normal := by
  rcases i with _|_|i
  · exact MonoidHom.normal_ker _
  · exact MonoidHom.normal_ker _
  · exact inferInstanceAs (⊥ : Subgroup Λ).Normal

theorem steps_le (i : ℕ) : steps (i+1) ≤ steps i := by
  rcases i with _|_|i
  · intro a ha
    change right (right a) = 1
    rw [show right a = 1 from ha,map_one]
  · exact bot_le
  · exact le_rfl

/-- The factor `ℤ^(V)` is abelian. -/
theorem steps_comm (a b : Factor (steps 1) (steps 0)) : a*b = b*a := by
  refine (comm_iff (steps 1) (steps 0)).mpr (fun a ha b hb => ?_) a b
  change right ⁅a,b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (ker_comm mul_comm ha hb)

/-- The conjugacy classes in `A₅^(G)` are finite. -/
theorem lamps_fc : FCGroup (steps 1) := by
  intro a
  refine ((classes a.val a.property).preimage Subtype.val_injective.injOn).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨g,g.property,rfl⟩

/-- If `M` is a locally finite normal subgroup, then `Λ/M` is not locally of finite Hirsch length.
-/
theorem lamps_quotient (M : Subgroup Λ) [M.Normal] (fin : LocallyFiniteGroup M) :
    ¬ LocalHirsch (Λ ⧸ M) := by
  have le : M ≤ (right (F := A₅) (J := G)).ker := by
    intro u hu
    have : Finite (Subgroup.zpowers (⟨u,hu⟩ : M)) := fin _ inferInstance
    obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
    exact free_G _ m hm (by rw [← map_pow,show u^m = 1 from congrArg Subtype.val k,map_one])
  let f : Λ ⧸ M →* G := QuotientGroup.lift M right le
  exact fun h => G_not_local (h.map f fun g => by
    obtain ⟨u,hu⟩ := onto (F := A₅) g
    exact ⟨u,hu⟩)

theorem A₅_simple (B : Subgroup A₅) (nm : B.Normal) (h : Group.IsSolvable B) : B = ⊥ := by
  have : IsSimpleGroup A₅ := alternatingGroup.isSimpleGroup (by simp)
  rcases nm.eq_bot_or_eq_top with e|rfl
  · exact e
  have s : Group.IsSolvable A₅ :=
    Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := A₅)).toMonoidHom)
      Subgroup.topEquiv.surjective
  exact (A₅_not_comm (IsSimpleGroup.comm_iff_isSolvable.mpr s)).elim

/-- The only solvable normal subgroup of `Λ` is the trivial one. -/
theorem lamps_solvable (M : Subgroup Λ) [M.Normal] (h : Group.IsSolvable M) : M = ⊥ :=
  Lamps.solvable_normal A₅_simple M h

/-! ### The group `ℤ ≀ (S ≀ V)` -/

/-- The group `S` of all permutations of `ℕ` that move only finitely many numbers. -/
def finitary : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | {n | σ n ≠ n}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ
    refine (hσ.union hτ).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h
    exact hn (by rw [Equiv.Perm.mul_apply,h.2,h.1])
  inv_mem' := by
    intro σ h
    exact h.subset fun n hn e => hn (Equiv.Perm.inv_eq_iff_eq.mpr e.symm)

/-- A permutation in `S` is determined by its values on the finite set of numbers that it moves. -/
instance finitary_countable : Countable finitary := by
  let g (σ : finitary) : Finset (ℕ × ℕ) := σ.property.toFinset.image fun n => (n,σ.val n)
  have mem (σ : finitary) (n m : ℕ) : (n,m) ∈ g σ ↔ σ.val n ≠ n ∧ σ.val n = m := by
    constructor
    · intro h
      obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(Set.Finite.mem_toFinset _).mp hk,rfl⟩
    · rintro ⟨h,rfl⟩
      exact Finset.mem_image.mpr ⟨n,(Set.Finite.mem_toFinset _).mpr h,rfl⟩
  refine Function.Injective.countable (f := g) fun σ τ e => Subtype.ext (Equiv.ext fun n => ?_)
  by_cases h : σ.val n = n
  · by_contra k
    have := (mem σ n (τ.val n)).mp (e ▸ (mem τ n _).mpr ⟨fun l => k (h.trans l.symm),rfl⟩)
    exact this.1 h
  · exact ((mem τ n (σ.val n)).mp (e ▸ (mem σ n _).mpr ⟨h,rfl⟩)).2.symm

/-- Finitely many permutations in `S` move only the numbers in one finite set. -/
theorem finitary_local : LocallyFiniteGroup finitary := by
  intro H fg
  obtain ⟨T,hT⟩ := Subgroup.isMulFG_iff.mp ((Group.fg_iff_subgroup_fg H).mp fg)
  let F : Set ℕ := ⋃ σ ∈ T, {n | σ.val n ≠ n}
  have fin : F.Finite := T.finite_toSet.biUnion fun σ _ => σ.property
  have fix : ∀ σ ∈ H, ∀ n, n ∉ F → σ.val n = n := by
    intro σ hσ n hn
    rw [← hT] at hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ h => exact not_not.mp fun k => hn (Set.mem_biUnion h k)
    | one => rfl
    | mul σ τ _ _ a b => exact (congrArg σ.val b).trans a
    | inv σ _ a => exact Equiv.Perm.inv_eq_iff_eq.mpr a.symm
  have : Finite F := fin.to_subtype
  have : Finite (Equiv.Perm F) := inferInstance
  have := Finite.of_equiv _ (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ F))
  refine Finite.of_injective (fun σ : H => (⟨σ.val.val,fix σ.val σ.property⟩ :
    {f : Equiv.Perm ℕ // ∀ a, ¬ a ∈ F → f a = a})) fun σ τ e => ?_
  have e : σ.val.val = τ.val.val := (Subtype.mk.injEq _ _ _ _).mp e
  exact Subtype.ext (Subtype.ext e)

/-- The transposition of two numbers. -/
def flip (a b : ℕ) : finitary := ⟨Equiv.swap a b,(Set.toFinite {a,b}).subset fun n hn => by
  by_contra h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)⟩

/-- A transposition in one coordinate has infinitely many conjugates in `S^(J)`. -/
theorem finitary_lamps {J : Type} [Group J] : ¬ FCGroup (right (F := finitary) (J := J)).ker := by
  intro h
  let u (x : finitary) : (right (F := finitary) (J := J)).ker := ⟨lamp 1 x,lamp_ker 1 x⟩
  have mul (x y : finitary) : u (x*y) = u x * u y := Subtype.ext (lamp_mul 1 x y)
  have conj (n : ℕ) : u (flip 1 (n+2)) * u (flip 0 1) * (u (flip 1 (n+2)))⁻¹ =
      u (flip 0 (n+2)) := by
    rw [mul_inv_eq_iff_eq_mul,← mul,← mul]
    refine congrArg u (Subtype.ext ?_)
    change Equiv.swap 1 (n+2) * Equiv.swap 0 1 = Equiv.swap 0 (n+2) * Equiv.swap 1 (n+2)
    rw [Equiv.mul_swap_eq_swap_mul,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  refine Set.infinite_of_injective_forall_mem (f := fun n => u (flip 0 (n+2))) ?_ (fun n => ?_)
    (h (u (flip 0 1)))
  · intro n m e
    have e := congrArg (fun v => (coord v.val 1).val 0) e
    change (coord (lamp 1 (flip 0 (n+2))) 1).val 0 = (coord (lamp 1 (flip 0 (m+2))) 1).val 0 at e
    rw [coord_lamp,coord_lamp,ite_eq_left rfl,ite_eq_left rfl] at e
    change Equiv.swap 0 (n+2) 0 = Equiv.swap 0 (m+2) 0 at e
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left] at e
    omega
  · exact ⟨u (flip 1 (n+2)),conj n⟩

/-- The group `ℤ ≀ (S ≀ V)` contains `ℤ ≀ ℤ`. -/
theorem middle_embeds : ∃ f : Wr Z Z →* Wr Z (Wr finitary V), Function.Injective f :=
  embed (SemidirectProduct.inr.comp (zpowersHom V one))
    (SemidirectProduct.inr_injective.comp one_inj)

end PolycyclicQuotients.Example
