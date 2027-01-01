import NilpotentQuotients.Induction
import NilpotentQuotients.Lamps
import NilpotentQuotients.Terms
import NilpotentQuotients.Words
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # The examples

Propositions 4 and 5 about the groups `G = ℤ ≀ U` and `Λ = A₅ ≀ G`, where `U` is the group of
Section 2.1. -/

noncomputable section
namespace NilpotentQuotients.Example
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

theorem virtual_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : Group.IsVirtuallyNilpotent A) : Group.IsVirtuallyNilpotent B := by
  obtain ⟨N,hN,hF⟩ := h
  refine ⟨N.map f,Group.nilpotent_of_surjective _ (f.subgroupMap_surjective N),⟨fun z => ?_⟩⟩
  exact hF.index_ne_zero (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd N sur))

/-- A quotient of a locally virtually nilpotent group is locally virtually nilpotent. -/
theorem local_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalNil A) : LocalNil B := by
  intro H fg
  obtain ⟨S,hS⟩ := Subgroup.isMulFG_iff.mp fg
  choose g hg using sur
  let K := Subgroup.closure (↑(S.image g) : Set A)
  have e : K.map f = H := by
    rw [MonoidHom.map_closure,Finset.coe_image,Set.image_image]
    simpa only [hg,Set.image_id'] using hS
  have v := h K (Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩)
  rw [← e]
  exact virtual_map _ (f.subgroupMap_surjective K) v

theorem local_ker {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalNil B) : LocalNil (A ⧸ f.ker) :=
  h.comap (QuotientGroup.quotientKerEquivOfSurjective f sur).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f sur).injective

theorem local_U : LocalNil U := fun H _ => (locally_nilpotent H).isVirtuallyNilpotent

/-! ### Groups that map onto `U` -/

section Onto
variable {A : Type} [Group A] (φ : A →* U) (sur : Function.Surjective φ) (V : Subgroup A)
  [V.FiniteIndex]
include sur

theorem image_index : (V.map φ).FiniteIndex :=
  ⟨fun z => Subgroup.FiniteIndex.index_ne_zero (H := V)
    (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd V sur))⟩

/-- No subgroup of finite index is solvable. -/
theorem not_solvable : ¬ Group.IsSolvable V := by
  intro h
  have := image_index φ sur V
  exact Words.not_solvable (V.map φ) (Group.isSolvable_of_surjective (φ.subgroupMap_surjective V))

/-- An ascending chain of normal subgroups in a subgroup of finite index has a factor that is
neither abelian nor periodic. -/
theorem chains {ι : Type} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    (H : ι → Subgroup V) [nm : ∀ i, (H i).Normal] (bot : H ⊥ = ⊥) (top : H ⊤ = ⊤)
    (lim : ∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) :
    ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
      ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 := by
  by_contra no
  have := image_index φ sur V
  refine Words.no_chain (φ.subgroupMap V) (φ.subgroupMap_surjective V) H nm (fun j => ?_)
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

/-! ### The group `ℤ ≀ U` -/

/-- The infinite cyclic group. -/
abbrev Z := Multiplicative ℤ

instance : Countable Z := inferInstanceAs (Countable ℤ)

/-- The wreath product `ℤ ≀ U`. -/
abbrev G := Wr Z U

theorem ker_solvable : Group.IsSolvable (right (F := Z) (J := U)).ker :=
  Group.isSolvable_of_comm fun a b => Subtype.ext (ker_comm mul_comm a.property b.property)

theorem free_Z (x : Z) (m : ℕ) (hm : 0 < m) (h : x^m = 1) : x = 1 := by
  have h : m • x.toAdd = 0 := h
  exact (smul_eq_zero.mp h).resolve_left (by omega)

theorem free_U (u : U) (m : ℕ) (hm : 0 < m) (h : u^m = 1) : u = 1 := Words.torsion_free hm h

theorem free_G (g : G) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 :=
  Lamps.torsion_free free_Z free_U g m hm h

/-- `G` contains `ℤ ≀ ℤ`. -/
theorem embeds : ∃ f : Wr Z Z →* G, Function.Injective f := by
  refine embed (zpowersHom U (t 0)) ((injective_iff_map_eq_one _).mpr fun x h => ?_)
  have h : (t 0)^x.toAdd = 1 := h
  by_contra ne
  have pos : 0 < x.toAdd.natAbs := Int.natAbs_pos.mpr ne
  refine t_ne 0 (Words.torsion_free pos ?_)
  rcases Int.natAbs_eq x.toAdd with e|e
  · rw [e,zpow_natCast] at h
    exact h
  · rw [e,zpow_neg,zpow_natCast,inv_eq_one] at h
    exact h

/-- `ℤ ≀ ℤ` is not locally virtually nilpotent. -/
theorem ZZ_not_local : ¬ LocalNil (Wr Z Z) := by
  intro h
  have : Group.FG (Wr Z Z) := Lamps.fg
  have top : Group.FG (⊤ : Subgroup (Wr Z Z)) := Group.fg_def.mp this
  obtain ⟨E,hE⟩ := fg_below ⊤ (h ⊤ top) (right (F := Z) (J := Z)).ker le_top
  exact ker_not_fg E hE

theorem G_not_local : ¬ LocalNil G := by
  obtain ⟨f,inj⟩ := embeds
  exact fun h => ZZ_not_local (h.comap f inj)

theorem solvable_U (B : Subgroup U) [nm : B.Normal] (h : Group.IsSolvable B) : B = ⊥ := by
  have : (⊤ : Subgroup U).FiniteIndex := inferInstance
  have n : (B.subgroupOf ⊤).Normal := inferInstance
  have s : Group.IsSolvable (B.subgroupOf ⊤) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_top : B ≤ ⊤)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (le_top : B ≤ ⊤)).injective
  have e := Words.solvable_normal ⊤ _ s
  refine eq_bot_iff.mpr fun u hu => ?_
  have m : (⟨u,Subgroup.mem_top u⟩ : (⊤ : Subgroup U)) ∈ B.subgroupOf ⊤ := hu
  rw [e,Subgroup.mem_bot] at m
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val m)

/-- `G` has no solvable normal subgroup with locally finite quotient. -/
theorem G_quotient (M : Subgroup G) [nm : M.Normal] (h : Group.IsSolvable M) :
    ¬ LocallyFiniteGroup (G ⧸ M) := by
  intro fin
  have : (M.map (right (F := Z) (J := U))).Normal := nm.map _ onto
  have e := solvable_U _ (Group.isSolvable_of_surjective (right.subgroupMap_surjective M))
  obtain ⟨g,hg⟩ := onto (F := Z) (t 0)
  have : Finite (Subgroup.zpowers (g : G ⧸ M)) := fin _ inferInstance
  obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
  have k : g^m ∈ M := (QuotientGroup.eq_one_iff (g^m)).mp k
  have q : right (g^m) ∈ M.map (right (F := Z) (J := U)) := ⟨_,k,rfl⟩
  rw [e,Subgroup.mem_bot,map_pow,hg] at q
  exact t_ne 0 (Words.torsion_free hm q)

/-! ### The group `A₅ ≀ G` -/

/-- The wreath product `A₅ ≀ G`. -/
abbrev Λ := Wr A₅ G

/-- The projection to `U`. -/
abbrev down : Λ →* U := right.comp right

theorem down_onto : Function.Surjective down := onto.comp onto

/-- The normal subgroups `A₅^(G) ⋊ ℤ^(U) ≥ A₅^(G) ≥ 1`. -/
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

/-- The factor `ℤ^(U)` is abelian. -/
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

/-- If `M` is a locally finite normal subgroup, then `Λ/M` is not locally virtually nilpotent. -/
theorem lamps_quotient (M : Subgroup Λ) [M.Normal] (fin : LocallyFiniteGroup M) :
    ¬ LocalNil (Λ ⧸ M) := by
  have le : M ≤ (right (F := A₅) (J := G)).ker := by
    intro u hu
    have : Finite (Subgroup.zpowers (⟨u,hu⟩ : M)) := fin _ inferInstance
    obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
    exact free_G _ m hm (by rw [← map_pow,show u^m = 1 from congrArg Subtype.val k,map_one])
  let f : Λ ⧸ M →* G := QuotientGroup.lift M right le
  exact fun h => G_not_local (local_map f (fun g => by
    obtain ⟨u,hu⟩ := onto (F := A₅) g
    exact ⟨u,hu⟩) h)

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

end NilpotentQuotients.Example
