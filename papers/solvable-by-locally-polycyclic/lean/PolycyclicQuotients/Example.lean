import PolycyclicQuotients.Induction
import PolycyclicQuotients.Lamps
import PolycyclicQuotients.Terms
import PolycyclicQuotients.Extension
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # The examples

Propositions 4 and 5 about the groups `G = ℤ ≀ V` and `Λ = A₅ ≀ G`, where `V` is the group of
Section 2.1. -/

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

/-- A finitely generated subgroup of a quotient is the image of a finitely generated subgroup. -/
theorem lift_fg {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (H : Subgroup B) (fg : Group.FG H) : ∃ K : Subgroup A, Group.FG K ∧ K.map f = H := by
  obtain ⟨S,hS⟩ := Subgroup.isMulFG_iff.mp fg
  choose g hg using sur
  refine ⟨Subgroup.closure (↑(S.image g) : Set A),Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩,?_⟩
  rw [MonoidHom.map_closure,Finset.coe_image,Set.image_image]
  simpa only [hg,Set.image_id'] using hS

/-- A quotient of a locally virtually nilpotent group is locally virtually nilpotent. -/
theorem nil_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalNil A) : LocalNil B := by
  intro H fg
  obtain ⟨K,fK,rfl⟩ := lift_fg f sur H fg
  exact virtual_map _ (f.subgroupMap_surjective K) (h K fK)

/-- The same for locally virtually polycyclic groups. -/
theorem poly_map {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalPoly A) : LocalPoly B := by
  intro H fg
  obtain ⟨K,fK,rfl⟩ := lift_fg f sur H fg
  exact (h K fK).map _ (f.subgroupMap_surjective K)

theorem local_ker {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (h : LocalPoly B) : LocalPoly (A ⧸ f.ker) :=
  h.comap (QuotientGroup.quotientKerEquivOfSurjective f sur).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f sur).injective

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

/-- `G` contains `ℤ ≀ ℤ`. -/
theorem embeds : ∃ f : Wr Z Z →* G, Function.Injective f := by
  refine embed (zpowersHom V one) ((injective_iff_map_eq_one _).mpr fun x h => ?_)
  have h : one^x.toAdd = 1 := h
  by_contra ne
  have pos : 0 < x.toAdd.natAbs := Int.natAbs_pos.mpr ne
  refine one_ne (torsion_free_V pos ?_)
  rcases Int.natAbs_eq x.toAdd with e|e
  · rw [e,zpow_natCast] at h
    exact h
  · rw [e,zpow_neg,zpow_natCast,inv_eq_one] at h
    exact h

/-- `ℤ ≀ ℤ` is not locally virtually polycyclic. -/
theorem ZZ_not_local : ¬ LocalPoly (Wr Z Z) := by
  intro h
  have : Group.FG (Wr Z Z) := Lamps.fg
  have top : Group.FG (⊤ : Subgroup (Wr Z Z)) := Group.fg_def.mp this
  obtain ⟨E,hE⟩ := fg_below ⊤ (h ⊤ top) (right (F := Z) (J := Z)).ker le_top
  exact ker_not_fg E hE

theorem G_not_local : ¬ LocalPoly G := by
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

/-- If `M` is a locally finite normal subgroup, then `Λ/M` is not locally virtually polycyclic. -/
theorem lamps_quotient (M : Subgroup Λ) [M.Normal] (fin : LocallyFiniteGroup M) :
    ¬ LocalPoly (Λ ⧸ M) := by
  have le : M ≤ (right (F := A₅) (J := G)).ker := by
    intro u hu
    have : Finite (Subgroup.zpowers (⟨u,hu⟩ : M)) := fin _ inferInstance
    obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
    exact free_G _ m hm (by rw [← map_pow,show u^m = 1 from congrArg Subtype.val k,map_one])
  let f : Λ ⧸ M →* G := QuotientGroup.lift M right le
  exact fun h => G_not_local (poly_map f (fun g => by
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

end PolycyclicQuotients.Example
