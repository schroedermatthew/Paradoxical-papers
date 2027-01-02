import PolycyclicQuotients.Induction
import PolycyclicQuotients.Lamps
import PolycyclicQuotients.Terms

/-! # Extensions and iterated wreath products

Corollary 31. The class of groups with a chain as in Theorem 30 is closed under extensions by
tractable and by solvable normal subgroups. This is applied to the kernel `A^(J)` of the projection
`A ≀ J → J`. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise commutatorElement
open FiniteSeries FiniteSeries.Paint Factors
open SolvableHyperfinite.Charts (Kernel)

/-! ### Groups with a chain -/

/-- The group `Γ` has a chain of normal subgroups as in Theorem 30. -/
def Chained (Γ : Type) [Group Γ] : Prop :=
  ∃ (n : ℕ) (S : ℕ → Subgroup Γ) (_ : ∀ i, (S i).Normal), S n = ⊥ ∧ (∀ i, S (i+1) ≤ S i) ∧
    (∀ i < n, Kernel ((S i).map (QuotientGroup.mk' (S (i+1))))) ∧ LocalCentral (Γ ⧸ S 0)

section Chains
variable {Γ Q : Type} [Group Γ] [Countable Γ] [Group Q]

/-- By Theorem 30 all systems of records over such a group are regular. -/
theorem Chained.regular (h : Chained Γ) : AllRegular Γ := by
  obtain ⟨n,S,_,bot,down,fac,loc⟩ := h
  exact chain n S bot down fac loc

/-- If condition (a) holds for `Γ`, then the chain with the term `1` is enough. -/
theorem LocalCentral.chained (h : LocalCentral Γ) : Chained Γ := by
  refine ⟨0,fun _ => ⊥,fun _ => inferInstance,rfl,fun _ => le_rfl,fun i hi => by omega,?_⟩
  have : Countable (Γ ⧸ (⊥ : Subgroup Γ)) := (QuotientGroup.mk'_surjective _).countable
  exact h.comap (QuotientGroup.quotientBot (G := Γ)).toMonoidHom
    (QuotientGroup.quotientBot (G := Γ)).injective

/-- An extension by a tractable normal subgroup. The new chain consists of the preimages of the
terms of the old chain and of `1`. -/
theorem Chained.lift {π : Γ →* Q} (h : Chained Q) (sur : Function.Surjective π)
    (ker : Kernel π.ker) : Chained Γ := by
  obtain ⟨n,S,_,bot,down,fac,loc⟩ := h
  let T (i : ℕ) : Subgroup Γ := if i ≤ n then (S i).comap π else ⊥
  have old {i : ℕ} (h : i ≤ n) : T i = (S i).comap π := ite_eq_left h
  have new {i : ℕ} (h : ¬ i ≤ n) : T i = ⊥ := ite_eq_right h
  have nm (i : ℕ) : (T i).Normal := by
    simp only [T]
    split <;> infer_instance
  refine ⟨n+1,T,nm,new (by omega),fun i => ?_,fun i hi => ?_,?_⟩
  · by_cases h : i+1 ≤ n
    · rw [old h,old (by omega)]
      exact Subgroup.comap_mono (down i)
    · rw [new h]
      exact bot_le
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · refine kernel_factor (old h).symm (old h.le).symm ?_
      have k : ((QuotientGroup.mk' (S (i+1))).comp π).ker = (S (i+1)).comap π := by
        rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk']
      refine (kernel_image (φ := (QuotientGroup.mk' (S (i+1))).comp π)
        ((QuotientGroup.mk'_surjective _).comp sur) k).mpr ?_
      rw [← Subgroup.map_map,Subgroup.map_comap_eq_self_of_surjective sur]
      exact fac i h
    · refine (kernel_last (new (by omega))).mpr ?_
      rw [old le_rfl,bot]
      exact ker
  · let f := (QuotientGroup.mk' (S 0)).comp π
    have k : f.ker = (S 0).comap π := by rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk']
    have onto : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp sur
    have : Countable (Γ ⧸ f.ker) := (QuotientGroup.mk'_surjective _).countable
    exact LocalCentral.congr ((old (Nat.zero_le n)).trans k.symm)
      (loc.comap (QuotientGroup.quotientKerEquivOfSurjective f onto).toMonoidHom
        (QuotientGroup.quotientKerEquivOfSurjective f onto).injective)

/-- An extension by a solvable normal subgroup. -/
theorem Chained.solvable {π : Γ →* Q} (h : Chained Q) (sur : Function.Surjective π)
    (ker : Group.IsSolvable π.ker) : Chained Γ := by
  obtain ⟨n,C,ab⟩ := Factors.solvable ker
  have count (i : ℕ) : Countable (Γ ⧸ C.S i) := (QuotientGroup.mk'_surjective (C.S i)).countable
  have main (i : ℕ) : Chained (Γ ⧸ C.S i) := by
    induction i with
    | zero =>
      let f : Γ ⧸ C.S 0 →* Q := QuotientGroup.lift (C.S 0) π fun g hg => by rwa [C.top] at hg
      refine h.lift (π := f) (fun q => ?_) ?_
      · obtain ⟨g,rfl⟩ := sur q
        exact ⟨g,rfl⟩
      · refine kernel_congr (A := ⊥) (le_antisymm bot_le fun q hq => ?_) kernel_trivial
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
        have : g ∈ C.S 0 := by rw [C.top]; exact hq
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr this)
    | succ i ih =>
      refine ih.lift (projection_onto (C.down i)) ?_
      rw [projection_ker]
      exact basic_kernel (Or.inl (ab i))
  refine (main n).lift (QuotientGroup.mk'_surjective (C.S n)) ?_
  rw [QuotientGroup.ker_mk',C.bot]
  exact kernel_trivial

end Chains

/-! ### The kernel of `A ≀ J → J` -/

/-- For all `a` and `b` there is a number `k` with `a + b*i ≤ E_k(i)` for all `i`. -/
theorem tower_linear (a b : ℕ) : ∃ k, ∀ i, a+b*i ≤ tower i k := by
  refine ⟨a+b+1,fun i => ?_⟩
  calc a+b*i ≤ (i+1)*(a+b) := by nlinarith [Nat.zero_le (a*i)]
    _ ≤ 2^i*2^(a+b) := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self.le
    _ = 2^(i+(a+b)) := (pow_add 2 i (a+b)).symm
    _ ≤ 2^tower i (a+b) := Nat.pow_le_pow_right (by decide) (base_le i (a+b))

/-- For all `a`, `c` and `s` there is a number `k` with `a^(c*s^i) ≤ E_k(i)` for all `i`. -/
theorem tower_double (a c s : ℕ) : ∃ k, ∀ i, a^(s^i*c) ≤ tower i k := by
  obtain ⟨k,hk⟩ := tower_linear (a*c) s
  have two (x : ℕ) : x ≤ 2^x := Nat.lt_two_pow_self.le
  refine ⟨k+2,fun i => ?_⟩
  calc a^(s^i*c) ≤ (2^a)^(s^i*c) := Nat.pow_le_pow_left (two a) _
    _ = 2^(a*c*s^i) := by rw [← pow_mul]; ring_nf
    _ ≤ 2^(2^(a*c)*(2^s)^i) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (two _) (Nat.pow_le_pow_left (two s) i))
    _ = 2^2^(a*c+s*i) := by rw [← pow_mul,← pow_add]
    _ ≤ 2^2^tower i k := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (hk i))

/-- What holds for `1` and is preserved by multiplication with elements of `S` holds on `S^i`. -/
theorem power_induction {G : Type} [Group G] {S : Finset G} {p : G → Prop} (one : p 1)
    (mul : ∀ a b, p a → b ∈ S → p (a*b)) (i : ℕ) : ∀ w ∈ S^i, p w := by
  induction i with
  | zero =>
    intro w hw
    rw [pow_zero,Finset.mem_one] at hw
    rwa [hw]
  | succ i ih =>
    intro w hw
    rw [pow_succ] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hw
    exact mul a b (ih a ha) hb

/-- A series with the two terms `1` and `L`. -/
theorem slow_one {G : Type} [Group G] {L : Subgroup G} [nm : L.Normal] (h : Growth ⊥ L) :
    SlowSeries L := by
  let K : Bool → Subgroup G := fun b => if b then L else ⊥
  have f : K false = ⊥ := rfl
  have t : K true = L := rfl
  have norm (b : Bool) : (K b).Normal := by
    cases b
    · exact inferInstanceAs (⊥ : Subgroup G).Normal
    · exact nm
  refine ⟨Bool,inferInstance,inferInstance,inferInstance,inferInstance,K,norm,f,t,?_,?_,?_⟩
  · intro a b le
    cases a
    · exact bot_le
    · cases b
      · exact absurd le (by decide)
      · exact le_rfl
  · intro i pos lim
    cases i
    · exact absurd pos (by decide)
    · exact (lim ⟨false,by decide⟩).elim
  · intro i j le
    cases i
    · cases j
      · exact absurd le.lt (by decide)
      · exact h
    · cases j
      · exact absurd le.lt (by decide)
      · exact absurd le.lt (by decide)

namespace Lamps
variable {F J : Type} [Group F] [Group J]

theorem coord_move (u v : Wr F J) (j : J) : coord (u*v) j = coord u j * coord v (u.right⁻¹*j) := rfl

/-- The configurations of lamps with values in `A` that are trivial outside `Y`. -/
def box (A : Subgroup F) (Y : Finset J) : Subgroup (Wr F J) where
  carrier := {u | u ∈ (right (F := F) (J := J)).ker ∧ (∀ j, coord u j ∈ A) ∧
    ∀ j ∉ Y, coord u j = 1}
  one_mem' := ⟨one_mem _,fun _ => A.one_mem,fun _ _ => rfl⟩
  mul_mem' := fun {u v} ⟨hu,a,b⟩ ⟨hv,c,d⟩ => ⟨mul_mem hu hv,fun j => by
    rw [coord_mul hu]
    exact A.mul_mem (a j) (c j),fun j hj => by rw [coord_mul hu,b j hj,d j hj,one_mul]⟩
  inv_mem' := fun {u} ⟨hu,a,b⟩ => ⟨inv_mem hu,fun j => by
    rw [coord_inv hu]
    exact A.inv_mem (a j),fun j hj => by rw [coord_inv hu,b j hj,inv_one]⟩

theorem box_card (A : Subgroup F) [Finite A] (Y : Finset J) :
    Finite (box A Y) ∧ Nat.card (box A Y) ≤ Nat.card A^Y.card := by
  let f (u : box A Y) (j : Y) : A := ⟨coord u.val j,u.property.2.1 j⟩
  have inj : Function.Injective f := fun u v e => by
    refine Subtype.ext (ker_ext u.property.1 v.property.1 fun j => ?_)
    by_cases h : j ∈ Y
    · exact congrArg Subtype.val (congrFun e ⟨j,h⟩)
    · rw [u.property.2.2 j h,v.property.2.2 j h]
  refine ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans_eq ?_⟩
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := Y),Fintype.card_coe]

/-- The coordinates at which an element of `E` has a nontrivial lamp. -/
def places (E : Finset (Wr F J)) : Finset J := E.biUnion fun u => u.left.toAdd.support

/-- The values of the lamps of the elements of `E`. -/
def values (E : Finset (Wr F J)) : Finset F :=
  E.biUnion fun u => u.left.toAdd.support.image (coord u)

theorem places_spec {E : Finset (Wr F J)} {u : Wr F J} (hu : u ∈ E) {j : J} (hj : j ∉ places E) :
    coord u j = 1 := by
  by_contra no
  exact hj (Finset.mem_biUnion.mpr ⟨u,hu,Finsupp.mem_support_iff.mpr no⟩)

theorem values_spec {E : Finset (Wr F J)} {u : Wr F J} (hu : u ∈ E) (j : J) :
    coord u j ∈ Subgroup.closure (↑(values E) : Set F) := by
  by_cases h : coord u j = 1
  · rw [h]
    exact one_mem _
  · exact Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨u,hu,
      Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)⟩)

end Lamps

section Wreath
open Lamps
attribute [-instance] instDecidableEqSemidirectProduct
variable {F J : Type} [Group F] [Group J]

/-- If `F` is locally finite, then so is `F^(J)`. -/
theorem wreath_finite (h : LocallyFiniteGroup F) :
    LocallyFiniteGroup (right (F := F) (J := J)).ker := by
  refine (locallyFinite_iff _ (Subgroup.subtype_injective _)).mpr fun S fin sub => ?_
  let E := fin.toFinset
  let A := Subgroup.closure (↑(values E) : Set F)
  have : Finite A := h _ (Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩)
  have := (box_card A (places E)).1
  refine (Set.toFinite (box A (places E) : Set (Wr F J))).subset ((Subgroup.closure_le _).mpr ?_)
  intro u hu
  obtain ⟨a,rfl⟩ := sub hu
  have m := fin.mem_toFinset.mpr hu
  exact ⟨a.property,values_spec m,fun j => places_spec m⟩

/-- If `F` is locally finite, then the group `F^(J)` satisfies (1) in `F ≀ J`. The group `D_i` has
at most `|A|^(c*|S|^i)` elements. Here the finite group `A` contains the values of all lamps of the
elements of `C` and `S`, and `c` is the number of coordinates at which an element of `C` has a
nontrivial lamp. -/
theorem wreath_growth (h : LocallyFiniteGroup F) : Growth ⊥ (right (F := F) (J := J)).ker := by
  refine growth_bound _ _ fun C S hC one inv => ?_
  let A := Subgroup.closure (↑(values (C ∪ S)) : Set F)
  have : Finite A := h _ (Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩)
  have hA {u : Wr F J} (hu : u ∈ C ∪ S) (j : J) : coord u j ∈ A := values_spec hu j
  let Y (i : ℕ) : Finset J := (S^i).image right * places C
  -- the lamps of the products
  have prod : ∀ i, ∀ w ∈ S^i, ∀ j, coord w j ∈ A :=
    power_induction (fun _ => A.one_mem) fun a b ha hb j => by
      rw [coord_move]
      exact A.mul_mem (ha j) (hA (Finset.mem_union_right _ hb) _)
  have sub (i : ℕ) : conjugates C S i ≤ box A (Y i) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w,hw,u,hu,rfl⟩
    have ku : u.right = 1 := hC u hu
    have e (j : J) : coord (w*u*w⁻¹) j = coord w j * coord u (w.right⁻¹*j) * (coord w j)⁻¹ := by
      have k : coord w j * coord w⁻¹ (w.right⁻¹*j) = 1 := by
        rw [← coord_move,mul_inv_cancel]
        rfl
      rw [coord_move,coord_move,SemidirectProduct.mul_right,ku,mul_one,eq_inv_of_mul_eq_one_right k]
    refine ⟨(MonoidHom.normal_ker _).conj_mem u (hC u hu) w,fun j => ?_,fun j hj => ?_⟩
    · rw [e]
      exact A.mul_mem (A.mul_mem (prod i w hw j) (hA (Finset.mem_union_left _ hu) _))
        (A.inv_mem (prod i w hw j))
    · rw [e,places_spec hu (fun k => hj ?_),mul_one,mul_inv_cancel]
      exact Finset.mem_mul.mpr ⟨w.right,Finset.mem_image_of_mem _ hw,_,k,mul_inv_cancel_left _ _⟩
  obtain ⟨k,hk⟩ := tower_double (Nat.card A) (places C).card S.card
  refine ⟨k,fun i => le_trans ?_ (hk i)⟩
  obtain ⟨fin,card⟩ := box_card A (Y i)
  have : Finite (conjugates C S i) := Finite.of_injective _ (Subgroup.inclusion_injective (sub i))
  have a : Nat.card ((conjugates C S i).map (QuotientGroup.mk' ⊥)) ≤ Nat.card (conjugates C S i) :=
    Nat.card_le_card_of_surjective _ ((QuotientGroup.mk' ⊥).subgroupMap_surjective _)
  have b : Nat.card (conjugates C S i) ≤ Nat.card (box A (Y i)) :=
    Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (sub i))
  refine (a.trans (b.trans card)).trans (Nat.pow_le_pow_right Nat.card_pos ?_)
  refine (Finset.card_mul_le).trans (Nat.mul_le_mul_right _ ?_)
  exact Finset.card_image_le.trans Finset.card_pow_le

/-- If `F` is solvable, then so is `F^(J)`. -/
theorem wreath_solvable (h : Group.IsSolvable F) :
    Group.IsSolvable (right (F := F) (J := J)).ker := by
  obtain ⟨n,hn⟩ := h.solvable
  refine ⟨⟨n,(Subgroup.eq_bot_iff_forall _).mpr fun u hu => Subtype.ext ?_⟩⟩
  refine ker_ext u.property (one_mem _) fun j => ?_
  let f : (right (F := F) (J := J)).ker →* F :=
    MonoidHom.mk' (fun u => coord u.val j) fun u v => coord_mul u.property v.val j
  have := Subgroup.map_derivedSeries_le_derivedSeries f n ⟨u,hu,rfl⟩
  rw [hn] at this
  exact Subgroup.mem_bot.mp this

/-- The wreath product of a solvable or locally finite group with a group that has a chain. -/
theorem Chained.wreath [Countable F] [Countable J] (h : Chained J)
    (hF : Group.IsSolvable F ∨ LocallyFiniteGroup F) : Chained (Wr F J) := by
  rcases hF with s|fin
  · exact h.solvable onto (wreath_solvable s)
  · exact h.lift onto
      (kernel_mild ((mild_iff _).mpr ⟨wreath_finite fin,slow_one (wreath_growth fin)⟩))

/-- The groups `A₁ ≀ (A₂ ≀ (⋯ ≀ (A_m ≀ Q)⋯))`, where `Q` is a countable group that satisfies
condition (a), and each `A_i` is a countable group that is solvable or locally finite. -/
inductive IteratedWreath : (G : Type) → [Group G] → Prop
  | base (Q : Type) [Group Q] [Countable Q] (h : LocalA Q) : IteratedWreath Q
  | wreath (A G : Type) [Group A] [Countable A] [Group G]
      (h : Group.IsSolvable A ∨ LocallyFiniteGroup A) (hG : IteratedWreath G) :
      IteratedWreath (Wr A G)

theorem IteratedWreath.chained {G : Type} [Group G] (h : IteratedWreath G) :
    Countable G ∧ Chained G := by
  induction h with
  | base Q h => exact ⟨inferInstance,h.central.chained⟩
  | wreath A G h _ ih =>
    obtain ⟨_,c⟩ := ih
    exact ⟨inferInstance,c.wreath h⟩

/-- **Corollary 31.** -/
theorem IteratedWreath.hyperfinite {G X : Type} [Group G] (h : IteratedWreath G) [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] : Hyperfinite G X := by
  obtain ⟨_,c⟩ := h.chained
  exact of_regular fun D _ => c.regular X D

end Wreath

end PolycyclicQuotients
