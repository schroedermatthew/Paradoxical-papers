import PolycyclicQuotients.Kernels
import MetabelianProof.CutIntegral
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Polycyclic groups and groups of finite Hirsch length

Polycyclic groups, and groups with a finite normal series whose top factor is finite and whose other
factors are abelian of finite rational rank. At the end come the conditions on the finitely
generated subgroups of a group. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical commutatorElement IsMulCommutative TensorProduct
open Factors MetabelianHyperfinite

/-! ### Polycyclic groups -/

/-- A group is polycyclic if it is trivial, or if it has a polycyclic normal subgroup `N` such that
`G/N` is cyclic. -/
inductive Polycyclic : (G : Type) → [Group G] → Prop
  | trivial (G : Type) [Group G] [Subsingleton G] : Polycyclic G
  | step {G : Type} [Group G] (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
      (h : Polycyclic N) : Polycyclic G

/-- A group is virtually polycyclic if it has a polycyclic subgroup of finite index. -/
def VirtuallyPolycyclic (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Polycyclic H

namespace Polycyclic
variable {G K : Type} [Group G] [Group K]

theorem comap (p : Polycyclic G) (f : K →* G) (inj : Function.Injective f) : Polycyclic K := by
  induction p generalizing K with
  | trivial G =>
    have : Subsingleton K := inj.subsingleton
    exact .trivial K
  | @step G _ N n c q ih =>
    let H := N.comap f
    have : H.Normal := n.comap f
    let φ := QuotientGroup.map H N f le_rfl
    have : IsCyclic (K ⧸ H) := isCyclic_of_injective φ (by
      intro x y e
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective H y
      change (f a : G ⧸ N) = (f b : G ⧸ N) at e
      have m := QuotientGroup.eq.mp e
      rw [← map_inv,← map_mul] at m
      exact QuotientGroup.eq.mpr (show a⁻¹*b ∈ H from m))
    let r : H →* N := (f.comp H.subtype).codRestrict N fun x => x.property
    exact .step H (ih r fun a b e => Subtype.ext (inj (congrArg Subtype.val e)))

theorem map (p : Polycyclic G) (f : G →* K) (sur : Function.Surjective f) : Polycyclic K := by
  induction p generalizing K with
  | trivial G =>
    have : Subsingleton K := sur.subsingleton
    exact .trivial K
  | @step G _ N n c q ih =>
    have : (N.map f).Normal := n.map f sur
    have : IsCyclic (K ⧸ N.map f) := isCyclic_of_surjective
      (QuotientGroup.map N (N.map f) f (Subgroup.le_comap_map _ _))
      (QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp sur) _)
    exact .step (N.map f) (ih _ (f.subgroupMap_surjective N))

theorem fg (p : Polycyclic G) : Group.FG G := by
  induction p with
  | trivial G => infer_instance
  | @step G _ N n c q ih =>
    have : Group.FG (G ⧸ N) := by
      obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
      exact Group.isMulFG_iff.mpr ⟨{g},by
        rw [Finset.coe_singleton,← Subgroup.zpowers_eq_closure,hg]⟩
    exact IsMulFG.of_subgroup_quotient N

theorem solvable (p : Polycyclic G) : Group.IsSolvable G := by
  induction p with
  | trivial G => infer_instance
  | @step G _ N n c q ih =>
    have : Group.IsSolvable (G ⧸ N) :=
      Group.isSolvable_of_comm fun a b =>
        (inferInstance : IsMulCommutative (G ⧸ N)).is_comm.comm a b
    exact Group.isSolvable_of_subgroup_quotient N

theorem of_cyclic (G : Type) [Group G] [IsCyclic G] : Polycyclic G := by
  have : IsCyclic (G ⧸ (⊥ : Subgroup G)) :=
    isCyclic_of_surjective (QuotientGroup.mk' ⊥) (QuotientGroup.mk'_surjective ⊥)
  exact .step ⊥ (.trivial _)

/-- A group is polycyclic if it has a homomorphism into a polycyclic group with a polycyclic
kernel. -/
theorem of_hom (p : Polycyclic K) (f : G →* K) (ker : Polycyclic f.ker) : Polycyclic G := by
  induction p generalizing G with
  | trivial K =>
    exact ker.comap ((MonoidHom.id G).codRestrict f.ker fun g => Subsingleton.elim _ _)
      fun a b e => congrArg Subtype.val e
  | @step K _ N n c q ih =>
    let M := N.comap f
    have : M.Normal := n.comap f
    let φ := QuotientGroup.map M N f le_rfl
    have : IsCyclic (G ⧸ M) := isCyclic_of_injective φ (by
      intro x y e
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective M x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective M y
      change (f a : K ⧸ N) = (f b : K ⧸ N) at e
      have m := QuotientGroup.eq.mp e
      rw [← map_inv,← map_mul] at m
      exact QuotientGroup.eq.mpr (show a⁻¹*b ∈ M from m))
    let r : M →* N := (f.comp M.subtype).codRestrict N fun x => x.property
    refine .step M (ih r (ker.comap ?_ ?_))
    · exact (M.subtype.comp r.ker.subtype).codRestrict f.ker fun x =>
        congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)
    · intro a b e
      have e : a.val.val = b.val.val := congrArg (fun u : f.ker => u.val) e
      exact Subtype.ext (Subtype.ext e)

/-- The groups `ℤ^ι` for a finite type `ι` are polycyclic. -/
theorem functions (ι : Type) [Finite ι] : Polycyclic (Multiplicative (ι → ℤ)) := by
  have main (m : ℕ) : Polycyclic (Multiplicative (Fin m → ℤ)) := by
    induction m with
    | zero => exact .trivial _
    | succ m ih =>
      let f : Multiplicative (Fin (m+1) → ℤ) →* Multiplicative ℤ :=
        (Pi.evalAddMonoidHom (fun _ => ℤ) 0).toMultiplicative
      let g : Multiplicative (Fin (m+1) → ℤ) →* Multiplicative (Fin m → ℤ) :=
        (AddMonoidHom.mk' (fun (u : Fin (m+1) → ℤ) j => u j.succ) fun _ _ => rfl).toMultiplicative
      refine (of_cyclic (Multiplicative ℤ)).of_hom f (ih.comap (g.comp f.ker.subtype) ?_)
      intro a b e
      refine Subtype.ext (congrArg Multiplicative.ofAdd (funext fun j => ?_))
      have ha : a.val.toAdd 0 = 0 := a.property
      have hb : b.val.toAdd 0 = 0 := b.property
      induction j using Fin.cases with
      | zero => exact ha.trans hb.symm
      | succ j => exact congrFun (show (fun j : Fin m => a.val.toAdd j.succ) = _ from e) j
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  exact (main _).comap (AddMonoidHom.mk' (fun (u : ι → ℤ) j => u (e j))
    fun _ _ => rfl).toMultiplicative fun a b h => by
      have k : a.toAdd = b.toAdd := funext fun i => by
        have := congrFun (show (fun j => a.toAdd (e j)) = fun j => b.toAdd (e j) from h) (e.symm i)
        simpa using this
      exact k

end Polycyclic

namespace VirtuallyPolycyclic
variable {G K : Type} [Group G] [Group K]

theorem comap (p : VirtuallyPolycyclic G) (f : K →* G) (inj : Function.Injective f) :
    VirtuallyPolycyclic K := by
  obtain ⟨N,i,q⟩ := p
  let H := N.comap f
  let r : H →* N := (f.comp H.subtype).codRestrict N fun x => x.property
  exact ⟨H,inferInstance,q.comap r fun a b e => Subtype.ext (inj (congrArg Subtype.val e))⟩

theorem map (p : VirtuallyPolycyclic G) (f : G →* K) (sur : Function.Surjective f) :
    VirtuallyPolycyclic K := by
  obtain ⟨N,i,q⟩ := p
  exact ⟨N.map f,Subgroup.FiniteIndex.map_of_surjective N sur,
    q.map _ (f.subgroupMap_surjective N)⟩

theorem of_polycyclic (p : Polycyclic G) : VirtuallyPolycyclic G :=
  ⟨⊤,inferInstance,p.comap _ (⊤ : Subgroup G).subtype_injective⟩

/-- There is also a normal polycyclic subgroup of finite index. -/
theorem core (p : VirtuallyPolycyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Polycyclic N := by
  obtain ⟨N,i,q⟩ := p
  exact ⟨N.normalCore,inferInstance,inferInstance,
    q.comap _ (Subgroup.inclusion_injective N.normalCore_le)⟩

theorem fg (p : VirtuallyPolycyclic G) : Group.FG G := by
  obtain ⟨N,n,i,q⟩ := p.core
  have := q.fg
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact IsMulFG.of_subgroup_quotient N

/-- All subgroups of a virtually polycyclic group are finitely generated. -/
theorem all_fg (p : VirtuallyPolycyclic G) (B : Subgroup G) : Group.FG B :=
  (p.comap _ B.subtype_injective).fg

end VirtuallyPolycyclic

/-- All subgroups of a virtually polycyclic subgroup are generated by finite sets. -/
theorem fg_below {Γ : Type} [Group Γ] (H : Subgroup Γ) (h : VirtuallyPolycyclic H)
    (B : Subgroup Γ) (le : B ≤ H) : ∃ E : Finset Γ, Subgroup.closure (↑E : Set Γ) = B := by
  have := h.all_fg (B.subgroupOf H)
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp this
  let ι : (B.subgroupOf H) →* Γ := H.subtype.comp (B.subgroupOf H).subtype
  refine ⟨fin.toFinset.image ι,?_⟩
  rw [Finset.coe_image,Set.Finite.coe_toFinset,← MonoidHom.map_closure,hS]
  ext g
  constructor
  · rintro ⟨a,-,rfl⟩
    exact a.property
  · intro hg
    exact ⟨⟨⟨g,le hg⟩,hg⟩,Subgroup.mem_top _,rfl⟩

/-! ### The rational rank -/

section Rank
variable {G : Type} [Group G]

/-- Any `d + 1` elements of `M` are dependent modulo `N`. For a commutative factor `M/N` this says
that its rational rank is at most `d`. -/
def RankLE (N M : Subgroup G) (d : ℕ) : Prop := ∀ x : Fin (d+1) → G, (∀ j, x j ∈ M) →
  ∃ m : Fin (d+1) → ℤ, m ≠ 0 ∧ (List.ofFn fun j => x j ^ m j).prod ∈ N

theorem map_powers {K : Type} [Group K] (f : G →* K) {d : ℕ} (x : Fin d → G) (m : Fin d → ℤ) :
    f (List.ofFn fun j => x j ^ m j).prod = (List.ofFn fun j => f (x j) ^ m j).prod := by
  rw [map_list_prod,List.map_ofFn]
  congr 2
  funext j
  exact map_zpow f (x j) (m j)

theorem powers_sum {A : Type} [CommGroup A] {d : ℕ} (x : Fin d → A) (m : Fin d → ℤ) :
    Additive.ofMul (List.ofFn fun j => x j ^ m j).prod = ∑ j, m j • Additive.ofMul (x j) := by
  rw [List.prod_ofFn,ofMul_prod]
  rfl

/-- The number `abelianRank D` of RayjunWang's proof is at most `d` if any `d + 1` elements of `D`
are dependent. -/
theorem rank_le (D : Subgroup G) (comm : IsMulCommutative D) (d : ℕ) (h : RankLE ⊥ D d) :
    abelianRank D ≤ d := by
  by_contra no
  rw [← Cut.finrank_rationalized_eq_abelianRank] at no
  push Not at no
  have : Module.Finite ℚ (Cut.Rationalized (Additive D)) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨κ,a,inj,sp,li⟩ := exists_linearIndependent' ℚ
    (fun u : Additive D => Cut.rationalize (Additive D) u)
  have top : Submodule.span ℚ
      (Set.range fun u : Additive D => Cut.rationalize (Additive D) u) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun u => ?_
    induction u using TensorProduct.inductionOn with
    | tmul q u =>
      have e : q ⊗ₜ[ℤ] u = q • Cut.rationalize (Additive D) u := by
        change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] u)
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
    | add u v hu hv => exact add_mem hu hv
  have : Finite κ := li.finite
  let _ := Fintype.ofFinite κ
  have card : Module.finrank ℚ (Cut.Rationalized (Additive D)) = Fintype.card κ :=
    Module.finrank_eq_card_basis (Module.Basis.mk li (by rw [sp,top]))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card κ by rw [Fintype.card_fin]; omega)
  obtain ⟨m,ne,hm⟩ := h (fun j => (a (e j)).toMul.val) fun j => (a (e j)).toMul.property
  have hm : (List.ofFn fun j => (a (e j)).toMul ^ m j).prod = 1 := by
    apply Subtype.ext
    have := map_powers D.subtype (fun j => (a (e j)).toMul) m
    exact this.trans (Subgroup.mem_bot.mp hm)
  have sum : ∑ j, (m j : ℚ) • Cut.rationalize (Additive D) (a (e j)) = 0 := by
    have := congrArg (fun u => Cut.rationalize (Additive D) (Additive.ofMul u)) hm
    simp only [powers_sum,map_sum,map_zsmul,ofMul_one,map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℚ (m j) _
  have z := Fintype.linearIndependent_iff.mp (li.comp e e.injective) (fun j => (m j : ℚ)) sum
  exact ne (funext fun j => by exact_mod_cast z j)

/-- A finitely generated commutative factor has a finite rational rank. -/
theorem rank_fg {N M : Subgroup G} [N.Normal] (ab : ∀ a ∈ M, ∀ b ∈ M, ⁅a,b⁆ ∈ N) (fg : Group.FG M) :
    ∃ d, RankLE N M d := by
  let p := QuotientGroup.mk' N
  let A := M.map p
  have comm : IsMulCommutative A := IsMulCommutative.of_comm fun u v => by
    obtain ⟨_,a,ha,rfl⟩ := u
    obtain ⟨_,b,hb,rfl⟩ := v
    have := (QuotientGroup.eq_one_iff ⁅a,b⁆).mpr (ab a ha b hb)
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp
      ((map_commutatorElement p a b).symm.trans this))
  have : Group.FG A := Group.fg_of_surjective (p.subgroupMap_surjective M)
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  refine ⟨Module.finrank ℤ (Additive A),fun x hx => ?_⟩
  let y (j) : A := ⟨p (x j),x j,hx j,rfl⟩
  have dep : ¬ LinearIndependent ℤ fun j => Additive.ofMul (y j) := fun li => by
    have := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨m,sum,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨m,fun e => hj (congrFun e j),?_⟩
  rw [← powers_sum] at sum
  have one : (List.ofFn fun j => y j ^ m j).prod = 1 := sum
  have := (map_powers A.subtype y m).symm.trans (congrArg A.subtype one)
  exact (QuotientGroup.eq_one_iff _).mp ((map_powers p x m).trans this)

/-- The rational rank of an abelian group is finite if this holds for a subgroup and for the
quotient. Here `(d + 1) * (e + 1)` elements are divided into `e + 1` blocks. Each block has a
nontrivial product in the subgroup, and these products are dependent. -/
theorem RankLE.trans {A : Type} [CommGroup A] {K N M : Subgroup A} {d e : ℕ} (h : RankLE N M d)
    (k : RankLE K N e) : RankLE K M ((e+1)*(d+1)-1) := by
  have size : (e+1)*(d+1)-1+1 = (e+1)*(d+1) :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  intro x hx
  let ι : Fin (e+1) × Fin (d+1) ≃ Fin ((e+1)*(d+1)-1+1) :=
    finProdFinEquiv.trans (finCongr size.symm)
  choose m ne hm using fun b : Fin (e+1) => h (fun j => x (ι (b,j))) fun j => hx _
  obtain ⟨n,nn,hn⟩ := k (fun b => (List.ofFn fun j => x (ι (b,j)) ^ m b j).prod) hm
  refine ⟨fun i => n (ι.symm i).1 * m (ι.symm i).1 (ι.symm i).2,fun z => nn (funext fun b => ?_),?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp (ne b)
    have := congrFun z (ι (b,j))
    simp only [Equiv.symm_apply_apply,Pi.zero_apply,mul_eq_zero] at this
    exact this.resolve_right hj
  · have e : (List.ofFn fun i => x i ^ (n (ι.symm i).1 * m (ι.symm i).1 (ι.symm i).2)).prod =
        (List.ofFn fun b => (List.ofFn fun j => x (ι (b,j)) ^ m b j).prod ^ n b).prod := by
      refine Additive.ofMul.injective ?_
      rw [powers_sum,powers_sum,← Equiv.sum_comp ι,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [powers_sum,Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply,mul_smul]
    rw [e]
    exact hn

end Rank

/-! ### Groups of finite Hirsch length -/

/-- The group has normal subgroups `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` such that `G/S 0` is finite and every
factor is abelian of finite rational rank. These are the virtually solvable groups of finite Hirsch
length. -/
def FiniteHirsch (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (S : ℕ → Subgroup G) (_ : ∀ i, (S i).Normal) (d : ℕ → ℕ), Finite (G ⧸ S 0) ∧
    S n = ⊥ ∧ (∀ i, S (i+1) ≤ S i) ∧
    ∀ i < n, (∀ a ∈ S i, ∀ b ∈ S i, ⁅a,b⁆ ∈ S (i+1)) ∧ RankLE (S (i+1)) (S i) (d i)

theorem VirtuallyPolycyclic.finiteHirsch {G : Type} [Group G] (h : VirtuallyPolycyclic G) :
    FiniteHirsch G := by
  obtain ⟨N,nm,ix,q⟩ := h.core
  obtain ⟨n,C,ab⟩ := Factors.solvable q.solvable
  choose d hd using fun i => rank_fg (ab i) (h.all_fg (C.S i))
  refine ⟨n,C.S,inferInstance,d,?_,C.bot,C.down,fun i _ => ⟨ab i,hd i⟩⟩
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  rw [C.top]
  exact this

namespace FiniteHirsch
variable {G K : Type} [Group G] [Group K]

/-- Subgroups of a group of finite Hirsch length are of finite Hirsch length. -/
theorem comap (h : FiniteHirsch G) (f : K →* G) (inj : Function.Injective f) : FiniteHirsch K := by
  obtain ⟨n,M,nm,d,fin,bot,down,fac⟩ := h
  refine ⟨n,fun i => (M i).comap f,fun i => (nm i).comap f,d,?_,?_,
    fun i => Subgroup.comap_mono (down i),fun i hi => ⟨fun a ha b hb => ?_,fun x hx => ?_⟩⟩
  · refine Finite.of_injective (QuotientGroup.map ((M 0).comap f) (M 0) f le_rfl) ?_
    intro x y e
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
    change (f a : G ⧸ M 0) = (f b : G ⧸ M 0) at e
    have m := QuotientGroup.eq.mp e
    rw [← map_inv,← map_mul] at m
    exact QuotientGroup.eq.mpr (show a⁻¹*b ∈ (M 0).comap f from m)
  · change (M n).comap f = ⊥
    rw [bot]
    exact (MonoidHom.ker_eq_bot_iff f).mpr inj
  · change f _ ∈ M (i+1)
    rw [map_commutatorElement]
    exact (fac i hi).1 _ ha _ hb
  · obtain ⟨m,ne,hm⟩ := (fac i hi).2 (fun j => f (x j)) hx
    refine ⟨m,ne,?_⟩
    change f _ ∈ M (i+1)
    rw [map_powers]
    exact hm

/-- Quotients of a group of finite Hirsch length are of finite Hirsch length. -/
theorem map (h : FiniteHirsch G) (f : G →* K) (sur : Function.Surjective f) : FiniteHirsch K := by
  obtain ⟨n,M,nm,d,fin,bot,down,fac⟩ := h
  have nm' (i : ℕ) : ((M i).map f).Normal := (nm i).map f sur
  refine ⟨n,fun i => (M i).map f,nm',d,?_,?_,
    fun i => Subgroup.map_mono (down i),fun i hi => ⟨?_,fun x hx => ?_⟩⟩
  · exact Finite.of_surjective (QuotientGroup.map (M 0) ((M 0).map f) f (Subgroup.le_comap_map _ _))
      (QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp sur) _)
  · change (M n).map f = ⊥
    rw [bot,Subgroup.map_bot]
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,(fac i hi).1 a ha b hb,map_commutatorElement f a b⟩
  · choose y hy e using hx
    obtain ⟨m,ne,hm⟩ := (fac i hi).2 y hy
    refine ⟨m,ne,_,hm,?_⟩
    rw [map_powers]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j => by rw [e j]))

/-- An abelian group of finite Hirsch length has a finite rational rank. -/
theorem rank {A : Type} [CommGroup A] (h : FiniteHirsch A) : ∃ d, RankLE (⊥ : Subgroup A) ⊤ d := by
  obtain ⟨n,M,nm,d,fin,bot,down,fac⟩ := h
  have main (i : ℕ) (hi : i ≤ n) : ∃ e, RankLE (M i) ⊤ e := by
    induction i with
    | zero =>
      refine ⟨0,fun x _ => ⟨fun _ => (M 0).index,fun z => ?_,?_⟩⟩
      · have : (M 0).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        have z := congrFun z 0
        rw [Pi.zero_apply] at z
        exact this.index_ne_zero (by exact_mod_cast z)
      · simpa using (M 0).pow_index_mem (x 0)
    | succ i ih =>
      obtain ⟨e,he⟩ := ih (by omega)
      exact ⟨_,he.trans (fac i hi).2⟩
  exact bot ▸ main n le_rfl

end FiniteHirsch

/-! ### Conditions on the finitely generated subgroups -/

/-- Every finitely generated subgroup is virtually polycyclic. -/
def LocalPoly (Q : Type) [Group Q] : Prop :=
  ∀ H : Subgroup Q, Group.FG H → VirtuallyPolycyclic H

/-- Every finitely generated subgroup is of finite Hirsch length. -/
def LocalHirsch (Q : Type) [Group Q] : Prop := ∀ H : Subgroup Q, Group.FG H → FiniteHirsch H

theorem LocalPoly.hirsch {Q : Type} [Group Q] (h : LocalPoly Q) : LocalHirsch Q :=
  fun H fg => (h H fg).finiteHirsch

/-- A finitely generated subgroup of a quotient is the image of a finitely generated subgroup. -/
theorem lift_fg {A B : Type} [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f)
    (H : Subgroup B) (fg : Group.FG H) : ∃ K : Subgroup A, Group.FG K ∧ K.map f = H := by
  obtain ⟨S,hS⟩ := Subgroup.isMulFG_iff.mp fg
  choose g hg using sur
  refine ⟨Subgroup.closure (↑(S.image g) : Set A),Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩,?_⟩
  rw [MonoidHom.map_closure,Finset.coe_image,Set.image_image]
  simpa only [hg,Set.image_id'] using hS

section Local
variable {A B : Type} [Group A] [Group B]

theorem LocalPoly.comap (f : A →* B) (inj : Function.Injective f) (h : LocalPoly B) :
    LocalPoly A := by
  intro H fg
  have s := h (H.map f) (Group.fg_of_surjective (f.subgroupMap_surjective H))
  exact s.comap (H.equivMapOfInjective f inj).toMonoidHom (H.equivMapOfInjective f inj).injective

/-- If `f` is surjective, then the quotient by its kernel is isomorphic to its image. -/
theorem LocalPoly.ker (h : LocalPoly B) (f : A →* B) (sur : Function.Surjective f) :
    LocalPoly (A ⧸ f.ker) :=
  h.comap (QuotientGroup.quotientKerEquivOfSurjective f sur).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f sur).injective

theorem LocalHirsch.comap (f : A →* B) (inj : Function.Injective f) (h : LocalHirsch B) :
    LocalHirsch A := by
  intro H fg
  have s := h (H.map f) (Group.fg_of_surjective (f.subgroupMap_surjective H))
  exact s.comap (H.equivMapOfInjective f inj).toMonoidHom (H.equivMapOfInjective f inj).injective

theorem LocalHirsch.map (f : A →* B) (sur : Function.Surjective f) (h : LocalHirsch A) :
    LocalHirsch B := by
  intro H fg
  obtain ⟨K,fK,rfl⟩ := lift_fg f sur H fg
  exact (h K fK).map _ (f.subgroupMap_surjective K)

end Local

end PolycyclicQuotients
