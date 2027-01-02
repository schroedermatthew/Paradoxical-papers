import AmenableToasts.Main
import AmenableToasts.Graphs

/-! # Graphs from uniformly Borel amenable actions

A toast for the action makes every Borel graph hyperfinite and toastable whose edges come from a
finite set of group elements. The asymptotic separation index of such a graph is at most one. It is
zero only if all components are finite. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves Amenable)

/-! ### Graphs from Borel actions -/

section Actions
variable {G X : Type*} [Group G] [MulAction G X]

theorem schreier_edges (S : Finset G) : EdgesIn (schreier X (S : Set G)) S := by
  rintro x y ⟨-,⟨s,hs,e⟩|⟨s,hs,e⟩⟩
  · exact ⟨s,hs,Or.inl e⟩
  · exact ⟨s,hs,Or.inr e⟩

variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
  (hm : ∀ g : G, Measurable fun x : X => g • x)
include hm

omit [Countable G] in
theorem schreier_borel (S : Finset G) :
    MeasurableSet {p : X × X | (schreier X (S : Set G)).Adj p.1 p.2} := by
  have e : {p : X × X | (schreier X (S : Set G)).Adj p.1 p.2} =
      {p | p.1 = p.2}ᶜ ∩ {p | Adj (S ∪ S⁻¹) p.1 p.2} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      have h : (schreier X (S : Set G)).Adj x y := h
      exact ⟨h.ne,(schreier_edges S).adj h⟩
    · rintro ⟨ne,s,hs,e⟩
      refine ⟨ne,?_⟩
      rcases Finset.mem_union.mp hs with hs|hs
      · exact Or.inl ⟨s,hs,e⟩
      · exact Or.inr ⟨s⁻¹,Finset.mem_inv'.mp hs,by rw [← show s • x = y from e,inv_smul_smul]⟩
  rw [e]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter (Bounded.adj hm _).borel

omit hm [Countable G] [StandardBorelSpace X] in
/-- **Section 5.1.** If the orbit relation is an increasing union of finite Borel equivalence
relations, then the graphs whose edges lie in orbits are hyperfinite. -/
theorem hyperfinite_graph {P : ℕ → X → X → Prop} (eq : ∀ n, Equivalence (P n))
    (bor : ∀ n, MeasurableSet {p : X × X | P n p.1 p.2}) (fin : ∀ n x, {y | P n x y}.Finite)
    (up : ∀ n x y, P n x y → P (n+1) x y) (all : ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, P n x y)
    {Γ : SimpleGraph X} (borel : MeasurableSet {p : X × X | Γ.Adj p.1 p.2}) {S : Finset G}
    (edge : EdgesIn Γ S) : HyperfiniteGraph Γ := by
  let H (n : ℕ) : SimpleGraph X :=
    { Adj := fun x y => Γ.Adj x y ∧ P n x y
      symm := ⟨fun _ _ h => ⟨h.1.symm,(eq n).symm h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H,fun n => borel.inter (bor n),fun n c => ?_,fun n x y h => ⟨h.1,up n x y h.2⟩,
    fun x y => ⟨fun h => ?_,fun ⟨n,h⟩ => h.1⟩⟩
  · -- a component stays inside one class
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      refine (fin n x).subset fun y hy => ?_
      have con := (SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy)).symm
      rw [SimpleGraph.reachable_iff_reflTransGen] at con
      clear hy
      induction con with
      | refl => exact (eq n).refl x
      | tail _ k ih => exact (eq n).trans ih k.2
  · obtain ⟨g,-,e⟩ := edge.adj h
    obtain ⟨n,hn⟩ := (all x y).mp ⟨g,e⟩
    exact ⟨n,h,hn⟩

end Actions

/-! ### The index is not zero for infinite groups -/

section Lower
variable {X : Type*}

theorem finite_of_zero [MeasurableSpace X] {Γ : SimpleGraph X} (h : SeparationLE Γ 0) :
    ComponentFinite Γ := by
  obtain ⟨U,-,cov,fin⟩ := h 1
  have all (x : X) : x ∈ U 0 := by
    obtain ⟨i,hi⟩ := cov x
    rwa [Fin.fin_one_eq_zero i] at hi
  let φ : Γ →g (power Γ 1).induce (U 0) :=
    ⟨fun z => ⟨z,all z⟩,fun {a b} h => ⟨h.ne,h.toWalk,le_rfl⟩⟩
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h x =>
    refine ((fin 0 (((power Γ 1).induce (U 0)).connectedComponentMk (φ x))).image
      Subtype.val).subset fun y hy => ⟨φ y,?_,rfl⟩
    have con := SimpleGraph.ConnectedComponent.exact
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy)
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound (con.map φ))

theorem one_le_asi [MeasurableSpace X] {Γ : SimpleGraph X} (h : ¬ ComponentFinite Γ) :
    1 ≤ asi Γ := by
  refine le_sInf ?_
  rintro _ ⟨n,rfl,hn⟩
  rcases Nat.eq_zero_or_pos n with rfl|p
  · exact (h (finite_of_zero hn)).elim
  · exact_mod_cast p

variable {G : Type*} [Group G] [MulAction G X]

/-- Every element of the subgroup that `S` generates moves a point inside its component. -/
theorem reach_closure (S : Set G) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∀ x : X, (schreier X S).Reachable x (g • x) := by
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    intro x
    by_cases e : x = s • x
    · rw [← e]
    · exact SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨e,Or.inl ⟨s,hs,rfl⟩⟩)
  | one => exact fun x => by rw [one_smul]
  | mul a b _ _ ha hb => exact fun x => by rw [mul_smul]; exact (hb x).trans (ha _)
  | inv a _ ha => exact fun x => by simpa using (ha (a⁻¹ • x)).symm

/-- The components of a free action of an infinite group are infinite. -/
theorem infinite_component [Infinite G] (free : ∀ (g : G) (x : X), g • x = x → g = 1)
    {S : Set G} (gen : Subgroup.closure S = ⊤) (x : X) : ¬ ComponentFinite (schreier X S) := by
  intro h
  have inj : Function.Injective fun g : G => g • x := by
    intro a b e
    have : (b⁻¹*a) • x = x := by rw [mul_smul,show a • x = b • x from e,inv_smul_smul]
    exact (inv_mul_eq_one.mp (free _ _ this)).symm
  refine (Set.infinite_range_of_injective inj)
    ((h ((schreier X S).connectedComponentMk x)).subset ?_)
  rintro _ ⟨g,rfl⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    (SimpleGraph.ConnectedComponent.sound (reach_closure S (gen ▸ Subgroup.mem_top g) x).symm)

end Lower

/-- **Theorem 2.** Let the action of the countable group `G` on a standard Borel space be uniformly
Borel amenable, and let `Γ` be a Borel graph such that every edge has the form `{x, s • x}` with `s`
in the finite set `S`. Then `Γ` is hyperfinite and toastable, and its asymptotic separation index is
at most one. If some component is infinite, then the index is equal to one. -/
theorem theorem2 {G X : Type*} [Group G] [MulAction G X] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x)
    (h : UniformlyAmenable G X) {Γ : SimpleGraph X}
    (borel : MeasurableSet {p : X × X | Γ.Adj p.1 p.2}) {S : Finset G}
    (edge : ∀ x y, Γ.Adj x y → ∃ s ∈ S, s • x = y ∨ s • y = x) :
    HyperfiniteGraph Γ ∧ Toastable Γ ∧ asi Γ ≤ 1 ∧ (¬ ComponentFinite Γ → asi Γ = 1) := by
  obtain ⟨K,t,cap⟩ := theorem1 hm h
  obtain ⟨P,eq,bor,fin,up,all⟩ := t.hyperfinite cap
  have le := separation hm t cap borel edge
  exact ⟨hyperfinite_graph eq bor fin up all borel edge,toastable hm t cap borel edge,le,
    fun inf => le_antisymm le (one_le_asi inf)⟩

end AmenableToasts
