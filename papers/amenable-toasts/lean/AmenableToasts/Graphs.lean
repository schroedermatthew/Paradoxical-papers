import AmenableToasts.Toast
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ENat.Lattice

/-! # Toasts and separation index of graphs

The definitions for graphs are those of Weilacher's thesis (*Definable combinatorics in descriptive
set theory, computability theory, and beyond*, Carnegie Mellon University, 2024). A toast for the
action gives a toast for the Schreier graph of every finite set of group elements. It also gives two
Borel colors at every scale, so the asymptotic separation index is at most one. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves)

/-! ### Definitions -/

section Definitions
variable {X : Type*} (Γ : SimpleGraph X)

/-- The distance between `x` and `y` in the graph is at most `r`. -/
def Near (r : ℕ) (x y : X) : Prop := ∃ p : Γ.Walk x y, p.length ≤ r

/-- **An `r`-toast for a graph**, Definition 2.1.2 of the thesis. The pieces are nonempty finite
sets, each of them in one component, and they cover all vertices. Two different pieces have distance
more than `r`, or one of them contains all vertices at distance at most `r` from the other. -/
structure IsToast (r : ℕ) (C : Set (Finset X)) : Prop where
  nonempty : ∀ A ∈ C, A.Nonempty
  joined : ∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, Γ.Reachable x y
  cover : ∀ x, ∃ A ∈ C, x ∈ A
  apart : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (∀ x ∈ A, ∀ y ∈ B, ¬ Near Γ r x y) ∨
    (∀ x ∈ A, ∀ y, Near Γ r x y → y ∈ B) ∨ (∀ x ∈ B, ∀ y, Near Γ r x y → y ∈ A)

/-- All connected components are finite. -/
def ComponentFinite : Prop := ∀ c : Γ.ConnectedComponent, c.supp.Finite

/-- The `k`-th power of a graph. It joins different vertices at distance at most `k`. -/
def power (k : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ Near Γ k x y
  symm := ⟨fun _ _ ⟨a,p,h⟩ => ⟨a.symm,p.reverse,by rwa [SimpleGraph.Walk.length_reverse]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [MeasurableSpace X]

/-- A collection of finite sets is Borel if for every `n` the `n`-tuples whose entries form a member
of the collection are a Borel set. -/
def BorelCollection (C : Set (Finset X)) : Prop :=
  ∀ n, MeasurableSet {f : Fin n → X | Finset.univ.image f ∈ C}

/-- **A toastable graph** has a Borel `r`-toast for every `r ≥ 1`. -/
def Toastable : Prop := ∀ r ≥ 1, ∃ C, BorelCollection C ∧ IsToast Γ r C

/-- **A hyperfinite graph**, Definition 2.1.1 of the thesis. It is the union of an increasing
sequence of Borel graphs with finite components. -/
def HyperfiniteGraph : Prop :=
  ∃ H : ℕ → SimpleGraph X, (∀ n, MeasurableSet {p : X × X | (H n).Adj p.1 p.2}) ∧
    (∀ n, ComponentFinite (H n)) ∧ (∀ n, H n ≤ H (n+1)) ∧
    ∀ x y, Γ.Adj x y ↔ ∃ n, (H n).Adj x y

/-- For every `k` the vertices are covered by `s+1` Borel sets on which the `k`-th power of the
graph has finite components. -/
def SeparationLE (s : ℕ) : Prop :=
  ∀ k, ∃ U : Fin (s+1) → Set X, (∀ i, MeasurableSet (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∀ i, ComponentFinite ((power Γ k).induce (U i))

/-- **The asymptotic separation index** of a graph on a Borel space. -/
def asi : ℕ∞ := sInf {s | ∃ n : ℕ, (n : ℕ∞) = s ∧ SeparationLE Γ n}

variable {Γ} in
theorem asi_le {s : ℕ} (h : SeparationLE Γ s) : asi Γ ≤ s := sInf_le ⟨s,rfl,h⟩

end Definitions

variable {G X : Type*} [Group G] [MulAction G X]

variable (X) in
/-- The Schreier graph of an action for the set `S`. It joins `x` and `y` if they are different and
an element of `S` takes one of them to the other. -/
def schreier (S : Set G) : SimpleGraph X := SimpleGraph.fromRel fun x y => ∃ s ∈ S, s • x = y

/-! ### Words and distances -/

/-- All products of at most `r` elements of `S` and their inverses. -/
def words (S : Finset G) (r : ℕ) : Finset G := (insert 1 (S ∪ S⁻¹))^r

theorem symm_words (S : Finset G) (r : ℕ) : SymmMoves (words S r) := by
  have one : (1 : G) ∈ insert 1 (S ∪ S⁻¹) := Finset.mem_insert_self _ _
  have inv : (insert 1 (S ∪ S⁻¹))⁻¹ = insert 1 (S ∪ S⁻¹) := by
    ext g
    simp only [Finset.mem_inv',Finset.mem_insert,Finset.mem_union,inv_eq_one,inv_inv]
    exact or_congr Iff.rfl or_comm
  refine ⟨Finset.one_mem_pow one,fun g hg => ?_⟩
  have := Finset.inv_mem_inv hg
  rwa [words,← inv_pow,inv] at this

/-- Every edge of the graph has the form `{x, s • x}` with `s ∈ S`. -/
def EdgesIn (Γ : SimpleGraph X) (S : Finset G) : Prop :=
  ∀ x y, Γ.Adj x y → ∃ s ∈ S, s • x = y ∨ s • y = x

theorem EdgesIn.adj {Γ : SimpleGraph X} {S : Finset G} (e : EdgesIn Γ S) {x y : X} (h : Γ.Adj x y) :
    Adj (S ∪ S⁻¹) x y := by
  obtain ⟨s,hs,rfl|rfl⟩ := e x y h
  · exact ⟨s,Finset.mem_union_left _ hs,rfl⟩
  · exact ⟨s⁻¹,Finset.mem_union_right _ (Finset.inv_mem_inv hs),inv_smul_smul _ _⟩

omit [Group G] [MulAction G X] in
theorem near_symm {Γ : SimpleGraph X} {r : ℕ} {x y : X} (h : Near Γ r x y) : Near Γ r y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by rwa [SimpleGraph.Walk.length_reverse]⟩

omit [Group G] [MulAction G X] in
theorem near_succ {Γ : SimpleGraph X} {r : ℕ} {x y : X} :
    Near Γ (r+1) x y ↔ Relation.Comp (fun x y => x = y ∨ Γ.Adj x y) (Near Γ r) x y := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => exact ⟨x,Or.inl rfl,.nil,Nat.zero_le _⟩
    | @cons _ v _ h p => exact ⟨v,Or.inr h,p,by rw [SimpleGraph.Walk.length_cons] at hp; omega⟩
  · rintro ⟨z,rfl|h,p,hp⟩
    · exact ⟨p,by omega⟩
    · exact ⟨.cons h p,by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- Points at distance at most `r` differ by an element of `words S r`, and the relation is Borel.
-/
theorem near_bounded [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable fun x : X => g • x) {Γ : SimpleGraph X} {S : Finset G}
    (bor : MeasurableSet {p : X × X | Γ.Adj p.1 p.2}) (edge : EdgesIn Γ S) (r : ℕ) :
    Bounded (words S r) (Near Γ r) := by
  induction r with
  | zero =>
    have e : Near Γ 0 = Eq := by
      ext x y
      constructor
      · rintro ⟨p,hp⟩
        exact SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)
      · rintro rfl
        exact ⟨.nil,le_rfl⟩
    rw [e,words,pow_zero]
    exact Bounded.eq
  | succ r ih =>
    have e : Near Γ (r+1) = Relation.Comp (fun x y => x = y ∨ Γ.Adj x y) (Near Γ r) := by
      ext x y
      exact near_succ
    rw [e,words,pow_succ]
    refine Bounded.comp hm (Bounded.or (Bounded.eq.mono ?_) ⟨bor,fun x y h => ?_⟩) ih
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · exact adj_mono (Finset.subset_insert _ _) (edge.adj h)

omit [Group G] [MulAction G X] in
theorem reachable_iff {Γ : SimpleGraph X} {x y : X} : Γ.Reachable x y ↔ ∃ r, Near Γ r x y := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.length,p,le_rfl⟩
  · rintro ⟨r,p,-⟩
    exact ⟨p⟩

/-! ### From the action to the graph -/

section Transfer
variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
  (hm : ∀ g : G, Measurable fun x : X => g • x) {K : ℕ → X → X → Prop} (t : Toast G K)
  (all : ∀ x : X, Captures G K x)
include hm t all

/-- **Section 5.2. A Borel graph whose edges come from a finite set of group elements is
toastable.** The pieces are the cells of late stages, intersected with the components of the graph.
-/
theorem toastable {Γ : SimpleGraph X} (bor : MeasurableSet {p : X × X | Γ.Adj p.1 p.2})
    {S : Finset G} (edge : EdgesIn Γ S) : Toastable Γ := by
  intro r _
  have near (r : ℕ) := near_bounded hm bor edge r
  obtain ⟨N₁,h₁⟩ := t.apart (words S r)
  obtain ⟨N₂,h₂⟩ := t.nest (words S r)
  let N := max N₁ N₂
  let L (n : ℕ) (x y : X) := K (n+N) x y ∧ Γ.Reachable x y
  have symm {n : ℕ} {x y : X} (h : L n x y) : L n y x := ⟨t.symm _ _ _ h.1,h.2.symm⟩
  have trans {n : ℕ} {x y z : X} (h : L n x y) (k : L n y z) : L n x z :=
    ⟨t.trans _ _ _ _ h.1 k.1,h.2.trans k.2⟩
  have fin (n : ℕ) (x : X) : {y | L n x y}.Finite := by
    obtain ⟨D,hD⟩ := t.bounded (n+N)
    exact (Bounded.finite ⟨t.borel _,hD⟩ x).subset fun y h => h.1
  have borel (n : ℕ) : MeasurableSet {p : X × X | L n p.1 p.2} := by
    have e : {p : X × X | L n p.1 p.2} =
        {p | K (n+N) p.1 p.2} ∩ ⋃ r, {p | Near Γ r p.1 p.2} := by
      ext p
      simp only [L,reachable_iff,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion]
    rw [e]
    exact (t.borel _).inter (MeasurableSet.iUnion fun r => (near r).borel)
  let C : Set (Finset X) := {A | ∃ n x, L n x x ∧ ∀ y, y ∈ A ↔ L n x y}
  refine ⟨C,fun m => ?_,?_,?_,fun x => ?_,?_⟩
  · -- the entries of `f` form the cell of one of them
    have e : {f : Fin m → X | Finset.univ.image f ∈ C} = ⋃ (n : ℕ) (i : Fin m),
        {f | L n (f i) (f i)} ∩ ((⋂ j, {f | L n (f i) (f j)}) ∩
          ⋂ g : G, {f | L n (f i) (g • f i)}ᶜ ∪ ⋃ j, {f | f j = g • f i}) := by
      ext f
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_iInter,
        Set.mem_union,Set.mem_compl_iff]
      constructor
      · rintro ⟨n,x,hx,h⟩
        simp only [Finset.mem_image,Finset.mem_univ,true_and] at h
        obtain ⟨i,rfl⟩ := (h x).mpr hx
        refine ⟨n,i,hx,fun j => (h _).mp ⟨j,rfl⟩,fun g => ?_⟩
        by_cases k : L n (f i) (g • f i)
        · exact Or.inr ((h _).mpr k)
        · exact Or.inl k
      · rintro ⟨n,i,hi,inside,only⟩
        refine ⟨n,f i,hi,fun y => ?_⟩
        simp only [Finset.mem_image,Finset.mem_univ,true_and]
        refine ⟨?_,fun k => ?_⟩
        · rintro ⟨j,rfl⟩
          exact inside j
        · obtain ⟨D,hD⟩ := t.bounded (n+N)
          obtain ⟨g,-,rfl⟩ := hD _ _ k.1
          exact (only g).resolve_left fun h => h k
    rw [e]
    have rel (n : ℕ) {a b : (Fin m → X) → X} (ha : Measurable a) (hb : Measurable b) :
        MeasurableSet {f | L n (a f) (b f)} := (ha.prodMk hb) (borel n)
    have ev (i : Fin m) : Measurable fun f : Fin m → X => f i := measurable_pi_apply i
    have mv (g : G) (i : Fin m) : Measurable fun f : Fin m → X => g • f i := (hm g).comp (ev i)
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
      (rel n (ev i) (ev i)).inter ((MeasurableSet.iInter fun j => rel n (ev i) (ev j)).inter
        (MeasurableSet.iInter fun g => (rel n (ev i) (mv g i)).compl.union
          (MeasurableSet.iUnion fun j => measurableSet_eq_fun (ev j) (mv g i))))
  · rintro A ⟨n,x,hx,h⟩
    exact ⟨x,(h x).mpr hx⟩
  · rintro A ⟨n,x,-,h⟩ a ha b hb
    exact ((h a).mp ha).2.symm.trans ((h b).mp hb).2
  · obtain ⟨n,hn,h⟩ := all x 1 1 N
    rw [one_smul] at h
    have h' : L (n-N) x x := ⟨by rwa [Nat.sub_add_cancel hn],.refl x⟩
    exact ⟨(fin _ x).toFinset,⟨n-N,x,h',fun y => (fin _ x).mem_toFinset⟩,
      (fin _ x).mem_toFinset.mpr h'⟩
  · -- a cell of an earlier stage that has distance at most `r` from a cell of a later stage
    have early {m n : ℕ} (l : m < n) {x y : X} (hy : L n y y) :
        (∀ a, L m x a → ∀ b, L n y b → ¬ Near Γ r a b) ∨
        ∀ a, L m x a → ∀ c, Near Γ r a c → L n y c := by
      by_cases h : ∃ a, L m x a ∧ ∃ b, L n y b ∧ Near Γ r a b
      · obtain ⟨a,ha,b,hb,e⟩ := h
        refine Or.inr fun a' ha' c e' => ?_
        have q := trans (symm ha) ha'
        refine trans hb ⟨h₂ (m+N) (by omega) (n+N) (by omega) a a' b c q.1
          (trans (symm hb) hb).1 ((near r).near _ _ e) ((near r).near _ _ e'),?_⟩
        exact (e.choose.reachable.symm.trans q.2).trans e'.choose.reachable
      · exact Or.inl fun a ha b hb e => h ⟨a,ha,b,hb,e⟩
    rintro A ⟨m,x,hx,hA⟩ B ⟨n,y,hy,hB⟩ ne
    rcases lt_trichotomy m n with l|rfl|l
    · refine (early l hy).imp (fun h a ha b hb => h a ((hA a).mp ha) b ((hB b).mp hb))
        fun h => Or.inl fun a ha c e => (hB c).mpr (h a ((hA a).mp ha) c e)
    · refine Or.inl fun a ha b hb e => ne (Finset.ext fun z => ?_)
      have pa := (hA a).mp ha
      have pb := (hB b).mp hb
      have q : L m a b := ⟨h₁ (m+N) (by omega) a b (trans (symm pa) pa).1 (trans (symm pb) pb).1
        ((near r).near _ _ e),e.choose.reachable⟩
      have xy : L m x y := trans (trans pa q) (symm pb)
      exact (hA z).trans (Iff.trans ⟨fun h => trans (symm xy) h,fun h => trans xy h⟩ (hB z).symm)
    · refine (early l hx).imp
        (fun h a ha b hb e => h b ((hB b).mp hb) a ((hA a).mp ha) (near_symm e))
        fun h => Or.inr fun b hb c e => (hA c).mpr (h b ((hB b).mp hb) c e)

omit [Countable G] [StandardBorelSpace X] in
/-- **Two colors.** Let `W` be a finite symmetric set of group elements. There is a Borel set `U`
such that steps by elements of `W` inside `U` and inside its complement form only finite clusters.
-/
theorem two_colors {W : Finset G} (hW : SymmMoves W) :
    ∃ U : Set X, MeasurableSet U ∧
      ∀ x, {y | Relation.ReflTransGen (fun a b => (a ∈ U ↔ b ∈ U) ∧ Adj W a b) x y}.Finite := by
  obtain ⟨N₁,h₁⟩ := t.apart (W*W)
  obtain ⟨N₂,h₂⟩ := t.nest (W*W)
  let N := max N₁ N₂
  have sub : W ⊆ W*W := sub_mul_left hW.1
  have near (n : ℕ) : ∃ D : Finset G, ∀ x y, K n x y → Adj D x y := t.bounded n
  have fin (n : ℕ) (x : X) : {y | K n x y}.Finite := by
    obtain ⟨D,hD⟩ := near n
    exact Bounded.finite ⟨t.borel _,hD⟩ x
  -- the points of late cells from which a step leads out of the cell
  let Rim (n : ℕ) (x : X) := K n x x ∧ ∃ g ∈ W, ¬ K n x (g • x)
  let U : Set X := {x | ∃ n ≥ N, Rim n x}
  have hU : MeasurableSet U := by
    have e : U = ⋃ (n : ℕ) (_ : n ≥ N), {x | K n x x} ∩ ⋃ g ∈ W, {x | K n x (g • x)}ᶜ := by
      ext x
      simp only [U,Rim,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_compl_iff,
        exists_prop]
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      ((t.borel n).preimage (measurable_id.prodMk measurable_id)).inter
        (W.measurableSet_biUnion fun g _ =>
          ((t.borel n).preimage (measurable_id.prodMk (hm g))).compl)
  have dst {n : ℕ} {a b : X} (h : K n a b) : K n b b := t.trans _ _ _ _ (t.symm _ _ _ h) h
  -- if both ends of a step lie on rims, then the stages and the cells agree
  have rim {m n : ℕ} (hn : N ≤ n) (hk : N ≤ m) {y z : X} (hy : Rim n y) (hz : Rim m z)
      (e : Adj W y z) : m = n ∧ K n y z := by
    obtain ⟨dy,g,hg,oy⟩ := hy
    obtain ⟨dz,h,hh,oz⟩ := hz
    have e' := adj_symm hW e
    rcases lt_trichotomy m n with l|rfl|l
    · exact (oy (h₂ m (by omega) n l z z y _ dz dy (adj_mono sub e')
        (adj_trans e' ⟨g,hg,rfl⟩))).elim
    · exact ⟨rfl,h₁ m (by omega) y z dy dz (adj_mono sub e)⟩
    · exact (oz (h₂ n (by omega) m l y y z _ dy dz (adj_mono sub e)
        (adj_trans e ⟨h,hh,rfl⟩))).elim
  refine ⟨U,hU,fun x => ?_⟩
  by_cases h : x ∈ U
  · obtain ⟨n,hn,hx⟩ := h
    refine (fin n x).subset fun y p => ?_
    suffices K n x y ∧ Rim n y from this.1
    induction p with
    | refl => exact ⟨hx.1,hx⟩
    | @tail y z _ s ih =>
      obtain ⟨m,hm',hz⟩ := s.1.mp ⟨n,hn,ih.2⟩
      obtain ⟨rfl,k⟩ := rim hn hm' ih.2 hz s.2
      exact ⟨t.trans _ _ _ _ ih.1 k,hz⟩
  · obtain ⟨n,hn,hx⟩ := all x 1 1 N
    rw [one_smul] at hx
    refine (fin n x).subset fun y p => ?_
    suffices K n x y ∧ y ∉ U from this.1
    induction p with
    | refl => exact ⟨hx,h⟩
    | @tail y z _ s ih =>
      refine ⟨?_,fun k => ih.2 (s.1.mpr k)⟩
      obtain ⟨g,hg,rfl⟩ := s.2
      by_contra no
      exact ih.2 ⟨n,hn,dst ih.1,g,hg,fun k => no (t.trans _ _ _ _ ih.1 k)⟩

/-- **Section 5.3. The separation index of these graphs is at most one.** -/
theorem separation {Γ : SimpleGraph X} (bor : MeasurableSet {p : X × X | Γ.Adj p.1 p.2})
    {S : Finset G} (edge : EdgesIn Γ S) : asi Γ ≤ 1 := by
  refine asi_le (s := 1) fun k => ?_
  have near := (near_bounded hm bor edge k).near
  obtain ⟨U,hU,fin⟩ := two_colors hm t all (symm_words S k)
  refine ⟨![U,Uᶜ],fun i => ?_,fun x => ?_,?_⟩
  · fin_cases i
    · exact hU
    · exact hU.compl
  · by_cases hx : x ∈ U
    · exact ⟨0,hx⟩
    · exact ⟨1,hx⟩
  -- an edge inside one color is a step
  have comp (W : Set X) (same : ∀ a ∈ W, ∀ b ∈ W, (a ∈ U ↔ b ∈ U)) :
      ComponentFinite ((power Γ k).induce W) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      refine ((fin x.val).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
      intro y hy
      have con := (SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hy)).symm
      rw [SimpleGraph.reachable_iff_reflTransGen] at con
      refine Relation.ReflTransGen.lift Subtype.val ?_ _ _ con
      rintro a b ⟨-,p⟩
      exact ⟨same a a.property b b.property,near _ _ p⟩
  intro i
  fin_cases i
  · exact comp U fun a ha b hb => ⟨fun _ => hb,fun _ => ha⟩
  · exact comp Uᶜ fun a ha b hb => ⟨fun h => (ha h).elim,fun h => (hb h).elim⟩

end Transfer
end AmenableToasts
