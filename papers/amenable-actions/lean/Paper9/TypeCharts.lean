import Paper9.TypeSlices

/-! §2.1. On a common finite set of sheets, a family of instructions for
the product action gives charts on the original space, and conversely.
For the reverse direction read the finite list of tests for a point and
choose one passing chart, refining the cover into a partition. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

variable {I : Type} [Finite I] {P : Set (X × I) → Prop}
    {U V : Set (X × I)} {u : ∀ i, C {x | (x,i) ∈ U}} {v : ∀ i, C {x | (x,i) ∈ V}}
    {m n : ℕ}


/-- Finite admissible observations are closed under postcomposition. -/
theorem observe {Y L M : Type} [MulAction G Y] {D : Set Y → Prop}
    (law : Law G D) {d : Y → L} (a : Read D d) (f : L → M) :
    Read D (fun y => f (d y)) := by
  refine ⟨(a.1.image f).subset ?_,fun w => ?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨d y,mem_range_self _,rfl⟩
  let T := a.1.toFinset.filter (fun l => f l = w)
  have e : {y | f (d y) = w} = ⋃ l ∈ T, {y | d y = l} := by
    ext y
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨d y,Finset.mem_filter.mpr
        ⟨a.1.mem_toFinset.mpr (mem_range_self y),h⟩,rfl⟩
    intro h
    obtain ⟨l,b,c⟩ := mem_iUnion₂.mp h
    exact (congrArg f (show d y = l from c)).trans (Finset.mem_filter.mp b).2
  rw [e]
  exact law.someOf _ _ a.2

def put (u : ∀ i, C {x | (x,i) ∈ U}) (t : Fin m) (x : X × I) (h : x ∈ U) :
    ((stack U u).rows m).Pt := ⟨(x.1,x.2,t),h⟩

def Realizes (f : ((stack U u).rows m).Pt → ((stack V v).rows n).Pt)
    (p : Chart (G × Equiv.Perm I) P U V (Fin m) (Fin n)) : Prop :=
  ∀ t x hx, let y := (p.step t x).1 • x
            (f (put u t x hx)).val = (y.1,y.2,(p.step t x).2)

theorem from_chart (law : Law G C) (s : Slices C P)
    (p : Chart (G × Equiv.Perm I) P U V (Fin m) (Fin n))
    (u : ∀ i, C {x | (x,i) ∈ U}) (v : ∀ i, C {x | (x,i) ∈ V}) :
    ∃ f : ((stack U u).rows m).Pt → ((stack V v).rows n).Pt,
      Function.Injective f ∧ Nonempty (Cover G f) ∧ Realizes f p := by
  let f (a : ((stack U u).rows m).Pt) : ((stack V v).rows n).Pt :=
    let x : X × I := (a.val.1,a.val.2.1)
    let t := a.val.2.2
    put v (p.step t x).2 ((p.step t x).1 • x) (p.into t x a.property)
  refine ⟨f,?_,?_,fun _ _ _ => rfl⟩
  · rintro ⟨⟨x,i,t⟩,hx⟩ ⟨⟨y,j,r⟩,hy⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain ⟨c,d⟩ := Prod.mk.inj b
    obtain ⟨tr,xy⟩ := p.inj t r (x,i) (y,j) hx hy d (Prod.ext a c)
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj xy
    exact Subtype.ext (Prod.ext e₁ (Prod.ext e₂ tr))
  let T := ⋃ t, range (p.step t)
  have : Finite T := (finite_iUnion fun t => (p.read t).1).to_subtype
  let K := I × Fin m × T
  let W (k : K) := {x | (x,k.1) ∈ U ∧ p.step k.2.1 (x,k.1) = k.2.2.val}
  refine ⟨⟨K,fun k => (k.1,k.2.1),fun k => (k.2.2.val.1.2 k.1,k.2.2.val.2),
    fun k => k.2.2.val.1.1,W,?_,?_,?_⟩⟩
  · exact fun k => law.inter (u k.1) ((s _).mp ((p.read k.2.1).2 k.2.2.val) k.1)
  · rintro ⟨⟨x,i,t⟩,hx⟩
    exact ⟨(i,t,⟨p.step t (x,i),mem_iUnion.mpr ⟨t,mem_range_self _⟩⟩),rfl,hx,rfl⟩
  rintro ⟨i,t,g⟩ x ⟨hx,e⟩
  refine ⟨put u t (x,i) hx,rfl,?_⟩
  change ((p.step t (x,i)).1.1 • x,(p.step t (x,i)).1.2 i,(p.step t (x,i)).2) =
    (g.val.1.1 • x,g.val.1.2 i,g.val.2)
  rw [e]

theorem to_chart (ps : Law (G × Equiv.Perm I) P) (s : Slices C P)
    (pos : 0 < n) {f : ((stack U u).rows m).Pt → ((stack V v).rows n).Pt}
    (inj : Function.Injective f) (r : Cover G f) :
    ∃ p : Chart (G × Equiv.Perm I) P U V (Fin m) (Fin n), Realizes f p := by
  let W (t : Fin m) (k : r.K) : Set (X × I) :=
    {x | (x.2,t) = r.i k ∧ x.1 ∈ r.U k}
  have a (t k) : P (W t k) := by
    apply (s _).mpr
    intro i
    by_cases h : (i,t) = r.i k
    · rw [show {x | (x,i) ∈ W t k} = r.U k from Set.ext fun x =>
        ⟨fun hx => hx.2,fun hx => ⟨h,hx⟩⟩]
      exact r.adm k
    simpa [W,h] using (s _).mp (ps.compl ps.all) i
  let d (t : Fin m) (x : X × I) (k : r.K) := x ∈ W t k
  let choose (w : r.K → Prop) : (G × Equiv.Perm I) × Fin n :=
    if h : ∃ k, w k then
      ((r.g h.choose,Equiv.swap (r.i h.choose).1 (r.j h.choose).1),(r.j h.choose).2)
    else (1,⟨0,pos⟩)
  let step (t x) := choose (d t x)
  have mov (t) (x : X × I) (hx : x ∈ U) :
      let y := (step t x).1 • x
      (f (put u t x hx)).val = (y.1,y.2,(step t x).2) := by
    obtain ⟨k,i,h⟩ := r.covers (put u t x hx)
    have e : ∃ k, d t x k := ⟨k,i,h⟩
    obtain ⟨i',h'⟩ := show (x.2,t) = r.i e.choose ∧ x.1 ∈ r.U e.choose from e.choose_spec
    rw [r.on_piece (put u t x hx) e.choose i' h']
    have j := congrArg Prod.fst i'
    simp only [step,choose,dite_eq_left e]
    change (r.g e.choose • x.1,r.j e.choose) =
      (r.g e.choose • x.1,Equiv.swap (r.i e.choose).1 (r.j e.choose).1 x.2,(r.j e.choose).2)
    rw [show x.2 = _ from j]
    exact Prod.ext rfl (Prod.ext (Equiv.swap_apply_left (_ : I) (_ : I)).symm rfl)
  refine ⟨⟨step,fun t => observe ps (ps.rows (d := fun k x => x ∈ W t k)
    (fun k => ps.flag (a t k))) choose,?_,?_⟩,mov⟩
  · intro t x hx
    have mem := (f (put u t x hx)).property
    rw [mov t x hx] at mem
    exact mem
  intro t l x y hx hy row eq
  have e : f (put u t x hx) = f (put u l y hy) := by
    apply Subtype.ext
    rw [mov t x hx,mov l y hy,row,eq]
  obtain ⟨a,b⟩ := Prod.mk.inj (congrArg Subtype.val (inj e))
  obtain ⟨c,d⟩ := Prod.mk.inj b
  exact ⟨d,Prod.ext a c⟩

end Paper9.Cut.Types
