import FiniteDeadlines.Upper

/-! §3.2. Finite regions for the two-color separation argument.
Each extension covers an open patch with a prescribed margin. Old regions
that reach the new patch take its center, a simultaneous choice on every old cell. -/
open Set Filter Topology MulAction
open scoped Classical
noncomputable section
namespace FiniteDeadlines

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

theorem little_patch [T2Space X] [ContinuousConstSMul G X] (B : Balls G)
    (free : Free G X) (m : ℕ) {U : Set X} (o : IsOpen U) (ne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, B.close m x y → x = y := by
  obtain ⟨z,hz⟩ := ne
  have ev : ∀ᶠ p : X × X in 𝓝 (z,z), ∀ g ∈ (B.K m : Set G), g ≠ 1 → g • p.1 ≠ p.2 := by
    refine (eventually_all_finite (B.K m).finite_toSet).mpr fun g _ => ?_
    by_cases e : g = 1
    · exact Eventually.of_forall (fun _ k => (k e).elim)
    have no : g • z ≠ z := fun h => e (free z (h.trans (one_smul G z).symm))
    have e0 : ∀ᶠ p : X × X in 𝓝 (z,z), g • p.1 ≠ p.2 := (isClosed_eq ((continuous_const_smul g).comp continuous_fst)
      continuous_snd).isOpen_compl.mem_nhds no
    exact e0.mono fun _ h _ => h
  obtain ⟨V,hV,W,hW,sub⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨A,hA,op,ha⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hz) (inter_mem hV hW))
  refine ⟨A,fun _ h => (hA h).1,op,⟨z,ha⟩,?_⟩
  rintro x hx y hy ⟨g,hg,e⟩
  by_cases eq : g = 1
  · rwa [eq,one_smul] at e
  exact (sub (a := (x,y)) ⟨(hA hx).2.1,(hA hy).2.2⟩ g hg eq e).elim

variable [MeasurableSpace X]

structure Region (B : Balls G) (r : ℕ) (X : Type*) [MulAction G X] [MeasurableSpace X] where
  U : Set X
  borel : MeasurableSet U
  m : ℕ
  f : X → X
  mf : Measurable f
  near : ∀ x, B.close m x (f x)
  same : ∀ ⦃x y⦄, x ∈ U → y ∈ U → B.close r x y → f x = f y

namespace Region
variable {B : Balls G} {r : ℕ}

def empty (B : Balls G) (r : ℕ) (X : Type*) [MulAction G X] [MeasurableSpace X] :
    Region B r X :=
  ⟨∅,MeasurableSet.empty,0,id,measurable_id,B.stay _,fun _ _ e => False.elim e⟩

def buffered (D E : Region B r X) (x : X) :=
  ∀ g ∈ B.K (D.m+r), g • D.f x ∈ E.U

def Enlarges (D E : Region B r X) (A : Set X) :=
  D.U ⊆ E.U ∧ A ⊆ E.U ∧ ∀ x ∈ A, D.buffered E x

variable [Countable G] [T2Space X] [BorelSpace X] [ContinuousConstSMul G X]

theorem enlarge (free : Free G X) (D : Region B r X) {U : Set X}
    (op : IsOpen U) (ne : U.Nonempty) :
    ∃ (E : Region B r X) (A : Set X), A ⊆ U ∧ IsOpen A ∧ A.Nonempty ∧ D.Enlarges E A := by
  let L := D.m + (D.m+r)
  let N := D.m + r + L
  let C := D.m + N
  obtain ⟨A,sub,o,na,sep⟩ := little_patch B free (C+r+C) op ne
  let hit (s : ℕ) (x : X) := ∃ g ∈ B.K s, g • x ∈ A
  have mh (s) : Measurable (hit s) := Measurable.exists fun g : G =>
    measurable_const.and (o.measurableSet.mem.comp (continuous_const_smul g).measurable)
  obtain ⟨p,mp,hp⟩ := local_projection (B.K N) o.measurableSet na
  let f (x : X) := if hit N (D.f x) then (p (D.f x)).val else D.f x
  have mf : Measurable f := Measurable.ite ((mh _).comp D.mf).setOf
    (mp.comp D.mf).subtypeVal D.mf
  have near (x) : B.close C x (f x) := by
    unfold f
    split
    · exact Balls.tri (D.near _) (hp _ ‹_›)
    exact Balls.widen (Nat.le_add_right _ _) (D.near _)
  have fresh {x y : X} (hx : hit L x) (e : B.close r y x) : f y ∈ A := by
    obtain ⟨g,hg,m⟩ := hx
    obtain ⟨a,ha,eq⟩ := Balls.tri (Balls.tri (Balls.rev (D.near y)) e)
      (show B.close L x (g • x) from ⟨g,hg,rfl⟩)
    have h : hit N (D.f y) := ⟨a,ha,by rw [eq]; exact m⟩
    rw [show f y = _ from ite_eq_left h]
    exact (p _).prop
  let W := D.U ∪ {x | hit L x}
  have same {x y} (hx : x ∈ W) (hy : y ∈ W) (h : B.close r x y) : f x = f y := by
    have gap := Balls.tri (Balls.tri (Balls.rev (near x)) h) (near y)
    rcases hx with old|new
    · rcases hy with hy|hy
      · unfold f
        rw [D.same old hy h]
      exact sep _ (fresh hy h) _ (fresh hy (B.stay _ _)) gap
    exact sep _ (fresh new (B.stay _ _)) _ (fresh new (Balls.rev h)) gap
  refine ⟨⟨W,D.borel.union (mh L).setOf,C,f,mf,near,@same⟩,A,sub,o,na,
    subset_union_left,fun x hx => .inr ⟨1,B.one _,by rwa [one_smul]⟩,?_⟩
  intro x hx g hg
  obtain ⟨k,hk,eq⟩ := Balls.rev (Balls.tri (D.near x)
    (show B.close (D.m+r) (D.f x) (g • D.f x) from ⟨g,hg,rfl⟩))
  exact Or.inr ⟨k,hk,by rw [eq]; exact hx⟩

end Region
end FiniteDeadlines
