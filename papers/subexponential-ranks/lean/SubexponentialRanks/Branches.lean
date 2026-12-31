import SubexponentialRanks.Predict

/-! # §§1.2 and 3.1. The live domain and recursion on extendible prefixes -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Branch
variable {X : Type} {R : X → X → Prop}
def Live (R : X → X → Prop) (A : Set X) (w : X → ℕ) (i : ℕ) : Set X :=
  {x | ∃ z, z 0 = x ∧ Ray R z ∧ ∀ j, z j ∈ A ∧ w (z j) ≤ i}

variable {A : Set X} {w : X → ℕ} {i : ℕ}

theorem start {x : X} (e : x ∈ Live R A w i) : x ∈ A ∧ w x ≤ i := by
  obtain ⟨z,rfl,_,b⟩ := e
  exact b 0

theorem next {x : X} (e : x ∈ Live R A w i) : ∃ y ∈ Live R A w i, R x y := by
  obtain ⟨z,rfl,a,b⟩ := e
  exact ⟨z 1,⟨fun n => z (n+1),rfl,fun n => a (n+1),fun n => b (n+1)⟩,a 0⟩

def N (x : ↥(Live R A w i)) (n : ℕ) := (prefixes R A w i n x.val).ncard

theorem zero (x : ↥(Live R A w i)) : N x 0 = 1 := by
  have eq : prefixes R A w i 0 x.val = {fun _ => x.val} := by
    ext v
    constructor
    · rintro ⟨z,e,_,_,k⟩
      exact funext fun j => (k j).trans (by rw [show j.val = 0 by omega,e])
    intro h
    obtain ⟨z,e,r,b⟩ := x.prop
    exact ⟨z,e,r,b,fun j => by rw [show j.val = 0 by omega,e]; exact congrFun (show v = _ from h) j⟩
  rw [N,eq,ncard_singleton]

variable [MeasurableSpace X]
theorem measurable_live [StandardBorelSpace X] (G : LocallyFinite R)
    (a : MeasurableSet A) (m : Measurable w) (i : ℕ) : MeasurableSet (Live R A w i) := by
  let p (z) := z ∈ A ∧ w z ≤ i
  have eq : Live R A w i = {x | ∀ n, Long R p n x} := by
    ext x
    refine ⟨?_,fun h => ray_of_long G h⟩
    rintro ⟨z,e,r,b⟩ n
    exact ⟨z,e,fun j _ => b j,fun j _ => r j⟩
  rw [eq]
  exact (Measurable.forall (long_borel G (A := p)
    (a.mem.and (measurableSet_le m measurable_const).mem))).setOf

theorem internal (G : LocallyFinite R) (A : Set X) (w : X → ℕ) (i : ℕ) :
    LocallyFinite (fun x y : ↥(Live R A w i) => R x.val y.val) :=
  ⟨G.test.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd)),
    fun x => (G.finite x.val).preimage Subtype.val_injective.injOn⟩

def successors (G : LocallyFinite R) (x : ↥(Live R A w i)) :=
  ((internal G A w i).finite x).toFinset

theorem mem (G : LocallyFinite R) (x y : ↥(Live R A w i)) :
    y ∈ successors G x ↔ R x.val y.val := Set.Finite.mem_toFinset _

theorem more (G : LocallyFinite R) (x : ↥(Live R A w i)) (n : ℕ) :
    N x (n+1) = ∑ y ∈ successors G x, N y n := by
  let T (y : ↥(Live R A w i)) := prefixes R A w i n y.val
  let F (y : ↥(Live R A w i)) := (prefixes_finite G A w i n y.val).toFinset
  have test (y v) : v ∈ F y ↔ v ∈ T y := Set.Finite.mem_toFinset _
  let U := (successors G x).biUnion F
  let f (v : Fin (n+1) → X) : Fin (n+2) → X := Fin.cons x.val v
  have inj : Function.Injective f := by
    intro v u e
    funext j
    simpa only [f,Fin.cons_succ] using congrFun e j.succ
  have eq : prefixes R A w i (n+1) x.val = f '' (U : Set _) := by
    ext v
    constructor
    · rintro ⟨z,e,r,b,k⟩
      let y : ↥(Live R A w i) := ⟨z 1,fun j => z (j+1),rfl,fun j => r (j+1),fun j => b (j+1)⟩
      refine ⟨fun j => v j.succ,Finset.mem_biUnion.mpr
        ⟨y,(mem _ _ _).mpr (by rw [← e]; exact r 0),
        (test _ _).mpr ⟨fun j => z (j+1),rfl,fun j => r (j+1),fun j => b (j+1),
        fun j => k j.succ⟩⟩,?_⟩
      funext j
      refine Fin.cases ?_ (fun t => ?_) j
      · simpa only [f,Fin.cons_zero] using ((k 0).trans e).symm
      · simp [f]
    rintro ⟨u,hu,rfl⟩
    obtain ⟨y,hy,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨z,e,r,b,k⟩ := (test _ _).mp h
    let a : ℕ → X := fun m => Nat.casesOn m x.val z
    refine ⟨a,rfl,?_,?_,?_⟩
    · rintro (_|j)
      · change R x.val (z 0)
        rw [e]
        exact (mem _ _ _).mp hy
      · exact r j
    · rintro (_|j)
      · exact start x.prop
      · exact b j
    intro j
    refine Fin.cases ?_ (fun t => ?_) j
    · exact Fin.cons_zero ..
    unfold f
    rw [Fin.cons_succ]
    exact k t
  have dis : (↑(successors G x) : Set _).PairwiseDisjoint F := by
    intro y _ z _ ne
    apply Finset.disjoint_left.mpr
    intro v hy hz
    obtain ⟨a,s,_,_,k⟩ := (test _ _).mp hy
    obtain ⟨b,t,_,_,l⟩ := (test _ _).mp hz
    exact ne (Subtype.ext (((k 0).trans s).symm.trans ((l 0).trans t)))
  rw [N,eq,ncard_image_of_injective _ inj,ncard_coe_finset,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl fun y _ => (Set.ncard_eq_toFinset_card _ (prefixes_finite G A w i n y.val)).symm

theorem counts (G : LocallyFinite R) (h : ∀ x ∈ A, Pass R A w x) (e : 0 < i) :
    PrefixCounts (successors (A := A) (w := w) (i := i) G) N :=
  ⟨zero,more G,fun x => h _ (start x.prop).1 i e⟩

end Branch
end SubexponentialRanks
