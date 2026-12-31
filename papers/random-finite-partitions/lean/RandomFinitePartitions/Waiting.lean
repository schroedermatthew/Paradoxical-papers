import RandomFinitePartitions.Strict
import OccasionalBounds.Maxima

/-! # §4.1. Random bounds, finite maxima and the least waiting function -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def RandomBound (E : Setoid X) (f : X → ℕ → ℕ) :=
  ∃ (a : Source) (g : a.Ω × X → ℕ → ℕ), Measurable g ∧
    (∀ x, ∀ᵐ ω ∂a.μ, ∀ᶠ n in atTop, f x n ≤ g (ω,x) n) ∧
    ∀ x y, E.r x y → ∀ᵐ ω ∂a.μ, g (ω,x) =ᶠ[atTop] g (ω,y)

def AllBounds (E : Setoid X) :=
  ∀ f : X → ℕ → ℕ, Measurable f → RandomBound E f

theorem all_of_joined (D : Listing E) (h : JoinedStages E) : AllBounds E := by
  obtain ⟨a,J,inc,v⟩ := h
  have ev := (increasing_iff a.μ J inc).mp v
  intro f mf
  let g (s : a.Ω × X) (n : ℕ) :=
    (Maxima.values ((J n).part s.1) (fun y => f y n) s.2).sup id
  refine ⟨a,g,?_,?_,?_⟩
  · apply Measurable.of_eval
    intro n
    have m : Measurable (fun s : a.Ω × X =>
        Maxima.values ((J n).part s.1) (fun y => f y n) s.2) := by
      apply measurable_finset_iff.mpr
      intro k
      have eq : (fun s : a.Ω × X => k ∈ Maxima.values ((J n).part s.1)
          (fun y => f y n) s.2) =
          fun s => ∃ y, E.r s.2 y ∧ ((J n).part s.1).r s.2 y ∧ f y n = k := by
        funext s
        rw [Maxima.mem_values]
        exact propext ⟨fun ⟨y,r,b⟩ => ⟨y,(J n).sub _ _ _ r,r,b⟩,
          fun ⟨y,_,r,b⟩ => ⟨y,r,b⟩⟩
      rw [eq]
      exact D.some measurable_snd fun y my =>
        ((J n).test.comp (measurable_fst.prodMk (measurable_snd.prodMk my))).and
        (((mf.comp my).eval (a := n)).eq measurable_const)
    exact (show Measurable (fun S : Finset ℕ => S.sup id) from measurable_of_countable _).comp m
  · intro x
    exact Eventually.of_forall fun ω => Eventually.of_forall fun n =>
      Finset.le_sup (f := id) ((Maxima.mem_values _ _ _ _).mpr
        ⟨x,((J n).part ω).refl x,rfl⟩)
  · intro x y e
    filter_upwards [ev x y e] with ω he
    filter_upwards [he] with n hn
    unfold g
    rw [Maxima.values_eq _ _ hn]

/-- Skip repetitions in a Borel listing. This identity holds for any
row supported in the class, even before checking summability. -/
theorem first_occurrence (D : Listing E) (x : X) (a : X → ℝ)
    (sub : ∀ z, ¬ E.r x z → a z = 0) :
    (∑' z, a z) = ∑' i, if (∀ j, j < i → D.atIndex x j ≠ D.atIndex x i)
      then a (D.atIndex x i) else 0 := by
  let first (i : ℕ) := ∀ j, j < i → D.atIndex x j ≠ D.atIndex x i
  let b (i : ℕ) := if first i then a (D.atIndex x i) else 0
  have good (i : Function.support b) : first i.val := by
    by_contra bad
    exact i.prop (by simp [b,bad])
  change (∑' z, a z) = ∑' i, b i
  refine tsum_eq_tsum_of_ne_zero_bij (fun i => D.atIndex x i.val) ?_ ?_
    (fun i => (ite_eq_left (good i)).symm)
  · intro i j e
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt fun l => good i _ l e.symm)
      (le_of_not_gt fun l => good j _ l e)
  · intro z hz
    have r : E.r x z := by_contra fun n => hz (sub _ n)
    let i := Nat.find (D.locate r)
    have e : D.atIndex x i = z := Nat.find_spec (D.locate r)
    have t : first i := fun j l eq => Nat.find_min (D.locate r) l (eq.trans e)
    have ne : b i ≠ 0 := by simpa only [b,ite_eq_left t,e] using (show a z ≠ 0 from hz)
    exact ⟨⟨i,ne⟩,e⟩

variable [StandardBorelSpace X]

theorem measurable_defect (D : Listing E) (p : Kernel E) (j : ℕ) :
    Measurable fun x => p.defect x (D.atIndex x j) := by
  let a (x z : X) := |p.p x z - p.p (D.atIndex x j) z|
  have sub (x z : X) (n : ¬ E.r x z) : a x z = 0 := by
    have bad : ¬ E.r (D.atIndex x j) z := fun e => n (E.trans (D.related x j) e)
    simp [a,p.sub _ _ n,p.sub _ _ bad]
  change Measurable (fun x => ∑' z, a x z)
  simp_rw [fun x => first_occurrence D x (a x) (sub x)]
  apply Measurable.tsum
  intro i
  exact Measurable.ite (Measurable.forall fun k => measurable_const.imp
    (((D.borel k).eq (D.borel i)).not)).setOf
    (continuous_abs.measurable.comp ((p.test.comp (measurable_id.prodMk (D.borel i))).sub
      (p.test.comp ((D.borel j).prodMk (D.borel i))))) measurable_const

/-- The least positive waiting time in (11). The indices for the kernels
begin at zero in Lean. We require a positive index even at the first stage. -/
def Ready (B : Geometry E) (p : ℕ → Kernel E) (x : X) (n k : ℕ) :=
  0 < k ∧ ∀ j, k ≤ j → ∀ y ∈ B.W (n+1) x, (p j).defect x y ≤ err n

theorem waiting (B : Geometry E) (p : ℕ → Kernel E) (h : SequenceWitness p) :
    ∃ f : X → ℕ → ℕ, Measurable f ∧ ∀ x n, IsLeast {k | Ready B p x n k} (f x n) := by
  let D := B.listed.some
  have ex (x : X) (n : ℕ) : ∃ k, Ready B p x n k := by
    have ev : ∀ᶠ j in atTop, ∀ y ∈ B.W (n+1) x, (p j).defect x y ≤ err n :=
      (B.finite _ _).eventually_all.mpr fun y hy =>
        (h x y (B.sub _ _ _ hy)).eventually (ge_mem_nhds (err_pos n))
    obtain ⟨k,hk⟩ := eventually_atTop.mp ev
    exact ⟨k+1,by omega,fun j l => hk j (by omega)⟩
  refine ⟨fun x n => Nat.find (ex x n),?_,fun x n =>
    ⟨Nat.find_spec (ex x n),fun _ hk => Nat.find_min' (ex x n) hk⟩⟩
  apply Measurable.of_eval
  intro n
  apply measurable_find
  intro k
  have m (j) : Measurable fun x => ∀ y ∈ B.W (n+1) x, (p j).defect x y ≤ err n := by
    have eq : (fun x => ∀ y ∈ B.W (n+1) x, (p j).defect x y ≤ err n) =
        fun x => ∀ i, D.atIndex x i ∈ B.W (n+1) x → (p j).defect x (D.atIndex x i) ≤ err n := by
      funext x
      exact propext ⟨fun ok _ => ok _,fun ok y hy => by
        obtain ⟨i,rfl⟩ := D.locate (B.sub _ _ _ hy)
        exact ok i hy⟩
    rw [eq]
    exact Measurable.forall fun i =>
      ((B.borel _).comp (measurable_id.prodMk (D.borel i))).imp
        (measurableSet_le (measurable_defect D (p j) i) measurable_const).mem
  exact (measurable_const.and (Measurable.forall fun j => measurable_const.imp (m j))).setOf

def OneBound (B : Geometry E) :=
  ∃ (p : ℕ → Kernel E) (f : X → ℕ → ℕ), SequenceWitness p ∧
    (∀ x n, IsLeast {k | Ready B p x n k} (f x n)) ∧ RandomBound E f

theorem theoremC_12 (D : Listing E) (h : JoinedStages E) : Amenable E ∧ AllBounds E := by
  refine ⟨?_,all_of_joined D h⟩
  obtain ⟨a,J,_,v⟩ := h
  exact proposition4_back D ⟨a,J,v⟩

theorem theoremC_23 (B : Geometry E) (h : Amenable E ∧ AllBounds E) : OneBound B := by
  obtain ⟨⟨p,hp⟩,b⟩ := h
  obtain ⟨f,m,e⟩ := waiting B p hp
  exact ⟨p,f,hp,e,b f m⟩

end RandomFinitePartitions
