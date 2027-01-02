import AmenableToasts.Growth
import AmenableToasts.Shift
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat

/-! # Examples and axioms

The group of integers is amenable, and the shift graph of its generator has uniform subexponential
growth. So both parts of Corollary 4 apply to this graph. It has no cycles, and its separation index
is exactly one. -/

set_option autoImplicit false
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Amenable)

/-- It is enough that right translation by `g` takes every element of `F` into `F` or into a set
with at most `|F|/k` elements. -/
theorem amenable_of {G : Type*} [Group G] (h : ∀ (S : Finset G) (k : ℕ), ∃ F : Finset G,
    F.Nonempty ∧ ∀ g ∈ S, ∃ T : Finset G, k*T.card ≤ F.card ∧ ∀ x ∈ F, x*g ∈ F ∨ x*g ∈ T) :
    Amenable G := by
  intro S k
  obtain ⟨F,ne,hF⟩ := h S k
  refine ⟨F,ne,fun g hg => ?_⟩
  obtain ⟨T,hT,out⟩ := hF g hg
  refine (Nat.mul_le_mul_left k (Finset.card_le_card fun x hx => ?_)).trans hT
  obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (out y hy).resolve_left no

/-- The integers are amenable: a translation moves only the ends of a long interval out of it. -/
theorem amenable_int : Amenable (Multiplicative ℤ) := by
  refine amenable_of fun S k => ?_
  let M : ℕ := S.sup fun g => (Multiplicative.toAdd g).natAbs
  let N : ℕ := k*M+1
  let f : ℕ ↪ Multiplicative ℤ := ⟨fun n => Multiplicative.ofAdd (n : ℤ),fun a b h => by
    exact_mod_cast Multiplicative.ofAdd.injective h⟩
  refine ⟨(Finset.range N).map f,⟨f 0,Finset.mem_map_of_mem f (Finset.mem_range.mpr (by omega))⟩,
    fun g hg => ?_⟩
  have hM : (Multiplicative.toAdd g).natAbs ≤ M :=
    Finset.le_sup (f := fun g : Multiplicative ℤ => (Multiplicative.toAdd g).natAbs) hg
  refine ⟨(Finset.range (Multiplicative.toAdd g).natAbs).image fun j : ℕ =>
      if 0 ≤ Multiplicative.toAdd g then Multiplicative.ofAdd ((N : ℤ)+j)
      else Multiplicative.ofAdd (-(j : ℤ)-1),?_,fun x hx => ?_⟩
  · refine (Nat.mul_le_mul_left k (Finset.card_image_le.trans
      ((Finset.card_range _).le.trans hM))).trans ?_
    rw [Finset.card_map,Finset.card_range]
    omega
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
  have hn := Finset.mem_range.mp hn
  by_cases out : 0 ≤ (n : ℤ)+Multiplicative.toAdd g ∧ (n : ℤ)+Multiplicative.toAdd g < N
  · refine Or.inl (Finset.mem_map.mpr ⟨((n : ℤ)+Multiplicative.toAdd g).toNat,
      Finset.mem_range.mpr (by omega),?_⟩)
    change Multiplicative.ofAdd ((((n : ℤ)+Multiplicative.toAdd g).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg out.1]
    rfl
  refine Or.inr ?_
  by_cases s : 0 ≤ Multiplicative.toAdd g
  · refine Finset.mem_image.mpr ⟨((n : ℤ)+Multiplicative.toAdd g-N).toNat,
      Finset.mem_range.mpr (by omega),?_⟩
    rw [if_pos s,Int.toNat_of_nonneg (by omega),add_sub_cancel]
    rfl
  · refine Finset.mem_image.mpr ⟨(-((n : ℤ)+Multiplicative.toAdd g)-1).toNat,
      Finset.mem_range.mpr (by omega),?_⟩
    rw [if_neg s,Int.toNat_of_nonneg (by omega),
      show -(-((n : ℤ)+Multiplicative.toAdd g)-1)-1 = (n : ℤ)+Multiplicative.toAdd g by ring]
    rfl

instance : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)

/-- The shift graph of the integers with the generator `1`. -/
theorem shift_int : Toastable (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) ∧
    asi (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) = 1 := by
  refine ⟨(corollary4_b amenable_int _).2.1,(corollary4_b amenable_int _).2.2.2 inferInstance ?_⟩
  rw [Finset.coe_singleton,Subgroup.eq_top_iff']
  intro g
  refine Subgroup.mem_closure_singleton.mpr ⟨Multiplicative.toAdd g,?_⟩
  change Multiplicative.ofAdd (Multiplicative.toAdd g*1) = g
  rw [mul_one]
  rfl

/-- At distance at most `r` from a point there are only its translates by integers between `-r` and
`r`. -/
theorem shift_near {r : ℕ} {x y : FreePart unitInterval (Multiplicative ℤ)}
    (h : Near (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) r x y) :
    ∃ n ∈ Finset.Icc (-(r : ℤ)) r, Multiplicative.ofAdd n • x = y := by
  obtain ⟨p,hp⟩ := h
  induction p generalizing r with
  | nil => exact ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,one_smul _ _⟩
  | @cons x v y e p ih =>
    rw [SimpleGraph.Walk.length_cons] at hp
    obtain ⟨n,hn,rfl⟩ := ih (r := r-1) (by omega)
    have hn := Finset.mem_Icc.mp hn
    obtain ⟨s,hs,e|e⟩ := schreier_edges _ x v e
    · rw [Finset.mem_singleton.mp hs] at e
      refine ⟨n+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [ofAdd_add,mul_smul,e]
    · rw [Finset.mem_singleton.mp hs] at e
      refine ⟨n-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [← e,← mul_smul,← ofAdd_add,sub_add_cancel]

/-- The shift graph of the integers has uniform subexponential growth. -/
theorem shift_growth : SubexponentialGrowth (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (4/ε^2)
  refine ⟨N,fun r hr x => ?_⟩
  let B := (Finset.Icc (-(r : ℤ)) r).image fun n => Multiplicative.ofAdd n • x
  have sub : {y | Near (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) r x y} ⊆ (B : Set _) := by
    intro y h
    obtain ⟨n,hn,e⟩ := shift_near h
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n,hn,e⟩)
  refine ⟨B.finite_toSet.subset sub,?_⟩
  have card : {y | Near (shiftGraph {Multiplicative.ofAdd (1 : ℤ)}) r x y}.ncard ≤ 2*r+1 := by
    refine (Set.ncard_le_ncard sub B.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have big : 4 ≤ ε^2*r := by
    rw [div_le_iff₀ (by positivity)] at hN
    have : (N : ℝ) ≤ r := Nat.cast_le.mpr hr
    nlinarith [sq_nonneg ε]
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc
    _ ≤ (2*r+1 : ℝ) := by exact_mod_cast card
    _ ≤ 1+ε*r+(ε*r)^2/2 := by nlinarith [mul_nonneg hε.le r0]
    _ ≤ _ := Real.quadratic_le_exp_of_nonneg (by positivity)

/-! ### Squares in the plane

The example after the definition of a toast in the paper. The group of pairs of integers acts on
itself by translations, and the square with the side from `-2^n` to `2^n` is the only cell of stage
`n`. -/

section Squares

/-- The group of pairs of integers, written multiplicatively. -/
abbrev Plane := Multiplicative (ℤ × ℤ)

instance : MeasurableSpace Plane := ⊤

/-- The only cell of stage `n`. -/
def square (n : ℕ) (x : Plane) : Prop :=
  |(Multiplicative.toAdd x).1| ≤ 2^n ∧ |(Multiplicative.toAdd x).2| ≤ 2^n

theorem square_mono {m n : ℕ} (h : m ≤ n) {x : Plane} (k : square m x) : square n x := by
  have : (2 : ℤ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) h
  exact ⟨k.1.trans this,k.2.trans this⟩

theorem square_step {n : ℕ} {g x : Plane} (h : square n g) (k : square n x) :
    square (n+1) (g • x) := by
  have e : (2 : ℤ)^(n+1) = 2^n+2^n := by ring
  have one : (Multiplicative.toAdd (g • x)).1 =
      (Multiplicative.toAdd g).1+(Multiplicative.toAdd x).1 := rfl
  have two : (Multiplicative.toAdd (g • x)).2 =
      (Multiplicative.toAdd g).2+(Multiplicative.toAdd x).2 := rfl
  constructor
  · rw [one,e]
    exact (abs_add_le _ _).trans (add_le_add h.1 k.1)
  · rw [two,e]
    exact (abs_add_le _ _).trans (add_le_add h.2 k.2)

/-- Every finite set lies in some square. -/
theorem square_exhaust (F : Finset Plane) : ∃ N, ∀ g ∈ F, square N g := by
  let size (g : Plane) := (Multiplicative.toAdd g).1.natAbs+(Multiplicative.toAdd g).2.natAbs
  refine ⟨F.sup size,fun g hg => ?_⟩
  have h : size g < 2^(F.sup size) := (Finset.le_sup hg).trans_lt (Nat.lt_two_pow_self)
  have h' : ((size g : ℕ) : ℤ) < 2^(F.sup size) := by exact_mod_cast h
  constructor
  · rw [Int.abs_eq_natAbs]
    exact le_trans (by exact_mod_cast Nat.le_add_right _ _) h'.le
  · rw [Int.abs_eq_natAbs]
    exact le_trans (by exact_mod_cast Nat.le_add_left _ _) h'.le

theorem square_toast : Toast Plane (fun n (x y : Plane) => square n x ∧ square n y) ∧
    ∀ x : Plane, Captures Plane (fun n (x y : Plane) => square n x ∧ square n y) x := by
  refine ⟨⟨fun n => ⟨?_,fun _ _ h => h.symm,fun _ _ _ h k => ⟨h.1,k.2⟩⟩,fun n => ?_,
    fun F => ⟨0,fun n _ x y h k _ => ⟨h.1,k.1⟩⟩,fun F => ?_⟩,fun x g h N => ?_⟩
  · exact MeasurableSet.prod (s := {x | square n x}) (t := {x | square n x}) trivial trivial
  · let B : Finset Plane := (Finset.Icc ((-(2^(n+1)),-(2^(n+1))) : ℤ × ℤ) (2^(n+1),2^(n+1))).map
      Multiplicative.ofAdd.toEmbedding
    have mem {g : Plane} (h : square (n+1) g) : g ∈ B := by
      refine Finset.mem_map.mpr ⟨Multiplicative.toAdd g,?_,rfl⟩
      exact Finset.mem_Icc.mpr ⟨⟨(abs_le.mp h.1).1,(abs_le.mp h.2).1⟩,
        ⟨(abs_le.mp h.1).2,(abs_le.mp h.2).2⟩⟩
    refine ⟨B,fun x y h => ⟨y*x⁻¹,mem ?_,inv_mul_cancel_right y x⟩⟩
    have inv : square n x⁻¹ := by
      refine ⟨?_,?_⟩
      · exact (abs_neg (Multiplicative.toAdd x).1).le.trans h.1.1
      · exact (abs_neg (Multiplicative.toAdd x).2).le.trans h.1.2
    exact square_step h.2 inv
  · obtain ⟨N,hN⟩ := square_exhaust F
    refine ⟨N,fun m hm n hn a a' b c h k _ e => ⟨k.1,?_⟩⟩
    obtain ⟨g,hg,rfl⟩ := e
    exact square_mono hn (square_step (square_mono hm (hN g hg)) h.2)
  · obtain ⟨M,hM⟩ := square_exhaust {g • x,h • x}
    exact ⟨max N M,le_max_left _ _,square_mono (le_max_right _ _) (hM _ (by simp)),
      square_mono (le_max_right _ _) (hM _ (by simp))⟩

end Squares

/-- There are six maps in Lemma 8. -/
theorem six : Fintype.card Weiss.PhaseIndex = 6 := rfl

end AmenableToasts

#print axioms AmenableToasts.theorem1
#print axioms AmenableToasts.theorem1_group
#print axioms AmenableToasts.theorem2
#print axioms AmenableToasts.theorem3
#print axioms AmenableToasts.corollary4_a
#print axioms AmenableToasts.corollary4_b
#print axioms AmenableToasts.lemma5
#print axioms AmenableToasts.lemma6
#print axioms AmenableToasts.theorem7
#print axioms AmenableToasts.lemma8
#print axioms AmenableToasts.proposition9
#print axioms AmenableToasts.lemma10
#print axioms AmenableToasts.lemma11
#print axioms AmenableToasts.UniformlyAmenable.centers
#print axioms AmenableToasts.uniformly_amenable
#print axioms AmenableToasts.shift_int
#print axioms AmenableToasts.shift_growth
#print axioms AmenableToasts.square_toast
