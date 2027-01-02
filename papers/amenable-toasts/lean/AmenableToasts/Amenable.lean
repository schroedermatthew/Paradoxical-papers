import AmenableToasts.Moves
import FOne.Menu
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniformly Borel amenable actions

An action is uniformly Borel amenable if every point has a probability distribution on finitely many
points of its orbit, and neighbors have almost the same distribution. The actions of amenable groups
have this property. We show that such an action has the finite lists of Borel center maps from which
RayjunWang's proof starts. This follows Elek and Timár, who treat graphs of bounded degree. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves Amenable Centers ind)
open FOne.Menu (Priority winner winner_mem disagreement_bound ball_coloring neighborhood_bound)

/-- **A uniformly Borel amenable action.** For every finite set `S` of group elements and every
`ε > 0` there are a finite set `D` and a Borel function `p` with the following properties. For every
point `x` the function `p x` is a probability distribution on the points to which `D` takes `x`. If
`g ∈ S`, then the distributions of `x` and `g • x` differ by at most `ε` in total. -/
def UniformlyAmenable (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ (D : Finset G) (p : X → X → ℝ),
    Measurable (fun t : X × X => p t.1 t.2) ∧ (∀ x z, 0 ≤ p x z) ∧
    (∀ x z, p x z ≠ 0 → Adj D x z) ∧ (∀ x, ∑ᶠ z, p x z = 1) ∧
    ∀ x, ∀ g ∈ S, ∑ᶠ z, |p x z-p (g • x) z| ≤ ε

/-! ### Distributions with finite support -/

section Distributions
variable {X : Type*}

/-- A function whose sum is not zero has finite support. -/
theorem finite_of_sum {p : X → ℝ} (h : ∑ᶠ z, p z = 1) : (Function.support p).Finite := by
  by_contra no
  rw [finsum_of_infinite_support no] at h
  exact zero_ne_one h

theorem sum_on {p : X → ℝ} {U : Finset X} (h : ∀ z, p z ≠ 0 → z ∈ U) : ∑ᶠ z, p z = ∑ z ∈ U, p z :=
  finsum_eq_sum_of_support_subset p fun z hz => h z hz

/-- A finite set that contains the supports of two functions with finite support. -/
theorem common {p q : X → ℝ} (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    ∃ U : Finset X, (∀ z, p z ≠ 0 → z ∈ U) ∧ (∀ z, q z ≠ 0 → z ∈ U) ∧
      ∀ z, |p z-q z| ≠ 0 → z ∈ U := by
  refine ⟨hp.toFinset ∪ hq.toFinset,fun z h => Finset.mem_union_left _ (hp.mem_toFinset.mpr h),
    fun z h => Finset.mem_union_right _ (hq.mem_toFinset.mpr h),fun z h => ?_⟩
  by_cases k : p z = 0
  · refine Finset.mem_union_right _ (hq.mem_toFinset.mpr fun l => h ?_)
    rw [k,show q z = 0 from l,sub_zero,abs_zero]
  · exact Finset.mem_union_left _ (hp.mem_toFinset.mpr k)

variable {d : ℕ} (c : X → Fin d)

/-- The distribution of the color of a random point. -/
def weight (p : X → ℝ) (i : Fin d) : ℝ := ∑ᶠ z, if c z = i then p z else 0

variable {c}

theorem weight_on {p : X → ℝ} {U : Finset X} (h : ∀ z, p z ≠ 0 → z ∈ U) (i : Fin d) :
    weight c p i = ∑ z ∈ U, if c z = i then p z else 0 :=
  sum_on fun z hz => h z fun k => hz (by rw [k,ite_self])

theorem weight_nonneg {p : X → ℝ} (h : ∀ z, 0 ≤ p z) (i : Fin d) : 0 ≤ weight c p i :=
  finsum_nonneg fun z => by split_ifs; exacts [h z,le_rfl]

theorem weight_sum {p : X → ℝ} (h : ∑ᶠ z, p z = 1) : ∑ i, weight c p i = 1 := by
  have fin := finite_of_sum h
  have mem (z : X) (hz : p z ≠ 0) : z ∈ fin.toFinset := fin.mem_toFinset.mpr hz
  simp_rw [weight_on mem]
  rw [Finset.sum_comm,← h,sum_on mem]
  exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

theorem weight_le {p : X → ℝ} (h0 : ∀ z, 0 ≤ p z) (h : ∑ᶠ z, p z = 1) (i : Fin d) :
    weight c p i ≤ 1 := by
  rw [← weight_sum (c := c) h]
  exact Finset.single_le_sum (fun j _ => weight_nonneg h0 j) (Finset.mem_univ i)

/-- Two distributions do not differ more if we only look at the color. -/
theorem weight_diff {p q : X → ℝ} (hp : (Function.support p).Finite)
    (hq : (Function.support q).Finite) :
    ∑ i, |weight c p i-weight c q i| ≤ ∑ᶠ z, |p z-q z| := by
  obtain ⟨U,mp,mq,md⟩ := common hp hq
  rw [sum_on md]
  calc
    _ ≤ ∑ i, ∑ z ∈ U, if c z = i then |p z-q z| else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [weight_on mp,weight_on mq,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      split_ifs
      · exact le_rfl
      · rw [sub_zero,abs_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

/-- If different points of the support have different colors, then the weight of a color is the
probability of the point with this color. -/
theorem weight_point {p : X → ℝ} (inj : ∀ y z, p y ≠ 0 → p z ≠ 0 → c y = c z → y = z) {z : X}
    (hz : p z ≠ 0) : weight c p (c z) = p z := by
  rw [weight,finsum_eq_single _ z fun y hy => ?_,if_pos rfl]
  split_ifs with e
  · by_contra h
    exact hy (inj y z h hz e)
  · rfl

end Distributions

/-! ### Tickets -/

section Tickets
variable {d : ℕ}

/-- Every color `i` gets a number of tickets proportional to its weight. -/
def tickets (n : ℕ) (w : Fin d → ℝ) : Finset (Fin d × Fin n) :=
  Finset.univ.filter fun t => (t.2.val : ℝ) < n*w t.1

theorem card_tickets (n : ℕ) {w : Fin d → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    n*∑ i, w i ≤ ((tickets n w).card : ℝ) ∧ ((tickets n w).card : ℝ) ≤ n*∑ i, w i+d := by
  have e : (tickets n w).card = ∑ i, ⌈n*w i⌉₊ := by
    rw [tickets,Finset.card_filter,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun j : Fin n => (j.val : ℝ) < n*w i) =
        Finset.univ.filter fun j : Fin n => j.val < ⌈n*w i⌉₊ := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.lt_ceil]
    rw [this,Fin.card_filter_val_lt,min_eq_right]
    exact Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) (h1 i))
  rw [e,Nat.cast_sum,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Nat.le_ceil _
  · calc
      _ ≤ ∑ i, (n*w i+1) := Finset.sum_le_sum fun i _ =>
        (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (h0 i))).le
      _ = _ := by simp [Finset.sum_add_distrib]

/-- Most tickets of two similar vectors of weights are the same. -/
theorem tickets_diff (n k : ℕ) {v w : Fin d → ℝ} (v0 : ∀ i, 0 ≤ v i) (v1 : ∀ i, v i ≤ 1)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) (sum : ∑ i, v i = 1)
    (near : 2*k*∑ i, |v i-w i| ≤ 1) (big : 2*k*d ≤ n) :
    k*((tickets n v ∪ tickets n w) \ (tickets n v ∩ tickets n w)).card ≤
      (tickets n v ∪ tickets n w).card := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have union : tickets n v ∪ tickets n w = tickets n fun i => max (v i) (w i) := by
    ext t
    simp only [tickets,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      mul_max_of_nonneg _ _ n0,lt_max_iff]
  have inter : tickets n v ∩ tickets n w = tickets n fun i => min (v i) (w i) := by
    ext t
    simp only [tickets,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
      mul_min_of_nonneg _ _ n0,lt_min_iff]
  have sub : tickets n v ∩ tickets n w ⊆ tickets n v ∪ tickets n w :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have up := (card_tickets n (w := fun i => max (v i) (w i)) (fun i => le_max_of_le_left (v0 i))
    (fun i => max_le (v1 i) (w1 i))).2
  have lo := (card_tickets n (w := fun i => min (v i) (w i)) (fun i => le_min (v0 i) (w0 i))
    (fun i => min_le_of_left_le (v1 i))).1
  have all := (card_tickets n v0 v1).1
  rw [← union] at up
  rw [← inter] at lo
  rw [sum,mul_one] at all
  have le : ((tickets n v).card : ℝ) ≤ (tickets n v ∪ tickets n w).card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
  have diff : (((tickets n v ∪ tickets n w) \ (tickets n v ∩ tickets n w)).card : ℝ) ≤
      n*∑ i, |v i-w i|+d := by
    have e : ∑ i, |v i-w i| = ∑ i, max (v i) (w i)-∑ i, min (v i) (w i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (max_sub_min_eq_abs' (v i) (w i)).symm
    rw [Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),e,mul_sub]
    linarith
  have big' : 2*(k : ℝ)*d ≤ n := by exact_mod_cast big
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (k : ℝ)*((tickets n v ∪ tickets n w) \ (tickets n v ∩ tickets n w)).card ≤
      (tickets n v ∪ tickets n w).card := by
    have one := mul_le_mul_of_nonneg_left diff k0
    have two := mul_le_mul_of_nonneg_left near n0
    nlinarith
  exact_mod_cast this

end Tickets

/-! ### Random centers -/

section Lists
variable {G X : Type*} [Group G] [MulAction G X] {D : Finset G} {p : X → X → ℝ} {d n : ℕ}
  {c : X → Fin d}

/-- A color with a ticket is the color of a point that has positive probability. -/
theorem ticket_point (supp : ∀ x z, p x z ≠ 0 → Adj D x z) {x : X} {t : Fin d × Fin n}
    (h : t ∈ tickets n (weight c (p x))) : ∃ g ∈ D, c (g • x) = t.1 ∧ p x (g • x) ≠ 0 := by
  have h := (Finset.mem_filter.mp h).2
  have pos : weight c (p x) t.1 ≠ 0 := by
    intro k
    rw [k,mul_zero] at h
    exact absurd h (not_lt.mpr (Nat.cast_nonneg _))
  obtain ⟨z,hz⟩ : ∃ z, (if c z = t.1 then p x z else 0) ≠ 0 := by
    by_contra! no
    exact pos (by rw [weight,finsum_congr no,finsum_zero])
  have cz : c z = t.1 := by
    by_contra k
    exact hz (if_neg k)
  rw [if_pos cz] at hz
  obtain ⟨g,hg,rfl⟩ := supp x z hz
  exact ⟨g,hg,cz,hz⟩

variable [MeasurableSpace X] [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x)
include hm

omit [StandardBorelSpace X] in
/-- The set of tickets is a Borel function of the point. -/
theorem tickets_measurable (meas : Measurable fun t : X × X => p t.1 t.2)
    (supp : ∀ x z, p x z ≠ 0 → Adj D x z) (hc : Measurable c)
    (inj : ∀ x, ∀ a ∈ D, ∀ b ∈ D, c (a • x) = c (b • x) → a • x = b • x) :
    Measurable fun x => tickets n (weight c (p x)) := by
  have point (x : X) {z : X} (hz : p x z ≠ 0) : weight c (p x) (c z) = p x z :=
    weight_point (fun y z hy hz e => by
      obtain ⟨a,ha,rfl⟩ := supp x y hy
      obtain ⟨b,hb,rfl⟩ := supp x z hz
      exact inj x a ha b hb e) hz
  refine measurable_finset_iff.mpr fun t => measurableSet_setOfPred.mp ?_
  have e : {x | t ∈ tickets n (weight c (p x))} = ⋃ g ∈ D,
      {x | c (g • x) = t.1} ∩ {x | (t.2.val : ℝ) < n*p x (g • x)} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,exists_prop]
    constructor
    · intro h
      obtain ⟨g,hg,e,hz⟩ := ticket_point supp h
      have h := (Finset.mem_filter.mp h).2
      rw [← e,point x hz] at h
      exact ⟨g,hg,e,h⟩
    · rintro ⟨g,hg,e,h⟩
      have hz : p x (g • x) ≠ 0 := by
        intro k
        rw [k,mul_zero] at h
        exact absurd h (not_lt.mpr (Nat.cast_nonneg _))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rwa [← e,point x hz]
  rw [e]
  exact D.measurableSet_biUnion fun g _ =>
    (measurableSet_eq_fun (hc.comp (hm g)) measurable_const).inter (measurableSet_lt
      measurable_const (measurable_const.mul (meas.comp (measurable_id.prodMk (hm g)))))

/-- **The lists of center maps.** Color the space such that different points near each other have
different colors. Give every color a number of tickets proportional to the probability of its point.
For every order of all possible tickets the center is the point whose color has the first ticket.
For most orders this is the same point for all neighbors. -/
theorem UniformlyAmenable.centers (h : UniformlyAmenable G X) : Centers G X := by
  intro S hS b
  let k := S.card*b
  obtain ⟨D,p,meas,nonneg,supp,sum,near⟩ := h S (1/(2*((k : ℝ)+1))) (by positivity)
  obtain ⟨d,c,hc,hcol⟩ := ball_coloring hm (D ∪ D*S)
  let n := 2*k*d+1
  let P (x : X) := tickets n (weight c (p x))
  have w0 (x : X) (i : Fin d) : 0 ≤ weight c (p x) i := weight_nonneg (nonneg x) i
  have w1 (x : X) (i : Fin d) : weight c (p x) i ≤ 1 := weight_le (nonneg x) (sum x) i
  have ne (x : X) : (P x).Nonempty := by
    have le := (card_tickets n (w0 x) (w1 x)).1
    rw [weight_sum (sum x),mul_one] at le
    exact Finset.card_pos.mp ((Nat.succ_pos _).trans_le (Nat.cast_le.mp le))
  let I := Priority (Fin d × Fin n)
  -- the element of `D` is a function of finite data
  let sel (a : I) (u : D → Fin d) (Q : Finset (Fin d × Fin n)) : G :=
    if h : ∃ (hQ : Q.Nonempty) (g : D), u g = (winner hQ a).1 then h.choose_spec.choose.val else 1
  let z (x : X) (a : I) : X := sel a (fun g => c (g.val • x)) (P x) • x
  have hz (x : X) (a : I) : ∃ g ∈ D, g • x = z x a ∧ c (z x a) = (winner (ne x) a).1 := by
    have ex : ∃ (hQ : (P x).Nonempty) (g : D), c (g.val • x) = (winner hQ a).1 := by
      obtain ⟨g,hg,e,-⟩ := ticket_point supp (winner_mem (ne x) a)
      exact ⟨ne x,⟨g,hg⟩,e⟩
    refine ⟨ex.choose_spec.choose.val,ex.choose_spec.choose.property,?_,?_⟩
    · simp only [z,sel,dif_pos ex]
    · simp only [z,sel,dif_pos ex]
      exact ex.choose_spec.choose_spec
  have mz (a : I) : Measurable fun x => z x a := by
    have one : Measurable fun x : X => ((fun g : D => c (g.val • x)),P x) :=
      (Measurable.of_eval fun g : D => hc.comp (hm g.val)).prodMk
        (tickets_measurable hm meas supp hc fun x a ha b hb =>
          hcol x a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
    have two : Measurable fun v : ((D → Fin d) × Finset (Fin d × Fin n)) × X =>
        sel a v.1.1 v.1.2 • v.2 :=
      measurable_from_prod_countable_right fun u => hm (sel a u.1 u.2)
    exact two.comp (one.prodMk measurable_id)
  have edge (x : X) (s : G) (hs : s ∈ S) :
      k*(Finset.univ.filter fun a => z x a ≠ z (s • x) a).card ≤ Fintype.card I := by
    have close : 2*(k : ℝ)*∑ i, |weight c (p x) i-weight c (p (s • x)) i| ≤ 1 := by
      have := (weight_diff (c := c) (finite_of_sum (sum x)) (finite_of_sum (sum (s • x)))).trans
        (near x s hs)
      rw [le_div_iff₀ (by positivity)] at this
      have pos : 0 ≤ ∑ i, |weight c (p x) i-weight c (p (s • x)) i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
    refine (Nat.mul_le_mul_left k (Finset.card_le_card ?_)).trans (disagreement_bound (ne x)
      (ne (s • x)) k (tickets_diff n k (w0 x) (w1 x) (w0 _) (w1 _) (weight_sum (sum x)) close
        (Nat.le_succ _)))
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun same => (Finset.mem_filter.mp ha).2 ?_⟩
    obtain ⟨g,hg,e,col⟩ := hz x a
    obtain ⟨g',hg',e',col'⟩ := hz (s • x) a
    rw [← e] at col ⊢
    rw [← e',← mul_smul] at col' ⊢
    exact hcol x g (Finset.mem_union_left _ hg) (g'*s)
      (Finset.mem_union_right _ (Finset.mul_mem_mul hg' hs))
      (col.trans ((congrArg Prod.fst same).trans col'.symm))
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _⟩,D,fun x i => z x (e i),
    fun i => mz (e i),fun x i => ?_,fun x => ?_⟩
  · obtain ⟨g,hg,h,-⟩ := hz x (e i)
    exact ⟨g,hg,h⟩
  · let bad (a : I) := ∃ y, Adj S x y ∧ z x a ≠ z y a
    have hb : b*(Finset.univ.filter bad).card ≤ Fintype.card I :=
      neighborhood_bound S ⟨1,hS.1⟩ b z x (edge x)
    have he : (Finset.univ.filter fun i => bad (e i)).card = (Finset.univ.filter bad).card :=
      Finset.card_equiv e fun i => by simp
    change (b : ℝ)*(∑ i, ind (bad (e i))) ≤ (Fintype.card I : ℝ)
    unfold ind
    rw [Finset.sum_boole,he,← Nat.cast_mul]
    exact Nat.cast_le.mpr hb

end Lists
/-! ### Amenable groups -/

section Groups
variable {G X : Type*} [Group G] [MulAction G X]

/-- The number of elements of `A` that take `x` to `z`. -/
def hits (A : Finset G) (x z : X) : ℝ := ∑ g ∈ A, if g • x = z then 1 else 0

theorem hits_nonneg (A : Finset G) (x z : X) : 0 ≤ hits A x z :=
  Finset.sum_nonneg fun g _ => by split_ifs; exacts [zero_le_one,le_rfl]

theorem hits_adj {A : Finset G} {x z : X} (h : hits A x z ≠ 0) : Adj A x z := by
  obtain ⟨g,hg,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨g,hg,by by_contra k; exact e (if_neg k)⟩

theorem hits_sum {A : Finset G} {x : X} {U : Finset X} (h : ∀ g ∈ A, g • x ∈ U) :
    ∑ z ∈ U, hits A x z = A.card := by
  unfold hits
  rw [Finset.sum_comm,Finset.card_eq_sum_ones,Nat.cast_sum]
  exact Finset.sum_congr rfl fun g hg => by
    rw [Finset.sum_ite_eq,if_pos (h g hg),Nat.cast_one]

/-- The distributions of `A` and `B` only differ where one of these sets is not contained in the
other. -/
theorem hits_diff (A B : Finset G) (x : X) (U : Finset X) (hA : ∀ g ∈ A, g • x ∈ U)
    (hB : ∀ g ∈ B, g • x ∈ U) :
    ∑ z ∈ U, |hits A x z-hits B x z| ≤ ((A \ B).card+(B \ A).card : ℝ) := by
  calc
    _ ≤ ∑ z ∈ U, (hits (A \ B) x z+hits (B \ A) x z) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hits,hits,← Finset.sum_sdiff_sub_sum_sdiff]
      refine (abs_sub _ _).trans ?_
      exact le_of_eq (congrArg₂ (· + ·) (abs_of_nonneg (hits_nonneg _ x z))
        (abs_of_nonneg (hits_nonneg _ x z)))
    _ = _ := by
      rw [Finset.sum_add_distrib,hits_sum fun g hg => hA g (Finset.mem_sdiff.mp hg).1,
        hits_sum fun g hg => hB g (Finset.mem_sdiff.mp hg).1]

/-- **Every Borel action of an amenable group is uniformly Borel amenable.** The distribution of `x`
is that of `g • x`, where `g` is a random element of a finite set `F` from the definition of an
amenable group. -/
theorem uniformly_amenable [MeasurableSpace X] [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable fun x : X => g • x) (ha : Amenable G) : UniformlyAmenable G X := by
  intro S ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  obtain ⟨F,ne,hF⟩ := ha S k
  have pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  refine ⟨F,fun x z => hits F x z/F.card,?_,fun x z => div_nonneg (hits_nonneg F x z) pos.le,
    fun x z h => hits_adj fun k => h (by simp only [k,zero_div]),fun x => ?_,fun x s hs => ?_⟩
  · refine Measurable.div_const (Finset.measurable_sum _ fun g _ => ?_) _
    exact Measurable.ite (measurableSet_eq_fun ((hm g).comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  · rw [sum_on (U := F.image fun g => g • x) fun z h => ?_,← Finset.sum_div,
      hits_sum fun g hg => Finset.mem_image_of_mem _ hg,div_self pos.ne']
    obtain ⟨g,hg,e⟩ := hits_adj (A := F) (x := x) (z := z) fun k => h (by simp only [k,zero_div])
    exact Finset.mem_image.mpr ⟨g,hg,e⟩
  -- the distribution of `s • x` belongs to the set `F * s`
  have shift (z : X) : hits F (s • x) z = hits (F.image (· * s)) x z := by
    unfold hits
    rw [Finset.sum_image fun a _ b _ e => mul_right_cancel e]
    simp only [mul_smul]
  let U := F.image (fun g => g • x) ∪ (F.image (· * s)).image fun g => g • x
  have one (g : G) (hg : g ∈ F) : g • x ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)
  have two (g : G) (hg : g ∈ F.image (· * s)) : g • x ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have inside (A : Finset G) (h : ∀ g ∈ A, g • x ∈ U) {z : X} (hz : z ∉ U) : hits A x z = 0 := by
    by_contra k
    obtain ⟨g,hg,rfl⟩ := hits_adj k
    exact hz (h g hg)
  rw [sum_on (U := U) fun z h => ?_]
  · have card : (F \ F.image (· * s)).card = (F.image (· * s) \ F).card := by
      have a := Finset.card_sdiff_add_card_inter F (F.image (· * s))
      have b := Finset.card_sdiff_add_card_inter (F.image (· * s)) F
      rw [Finset.inter_comm,Finset.card_image_of_injective _ (mul_left_injective s)] at b
      omega
    have le : (k : ℝ)*(F.image (· * s) \ F).card ≤ F.card := by exact_mod_cast hF s hs
    calc
      _ = (∑ z ∈ U, |hits F x z-hits (F.image (· * s)) x z|)/F.card := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        beta_reduce
        rw [shift,← sub_div,abs_div,abs_of_pos pos]
      _ ≤ (2*(F.image (· * s) \ F).card)/F.card := by
        refine div_le_div_of_nonneg_right ((hits_diff _ _ x U one two).trans_eq ?_) pos.le
        rw [card,two_mul]
      _ ≤ ε := by
        rw [div_le_iff₀ pos]
        have k0 : (0 : ℝ) < k := (by positivity : 0 < 2/ε).trans hk
        have : 2 < k*ε := by rwa [div_lt_iff₀ hε] at hk
        nlinarith [Nat.cast_nonneg (α := ℝ) (F.image (· * s) \ F).card]
  · by_contra hz
    exact h (by beta_reduce; rw [shift,inside F one hz,inside _ two hz,sub_self,abs_zero])

end Groups
end AmenableToasts
