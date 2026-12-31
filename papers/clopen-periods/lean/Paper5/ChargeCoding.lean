import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Paper5.ChargeEuler

/-!
# Coding convex sets by signs

For a compact convex family of real vectors the closure of its sign patterns
has an integral charge. The charge respects all coordinate permutations that
preserve the family.
-/

noncomputable section

namespace Paper5.Euler

open scoped Classical

variable {I : Type*} {K : Set (I → ℝ)}

def sign (x : I → ℝ) (i : I) : Bool := decide (0 ≤ x i)

def Codes (K : Set (I → ℝ)) := ↥(closure (sign '' K))

instance : TopologicalSpace (Codes K) := instTopologicalSpaceSubtype

instance : CompactSpace (Codes K) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

instance [Countable I] : TopologicalSpace.MetrizableSpace (Codes K) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace ↥(closure (sign '' K)))

instance : TotallyDisconnectedSpace (Codes K) :=
  inferInstanceAs (TotallyDisconnectedSpace ↥(closure (sign '' K)))

def sample (x : I → ℝ) (hx : x ∈ K) : Codes K :=
  ⟨sign x, subset_closure ⟨x, hx, rfl⟩⟩

theorem finite_variables (f : C(Codes K, ℤ)) :
    ∃ s : Finset I, ∀ x y : Codes K, (∀ i ∈ s, x.val i = y.val i) → f x = f y := by
  have localBox (x : Codes K) : ∃ (s : Finset I) (U : ∀ _ : I, Set Bool),
      (∀ i ∈ s, IsOpen (U i) ∧ x.val i ∈ U i) ∧
      ∀ y : Codes K, y.val ∈ (s : Set I).pi U → f y = f x := by
    obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp (f.continuous.isOpen_preimage {f x}
      (isOpen_discrete _))
    have hx : x.val ∈ V := by
      have h1 : x ∈ f ⁻¹' {f x} := rfl
      rw [← he] at h1
      exact h1
    obtain ⟨s, U, hu, hs⟩ := isOpen_pi_iff.mp hv _ hx
    refine ⟨s, U, hu, fun y hy => ?_⟩
    change y ∈ f ⁻¹' {f x}
    rw [← he]
    exact hs hy
  choose s U hu hs using localBox
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : Codes K => (Subtype.val : Codes K → I → Bool) ⁻¹' (s x : Set I).pi (U x))
    (fun x _ => ((isOpen_set_pi (s x).finite_toSet (fun i hi => (hu x i hi).1)).preimage
      continuous_subtypeVal).mem_nhds (show x.val ∈ (s x : Set I).pi (U x) from
        fun i hi => (hu x i hi).2))
  refine ⟨t.biUnion s, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hy : y.val ∈ (s z : Set I).pi (U z) := by
    intro i hi
    rw [← hxy i (Finset.mem_biUnion.mpr ⟨z, hz, hi⟩)]
    exact hx i hi
  exact (hs z x hx).trans (hs z y hy).symm

/-- A finite sum of positive-cylinder indicators, evaluated on the samples. -/
def Rep (K : Set (I → ℝ)) (f : K → ℤ) (r : ℤ) :=
  ∃ (J : Type) (_ : Fintype J) (s : J → Finset I) (c : J → ℤ),
    (∀ x : K, f x = ∑ j, atom (s j) (c j) x) ∧ r = ∑ j, hit K (s j) (c j)


namespace Rep

variable {f g : K → ℤ} {r t : ℤ}

theorem congr (h : Rep K f r) (he : ∀ x, f x = g x) : Rep K g r :=
  funext he ▸ h

theorem add (h : Rep K f r) (h' : Rep K g t) : Rep K (f + g) (r + t) := by
  obtain ⟨J, j, a, c, h, hr⟩ := h
  obtain ⟨L, l, b, d, h', ht⟩ := h'
  refine ⟨J ⊕ L, inferInstance, Sum.elim a b, Sum.elim c d, ?_, ?_⟩
  · intro x
    rw [Pi.add_apply, h, h', Fintype.sum_sum_type]
    rfl
  · rw [hr, ht, Fintype.sum_sum_type]
    rfl

theorem neg (h : Rep K f r) : Rep K (-f) (-r) := by
  obtain ⟨J, j, a, c, h, hr⟩ := h
  refine ⟨J, j, a, -c, ?_, ?_⟩
  · intro x
    rw [Pi.neg_apply, h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [atom, apply_ite Neg.neg]
  · rw [hr, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [hit, apply_ite Neg.neg]

theorem unique (hk : IsCompact K) (hc : Convex ℝ K) (h : Rep K f r) (h' : Rep K f t) :
    r = t := by
  have h0 := h.add h'.neg
  rw [add_neg_cancel, ← sub_eq_add_neg] at h0
  obtain ⟨J, j, a, c, h, he⟩ := h0
  rw [← sub_eq_zero, he]
  apply valuation (Finset.univ.biUnion a) a c (fun i => Finset.subset_biUnion_of_mem a
    (Finset.mem_univ i)) hk hc
  exact fun x hx => (h ⟨x, hx⟩).symm

theorem constant (hne : K.Nonempty) (r : ℤ) : Rep K (fun _ => r) r := by
  refine ⟨Unit, inferInstance, fun _ => ∅, fun _ => r, ?_, ?_⟩
  · simp [atom, Sat]
  · simp [hit, Sat, hne.to_subtype]

theorem restrict (h : Rep K f r) (i : I) :
    ∃ t, Rep K (fun x => if 0 ≤ x.val i then f x else 0) t := by
  obtain ⟨J, j, a, c, h, _⟩ := h
  refine ⟨_, J, j, fun k => insert i (a k), c, ?_, rfl⟩
  intro x
  dsimp only
  rw [h]
  by_cases hi : 0 ≤ x.val i <;> simp [atom, Sat, hi]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

theorem exists_rep (hne : K.Nonempty) (F : C(Codes K, ℤ)) :
    ∃ t, Rep K (fun x => F (sample x.val x.property)) t := by
  obtain ⟨s, hs⟩ := finite_variables F
  let f := fun x : K => F (sample x.val x.property)
  have extend (u : Finset I) (A : Set K)
      (ha : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ u, sign x.val i = sign y.val i) → f x = f y) :
      ∃ g r, Rep K g r ∧ ∀ x ∈ A, g x = f x := by
    induction u using Finset.induction_on generalizing A with
    | empty =>
      by_cases h : A.Nonempty
      · obtain ⟨x, hx⟩ := h
        exact ⟨_, _, constant hne (f x), fun y hy => ha x hx y hy (by simp)⟩
      · exact ⟨_, _, constant hne 0, fun y hy => (h ⟨y, hy⟩).elim⟩
    | @insert i u _ ih =>
      have aux (b : Bool) : ∃ g r, Rep K g r ∧ ∀ x ∈ {x ∈ A | sign x.val i = b}, g x = f x := by
        apply ih
        rintro x ⟨hx, hi⟩ y ⟨hy, hj⟩ hxy
        refine ha x hx y hy fun k hk => ?_
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hi.trans hj.symm
        · exact hxy _ hk
      obtain ⟨g, r, hg, he⟩ := aux false
      obtain ⟨p, t, hp, ht⟩ := aux true
      obtain ⟨_, h⟩ := (hp.add hg.neg).restrict i
      refine ⟨_, _, hg.add h, fun x hx => ?_⟩
      by_cases hi : 0 ≤ x.val i
      · simp [hi, ht x ⟨hx, by simp [sign, hi]⟩]
      · simp [hi, he x ⟨hx, by simp [sign, hi]⟩]
  obtain ⟨g, r, hg, he⟩ := extend s Set.univ (fun x _ y _ => hs (sample x.val x.property) (sample y.val y.property))
  exact ⟨r, hg.congr fun x => he x trivial⟩

end Rep


variable (Γ : Type*) [Group Γ] [MulAction Γ I]

class Stable (K : Set (I → ℝ)) : Prop where
  stable : ∀ (g : Γ) {x}, x ∈ K → (fun i => x (g • i)) ∈ K

variable {Γ} [Stable Γ K]

def shift (g : Γ) (x : Codes K) : Codes K := by
  refine ⟨fun i => x.val (g⁻¹ • i), ?_⟩
  let p := fun y : I → Bool => fun i => y (g⁻¹ • i)
  have hp : Continuous p := continuous_pi fun i => continuous_apply _
  apply Set.MapsTo.closure (f := p) _ hp x.property
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, Stable.stable g⁻¹ hy, rfl⟩

instance : MulAction Γ (Codes K) where
  smul := shift
  one_smul x := by
    apply Subtype.ext
    funext i
    change x.val ((1 : Γ)⁻¹ • i) = x.val i
    simp
  mul_smul g h x := by
    apply Subtype.ext
    funext i
    change x.val ((g * h)⁻¹ • i) = x.val (h⁻¹ • g⁻¹ • i)
    simp [mul_smul]

instance : ContinuousConstSMul Γ (Codes K) where
  continuous_const_smul g :=
    (continuous_pi fun i => (continuous_apply (g⁻¹ • i)).comp
      (continuous_subtypeVal (p := fun x => x ∈ closure (sign '' K)))).subtype_mk _

theorem rename {f : K → ℤ} {r : ℤ} (h : Rep K f r) (g : Γ) :
    Rep K (fun x => f ⟨_, Stable.stable g x.property⟩) r := by
  obtain ⟨J, j, s, c, hf, hr⟩ := h
  let p := fun i : I => g • i
  have he (a : Finset I) (x : I → ℝ) : Sat (a.image p) x ↔ Sat a (fun i => x (g • i)) := by
    simp [Sat, p]
  refine ⟨J, j, fun k => (s k).image p, c, ?_, ?_⟩
  · intro x
    dsimp only
    rw [hf]
    simp only [atom, he]
  · rw [hr]
    apply Finset.sum_congr rfl
    intro k _
    have hh : (∃ x ∈ K, Sat (s k) x) ↔ ∃ x ∈ K, Sat ((s k).image p) x := by
      constructor
      · rintro ⟨x, hx, hs⟩
        exact ⟨_, Stable.stable g⁻¹ hx, (he _ _).mpr (by simpa using hs)⟩
      · rintro ⟨x, hx, hs⟩
        exact ⟨_, Stable.stable g hx, (he _ _).mp hs⟩
    simp only [hit, hh]

def charge (hne : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K) :
    Charge Γ (Codes K) ℤ where
  val := {
    toFun := fun f => (Rep.exists_rep hne f).choose
    map_zero' := (Rep.exists_rep hne 0).choose_spec.unique hk hc (Rep.constant hne 0)
    map_add' := fun f p => (Rep.exists_rep hne (f + p)).choose_spec.unique hk hc
      ((Rep.exists_rep hne f).choose_spec.add (Rep.exists_rep hne p).choose_spec) }
  unit := (Rep.exists_rep hne 1).choose_spec.unique hk hc (Rep.constant hne 1)
  inv g f := (Rep.exists_rep hne (pull g f)).choose_spec.unique hk hc
    (rename (Rep.exists_rep hne f).choose_spec g⁻¹)

end Paper5.Euler

