import FiniteSeries.Series
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.InductiveDimension.Classes

/-! # §2.4. Independent clopen pieces with subgroup invariance -/

noncomputable section
namespace FiniteSeries
open Set Filter Topology TopologicalSpace
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X]
namespace Paint
variable {Q : Type} [Group Q] {π : G →* Q} {K : Subgroup G} {T : Finset G}

/-- Closure of local constancy under finite-neighborhood rules. -/
theorem local_window : Preserved G (IsLocallyConstant (X := X)) := by
  intro c z W lc rule
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have a : ∀ᶠ y in 𝓝 x, ∀ t ∈ W, c (t • y) = c (t • x) :=
    (eventually_all_finite W.finite_toSet).mpr fun t _ =>
      ((continuous_const_smul t).continuousAt.tendsto.eventually (lc.eventually_eq _))
  exact ((lc.eventually_eq x).and a).mono fun y e => rule _ _ e.1 e.2

variable [T2Space X] [ZeroDimensionalSpace X]

theorem neighborhood (x : X) (f : (↑K : Set G).Finite) (k : K ≤ π.ker)
    (st : ∀ g : G, ∀ y : X, g • y = y → g ∈ π.ker)
    (test : ∀ t ∈ T, t ∈ π.ker → t = 1) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ (∀ a ∈ K, ∀ y ∈ U, a • y ∈ U) ∧
      ∀ t ∈ T, t ≠ 1 → ∀ y ∈ U, t • y ∉ U := by
  let A := f.toFinset
  let W := T.erase 1
  let Bad := (W*A).image fun g => g • x
  have dis (b) (hb : b ∈ A) : b • x ∈ (↑Bad : Set X)ᶜ := by
    intro h
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
    obtain ⟨t,ht,a,ha,rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
    have l := st (b⁻¹*(t*a)) x (by rw [mul_smul,e,inv_smul_smul])
    have ba := π.ker.mul_mem (π.ker.mul_mem (k (f.mem_toFinset.mp hb)) l)
      (π.ker.inv_mem (k (f.mem_toFinset.mp ha)))
    exact ne (test t mem (by simpa using ba))
  have v (b : ↥A) : ∃ V : Set X, IsClopen V ∧ b.val • x ∈ V ∧ V ⊆ (↑Bad : Set X)ᶜ :=
    isTopologicalBasis_isClopen.mem_nhds_iff.mp
      (Bad.finite_toSet.isClosed.isOpen_compl.mem_nhds (dis b b.property))
  choose V cl mem out using v
  let P := ⋃ b, V b
  have cp : IsClopen P := isClopen_iUnion_of_finite cl
  let U := ⋂ a ∈ A, ((fun y : X => a • y) ⁻¹' P ∩
    ⋂ t ∈ W, (fun y => (t*a) • y) ⁻¹' Pᶜ)
  have u (y) : y ∈ U ↔ ∀ a ∈ K, a • y ∈ P ∧ ∀ t ∈ W, (t*a) • y ∉ P := by
    simp [U,A]
  refine ⟨U,isClopen_biInter_finset (fun a _ => (cp.preimage (continuous_const_smul a)).inter
    (isClopen_biInter_finset fun t _ => cp.compl.preimage (continuous_const_smul (t*a)))),
    (u x).mpr ?_,?_,?_⟩
  · intro a ha
    have h : a ∈ A := f.mem_toFinset.mpr ha
    refine ⟨mem_iUnion.mpr ⟨⟨a,h⟩,mem _⟩,?_⟩
    intro t ht hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact out _ hb (Finset.mem_image_of_mem _ (Finset.mem_mul.mpr ⟨_,ht,_,h,rfl⟩))
  · intro a ha y hy
    apply (u _).mpr
    intro b hb
    simpa only [mul_smul] using (u _).mp hy _ (K.mul_mem hb ha)
  · intro t ht ne y hy l
    have m := ((u _).mp l 1 K.one_mem).1
    have n := ((u _).mp hy 1 K.one_mem).2 t (Finset.mem_erase.mpr ⟨ne,ht⟩)
    simp only [one_smul,mul_one] at m n
    exact n m

theorem local_rank [SecondCountableTopology X] (f : (↑K : Set G).Finite) (k : K ≤ π.ker)
    (st : ∀ g : G, ∀ y : X, g • y = y → g ∈ π.ker)
    (test : ∀ t ∈ T, t ∈ π.ker → t = 1) :
    ∃ r : X → ℕ, IsLocallyConstant r ∧ (∀ a ∈ K, ∀ x, r (a • x) = r x) ∧
      ∀ t ∈ T, ∀ x, r (t • x) = r x → t = 1 := by
  choose U cl self inv dis using fun x => neighborhood x f k st test
  obtain ⟨D,hd,eq⟩ := isOpen_iUnion_countable U fun x => (cl x).isOpen
  have ex (x) : ∃ d : ↥D, x ∈ U d := by
    have m : x ∈ ⋃ d ∈ D, U d := by rw [eq];exact mem_iUnion.mpr ⟨x,self x⟩
    obtain ⟨d,h,l⟩ := mem_iUnion₂.mp m
    exact ⟨⟨d,h⟩,l⟩
  rcases isEmpty_or_nonempty X with e|e
  · exact ⟨fun _ => 0,(IsLocallyConstant.iff_eventually_eq _).mpr
      fun x => isEmptyElim x,fun _ _ x => isEmptyElim x,fun _ _ x => isEmptyElim x⟩
  have : Nonempty ↥D := ⟨(ex (Classical.choice e)).choose⟩
  have := hd.to_subtype
  obtain ⟨d,onto⟩ := exists_surjective_nat ↥D
  have a (x) : ∃ i, x ∈ U (d i) := by
    obtain ⟨z,h⟩ := ex x
    obtain ⟨i,rfl⟩ := onto z
    exact ⟨i,h⟩
  let r x := Nat.find (a x)
  have m (x) : x ∈ U (d (r x)) := Nat.find_spec (a x)
  refine ⟨r,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,?_,?_⟩
  · intro x
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (r x), y ∉ U (d i) :=
      (eventually_all_finite (Finset.range (r x)).finite_toSet).mpr fun i hi =>
        (cl _).isClosed.isOpen_compl.mem_nhds
          (Nat.find_min (a x) (Finset.mem_range.mp hi))
    exact (h.and ((cl _).isOpen.eventually_mem (m x))).mono fun y hy =>
      le_antisymm (Nat.find_min' (a y) hy.2) (le_of_not_gt fun l =>
        hy.1 _ (Finset.mem_range.mpr l) (m y))
  · have l (g) (hg : g ∈ K) (x) : r (g • x) ≤ r x :=
      Nat.find_min' (a _) (inv _ _ hg _ (m x))
    exact fun g hg x => le_antisymm (l g hg x) (by simpa using l _ (K.inv_mem hg) (g • x))
  intro t ht x h
  by_contra ne
  exact dis _ t ht ne _ (m x) (h ▸ m (t • x))

end Paint
end FiniteSeries
