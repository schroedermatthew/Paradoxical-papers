import Paper9.EmbedCode

/-! §8.2. Continuous selection from a finite locally constant list
of continuous functions. This works on noncompact spaces as well. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9
namespace Embed
variable {I X : Type} [TopologicalSpace X]

namespace Digits
variable (d : Digits X)

theorem least (F : Finset X) (hf : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, ∀ i, d.code i x ≤ d.code i y := by
  by_contra h
  push Not at h
  have he : ∀ᶠ m in atTop, ∀ x ∈ F, ∃ y ∈ F, d.code m y < d.code m x := by
    refine F.eventually_all.mpr fun x hx => ?_
    obtain ⟨y,hy,i,hi⟩ := h x hx
    exact (eventually_ge_atTop i).mono fun _ hm => ⟨y,hy,d.persist hm hi⟩
  obtain ⟨m,hm⟩ := he.exists
  obtain ⟨x,hx,hmin⟩ := exists_min_image F (d.code m) hf
  obtain ⟨y,hy,hyx⟩ := hm x hx
  exact hyx.not_ge (hmin y hy)

def Minimal (J : X → Finset I) (f : I → X → X) (x z : X) : Prop :=
  (∃ i ∈ J x, f i x = z) ∧ ∀ i ∈ J x, ∀ n, d.code n z ≤ d.code n (f i x)

theorem select (J : X → Finset I) (lj : LC J) (f : I → X → X) (cf : ∀ i, Continuous (f i))
    (ne : ∀ x, (J x).Nonempty) :
    ∃ s : X → X, Continuous s ∧ ∀ x, d.Minimal J f x (s x) := by
  have sel (x : X) : ∃ z, d.Minimal J f x z := by
    obtain ⟨z,hz,hmin⟩ := d.least ((J x).image (fun i => f i x)) ((ne x).image _)
    exact ⟨z,mem_image.mp hz,fun i hi => hmin _ (mem_image_of_mem _ hi)⟩
  choose s hs using sel
  refine ⟨s,continuous_iff_continuousAt.mpr ?_,hs⟩
  intro x
  refine tendsto_nhds.mpr fun U hu hx => ?_
  obtain ⟨i,hi,ei⟩ := (hs x).1
  have each (j : I) (hj : j ∈ J x) :
      ∀ᶠ y in 𝓝 x, f j y = s y → s y ∈ U := by
    by_cases e : f j x = s x
    · filter_upwards [(cf j).continuousAt.eventually (eventually_mem_set.mpr
        (hu.mem_nhds (show f j x ∈ U by rwa [e])))] with y hy he
      exact he ▸ hy
    obtain ⟨n,hn⟩ := not_forall.mp (mt (d.sep _ _) e)
    have lt : d.code n (f i x) < d.code n (f j x) := by
      rw [ei]
      exact lt_of_le_of_ne ((hs x).2 _ hj n) (Ne.symm hn)
    filter_upwards [lj x,(d.lc n).comp (cf i) x,(d.lc n).comp (cf j) x] with y ey a b he
    have l := (hs y).2 i (by rwa [ey]) n
    rw [← he,a,b] at l
    exact (lt.not_ge l).elim
  filter_upwards [lj x,(J x).eventually_all.mpr each] with y ey h
  obtain ⟨j,hj,ej⟩ := (hs y).1
  exact h j (by rwa [← ey]) ej

end Digits

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]

theorem PropertyQ.agreement (d : Digits X) (h : PropertyQ G X) : Agreement G X := by
  obtain ⟨F,J,q,b,c,m⟩ := h
  let L (i : ℕ) (x : X) := (J i).filter fun g => F i x (g • x)
  have lc (i : ℕ) : LC (L i) := by
    intro x
    filter_upwards [(J i).eventually_all.mpr (fun g hg => lc_mem (c i g hg) x)] with y hy
    exact filter_congr fun g hg => iff_of_eq (hy g hg)
  have mem (i : ℕ) (x y : X) (h : F i x y) : ∃ g ∈ L i x, g • x = y := by
    obtain ⟨g,hg,rfl⟩ := b _ _ _ h
    exact ⟨g,mem_filter.mpr ⟨hg,h⟩,rfl⟩
  have ne (n : ℕ) (x : X) : (L n x).Nonempty := by
    obtain ⟨g,hg,_⟩ := mem n x x ((q n).refl x)
    exact ⟨g,hg⟩
  choose s cont sel using fun n =>
    d.select (L n) (lc n) (fun g x => g • x) continuous_const_smul (ne n)
  refine ⟨s,cont,?_,?_⟩
  · intro i
    refine ⟨J i,fun x => ?_⟩
    obtain ⟨g,hg,e⟩ := (sel i x).1
    exact ⟨g,(mem_filter.mp hg).1,e⟩
  intro x y h
  obtain ⟨n,hn⟩ := m x y h
  refine ⟨n,fun i hi => ?_⟩
  have le (x y : X) (e : F i x y) (k : ℕ) : d.code k (s i x) ≤ d.code k (s i y) := by
    obtain ⟨g,hg,eq⟩ := (sel i y).1
    obtain ⟨j,hj,ej⟩ := mem i x _ ((q i).trans e (mem_filter.mp hg).2)
    rw [← ej.trans eq]
    exact (sel i x).2 j hj k
  exact d.sep _ _ fun k => le_antisymm (le x y (hn i hi) k) (le y x ((q i).symm (hn i hi)) k)

end Embed

theorem corollary24 {G X : Type} [Group G] [Countable G] [TopologicalSpace X]
    [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [MulAction G X] [ContinuousConstSMul G X] (h : Embed.PropertyQ G X) :
    EmbedsE0 (Embed.Orbit G (X := X)) :=
  lemma21 (h.agreement (Embed.digits X))

end Paper9
