import Paper9.EmbedProp23

/-! Convert property (Q) on a stratum into locally constant
lists of ambient moves, and allow finitely many translates. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed

variable {G W X S : Type} [Group G] [Group W] [TopologicalSpace X] [MulAction G X]

theorem lists_of_Q {Y : Set X} [MulAction W Y] (q : PropertyQ W Y)
    (f : W → G) (hf : ∀ w : W, ∀ x : Y, (w • x).val = f w • x.val) :
    ∃ p : Lists G X Y, (∀ n, ∀ g ∈ p.J n, g ∈ Set.range f) ∧
      ∀ x y : Y, Orbit W x y → p.Merges x.val y.val := by
  obtain ⟨F,M,eq,b,c,merge⟩ := q
  let U := fun n (x : Y) => (M n).filter (fun g => F n x (g • x))
  let T := fun n (x : X) => if h : x ∈ Y then (U n ⟨x,h⟩).image f else ∅
  have act (n : ℕ) (x : Y) (z : X) :
      z ∈ images (T n x.val) x.val ↔ ∃ y : Y, F n x y ∧ y.val = z := by
    rw [mem_images]
    simp only [T,dite_eq_left x.property]
    constructor
    · rintro ⟨g,hg,e⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
      exact ⟨w • x,(mem_filter.mp hw).2,(hf w x).trans e⟩
    rintro ⟨y,h,rfl⟩
    obtain ⟨w,hw,rfl⟩ := b n x y h
    exact ⟨_,mem_image_of_mem f (mem_filter.mpr ⟨hw,h⟩),(hf _ _).symm⟩
  have lc (n : ℕ) : LC (U n) := by
    intro x
    filter_upwards [(M n).eventually_all.mpr (fun w hw => lc_mem (c n w hw) x)] with y hy
    exact filter_congr fun w hw => iff_of_eq (hy _ hw)
  refine ⟨⟨T,fun n => (M n).image f,?_,?_,?_,?_⟩,?_,?_⟩
  · intro n x hx
    rw [show T n x = (U n ⟨x,hx⟩).image f by simp only [T,dite_eq_left hx]]
    exact image_mono f (filter_subset ..)
  · intro n x hx
    have e := lc n ⟨x,hx⟩
    rw [nhds_subtype_eq_comap,eventually_comap] at e
    filter_upwards [e] with y hy
    intro h
    simp only [T,dite_eq_left hx,dite_eq_left h,hy ⟨y,h⟩ rfl]
  · intro n x hx
    exact (act n ⟨x,hx⟩ x).mpr ⟨_,(eq n).refl _,rfl⟩
  · intro n x hx z hz
    obtain ⟨y,_,rfl⟩ := (act n ⟨x,hx⟩ z).mp hz
    exact y.property
  · intro n g hg
    obtain ⟨w,_,rfl⟩ := mem_image.mp hg
    exact Set.mem_range_self _
  intro x y h
  filter_upwards [eventually_atTop.mpr (merge x y h)] with n hn
  ext z
  rw [act,act]
  exact ⟨fun ⟨u,a,e⟩ => ⟨_,(eq n).trans ((eq n).symm hn) a,e⟩,
    fun ⟨u,a,e⟩ => ⟨_,(eq n).trans hn a,e⟩⟩

variable [PartialOrder S] [MulAction G S] (p : Strata G X S)

theorem Strata.ofQ (H : S) [MulAction W (p.stratum H)] (q : PropertyQ W (p.stratum H))
    (f : W → G) (hf : ∀ w : W, ∀ x : p.stratum H, (w • x).val = f w • x.val)
    (fix : ∀ w, f w • H = H) (R : Finset G) (ne : R.Nonempty)
    (stable : ∀ r ∈ R, r • H = H)
    (tr : ∀ x y : p.stratum H, Orbit G x.val y.val → ∀ r ∈ R,
      ∃ t ∈ R, ∃ a b : p.stratum H, a.val = t • x.val ∧ b.val = r • y.val ∧ Orbit W a b) :
    Nonempty (p.Cover H) := by
  obtain ⟨l,h,merge⟩ := lists_of_Q q f hf
  refine ⟨⟨l,?_,R,ne,stable,?_⟩⟩
  · intro n g hg
    obtain ⟨w,rfl⟩ := h _ _ hg
    exact fix _
  intro x y hx hy o r hr
  obtain ⟨t,ht,a,b,ea,eb,e⟩ := tr ⟨x,hx⟩ ⟨y,hy⟩ o r hr
  exact ⟨_,ht,by rw [← ea,← eb]; exact merge a b e⟩

end Paper9.Embed
