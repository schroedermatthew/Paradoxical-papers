import Paper9.StabilizerStrata

/-! §8.3. Combine all translates in the finite-index argument
before taking the least point. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed.Strata.Cover
variable {G X S : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [PartialOrder S] [MulAction G S] [Countable S] {p : Strata G X S} {H : S}
  (q : p.Cover H) (w : Window q.toLists (p.zone H))

def fold (m : ℕ) (x : X) : Finset G :=
  q.R.biUnion fun r => (w.list m m (r • x)).image (· * r)

theorem fold_lc [ContinuousConstSMul G X] (m : ℕ) : LC (q.fold w m) := by
  intro x
  filter_upwards [q.R.eventually_all.mpr fun r _ =>
    (w.list_lc m m).comp (continuous_const_smul r) x] with y hy
  exact biUnion_congr rfl fun r hr => by rw [hy _ hr]

theorem fold_ne (m : ℕ) (x : X) : (q.fold w m x).Nonempty := by
  obtain ⟨r,hr⟩ := q.ne
  obtain ⟨g,hg⟩ := w.nonempty m m (r • x)
  exact ⟨g*r,mem_biUnion.mpr ⟨r,hr,mem_image_of_mem _ hg⟩⟩

theorem fold_sub (m : ℕ) (x : X) : q.fold w m x ⊆
    q.R.biUnion fun r => (Window.available q.toLists m).image (· * r) := by
  intro g hg
  obtain ⟨r,hr,e⟩ := mem_biUnion.mp hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  exact mem_biUnion.mpr ⟨_,hr,mem_image_of_mem _ (w.sub _ _ _ hu)⟩

theorem moved (m : ℕ) (x y : X) :
    y ∈ images (q.fold w m x) x ↔ ∃ r ∈ q.R, y ∈ images (w.list m m (r • x)) (r • x) := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_images.mp h
    obtain ⟨r,hr,e⟩ := mem_biUnion.mp hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp e
    exact ⟨r,hr,mem_images.mpr ⟨a,ha,(mul_smul ..).symm⟩⟩
  rintro ⟨r,hr,h⟩
  obtain ⟨a,ha,rfl⟩ := mem_images.mp h
  exact mem_images.mpr ⟨_,mem_biUnion.mpr ⟨r,hr,mem_image_of_mem _ ha⟩,mul_smul ..⟩

theorem same (x y : X) (a : p.label x = H) (b : p.label y = H) (h : Orbit G x y) :
    ∀ᶠ m in atTop, images (q.fold w m x) x = images (q.fold w m y) y := by
  have sub (x y : X) (a : p.label x = H) (b : p.label y = H) (h : Orbit G x y) :
      ∀ᶠ m in atTop, images (q.fold w m y) y ⊆ images (q.fold w m x) x := by
    have e : ∀ᶠ m in atTop, ∀ r ∈ q.R, ∃ t ∈ q.R,
        images (w.list m m (t • x)) (t • x) = images (w.list m m (r • y)) (r • y) := by
      refine q.R.eventually_all.mpr fun r hr => ?_
      obtain ⟨t,ht,ht'⟩ := q.reach _ _ a b h r hr
      have hx : t • x ∈ p.stratum H := (p.equiv _ _).trans (by rw [a,q.fixes _ ht])
      have hy : r • y ∈ p.stratum H := (p.equiv _ _).trans (by rw [b,q.fixes _ hr])
      exact (w.common hx hy ht').mono fun m hm => ⟨t,ht,hm⟩
    filter_upwards [e] with m hm
    intro z hz
    obtain ⟨r,hr,hz⟩ := (q.moved w _ _ _).mp hz
    obtain ⟨t,ht,e⟩ := hm r hr
    exact (q.moved w _ _ _).mpr ⟨t,ht,by rwa [e]⟩
  filter_upwards [sub x y a b h,sub y x b a h.symm] with m a b
  exact Subset.antisymm b a

def possibles (W : S) : Finset G :=
  q.R.biUnion fun r => (Window.available q.toLists (idx (r • W)+1)).image (· * r)

omit [Countable S] in
theorem fixes_available (k : ℕ) (g : G) (hg : g ∈ Window.available q.toLists k) :
    g • H = H := by
  rcases mem_insert.mp hg with h|h
  · rw [h,one_smul]
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact q.stable i g hi

theorem fixes_possibles (W : S) (g : G) (hg : g ∈ q.possibles W) : g • H = H := by
  obtain ⟨r,hr,e⟩ := mem_biUnion.mp hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  rw [mul_smul,q.fixes r hr,q.fixes_available _ _ hu]

theorem frozen (x : X) (e : H < p.label x) :
    ∃ F, F ⊆ q.possibles (p.label x) ∧ ∀ᶠ m in atTop, q.fold w m x = F := by
  have a (r : G) (hr : r ∈ q.R) :
      ∃ F, F ⊆ Window.available q.toLists (idx (r • p.label x) + 1) ∧
        ∀ᶠ m in atTop, w.list m m (r • x) = F := by
    have l : H < p.label (r • x) := by rw [p.equiv]; exact (q.fixes r hr) ▸ p.strict r e
    rw [← p.equiv]
    exact w.freeze _ _ (p.outside l)
  choose F sub he using a
  let U := q.R.attach.biUnion fun r => (F r r.property).image (· * r.val)
  refine ⟨U,?_,?_⟩
  · intro g hg
    obtain ⟨r,_,e⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨_,r.property,image_mono _ (sub _ r.property) e⟩
  have b : ∀ᶠ m in atTop, ∀ r : ↥q.R, w.list m m (r.val • x) = F r r.property :=
    eventually_all.mpr fun r => he _ _
  filter_upwards [b] with m hm
  ext g
  constructor
  · intro hg
    obtain ⟨r,hr,e⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨⟨r,hr⟩,mem_attach ..,by rw [← hm]; exact e⟩
  intro hg
  obtain ⟨r,_,e⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨_,r.property,by rw [hm r]; exact e⟩

end Paper9.Embed.Strata.Cover
